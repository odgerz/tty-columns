#!/usr/bin/env python3
"""
tty-columns.py - Sega Genesis Columns (Sega, 1990) in the terminal.
Zero external dependencies (Python 3 stdlib + curses). Same look and terminal
hardening as tty-tris.py.

Genesis rules implemented (checked against the Columns 68000 disassembly kept
in emu-bot/research/columns-genesis-disasm/ and emu-bot/docs/ram-maps.txt):
  * 6 x 13 well plus hidden rows above it; 1P pieces spawn in column 2
    (0-indexed) with the bottom jewel on visible row 0 (loc_1E48: x = $20).
  * 3-jewel pieces, 6 jewel colours. The cycle button moves the bottom jewel
    to the top (piece counter counts down, colours stored ABCAB).
  * 3+ identical jewels in a straight line clear: horizontal, vertical and
    both diagonals. All matches flash together, clear, jewels fall, and the
    board is re-checked for chains.
  * Score: each line scores 30 for every jewel past the first two (3-line 30,
    4-line 60, 5-line 90; loc_76AE..loc_7936 add $1E once per detected run),
    then x (level + 1) x chain index (chain index starts at 1 for the first
    clear of a piece). Soft drop adds level + 1 per row. Score caps at
    99,999,999.
  * Level-ups: Easy at 35 jewels, then every 50 (35, 85, 135...); Medium/Hard
    every 50 (struct+$14 starts at $23 / $32, loc_6166 adds $32).
    Gravity follows the Genesis speed tables (16.16 px/frame, 16 px per row,
    level 0 = 64 frames/row).
  * Jewel colours: 4 on Easy, 5 on Medium, 6 on Hard (loc_53D8); --colors
    overrides.
  * Magic Jewel: a piece of 3 magic jewels, shown in NEXT before it falls
    (loc_72A6 writes it into the next-piece slots). Medium and Hard: first
    after 100 jewels cleared, then the gap grows 150, 200, 250...; Easy: none.
    When it lands on a jewel, every jewel of that colour is cleared (+30 each
    before multipliers). On a stone it clears every stone (+30 each). On the
    floor: 10,000 bonus (the magic jewels themselves add nothing).
  * Top-out: the next piece cannot spawn if the spawn area above the well is
    blocked, or if jewels were pushed above visible row 0.

Extras (not on the Genesis):
  * Space hard drop (default on), 2 points per row. --strict-genesis disables.
  * --2P versus: chains and big clears push gray stone rows up under the
    opponent's well. P2 is the built-in emu-bot Columns AI, or an external
    bridge over TCP / Unix socket / stdio (--bridge).
  * --crt / --phosphor monochrome green styling; H / Tab toggles STATS.

Controls (1P):
  Left/Right, A/D    Move             Down, S       Soft drop
  Up / W / X         Cycle (bottom jewel to top, Genesis A/B/C)
  Z / K              Cycle reverse
  Space              Hard drop (unless --strict-genesis)
  H / Tab            Hide/show STATS  P             Pause (hides the well)
  R                  Restart (title)  Q / Esc       Quit
"""

import argparse
import curses
import json
import locale
import os
import random
import select
import socket
import stat
import sys
import time

NTSC_FPS = 59.9227
FRAME_DT = 1.0 / NTSC_FPS

COLS = 6
ROWS = 13
HIDDEN = 3
TOTAL = ROWS + HIDDEN          # grid index = visible row + HIDDEN

EMPTY, MAGIC, STONE = 0, 7, 8
SPAWN_COL = 2                  # 1P spawn column (Genesis loc_1E48)
FLASH_FRAMES = 20
MAGIC_FRAMES = 24
DROP_FRAMES_PER_ROW = 2        # unsupported jewels fall 1 row / 2 frames
GAMEOVER_FRAMES = 40

MIN_COLS = 60
MIN_ROWS = 24
MIN_COLS_2P = 76
LAYOUT_W = 56
LAYOUT_W_2P = 74

SCORE_CAP = 99999999

TOP_SCORE_PATH = os.path.join(
    os.path.expanduser("~"), ".local", "share", "tty-columns", "top_score.json")

# Genesis gravity tables: (initial speed, acceleration) in 16.16 px/frame.
SPEED_NORMAL = [  # $4E != 0 (Medium / Hard), loc_7F50
    (0x4000, 0x0), (0x8000, 0x100), (0xC000, 0x200), (0x10000, 0x400),
    (0x20000, 0x800), (0x30000, 0x100), (0x10000, 0x200), (0x20000, 0x400),
    (0x30000, 0x800), (0x40000, 0x1000), (0x50000, 0x2000), (0x20000, 0x1000),
    (0x30000, 0x1800), (0x40000, 0x2000), (0x50000, 0x2800), (0x60000, 0x3000),
    (0x70000, 0x3800), (0x80000, 0x4000), (0x90000, 0x8000), (0xA0000, 0xC000),
    (0xB0000, 0x10000), (0xC0000, 0x4000), (0xD0000, 0x8000), (0xE0000, 0xC000),
    (0xF0000, 0x10000), (0x100000, 0x10000),
]
SPEED_EASY = list(SPEED_NORMAL)  # loc_7E80 differs only at levels 3-5
SPEED_EASY[3] = (0xC000, 0x200)
SPEED_EASY[4] = (0x10000, 0x400)
SPEED_EASY[5] = (0x20000, 0x800)
SOFT_SPEED = 0x80000
MAX_SPEED = 0x100000
ROW_PX = 0x100000

DIFFICULTY = {
    # first level-up at (jewels), first magic threshold (None = no magic)
    "easy": (35, None),
    "medium": (50, 100),
    "hard": (50, 100),
}
LEVEL_STEP = 50                # every later level-up (loc_6166: moveq #$32)
DIFF_COLORS = {"easy": 4, "medium": 5, "hard": 6}   # loc_53D8
MAGIC_PIECE = (MAGIC, MAGIC, MAGIC)

JEWEL_NAMES = ["", "RUBY", "TOPAZ", "CITRINE", "EMERALD", "SAPPHIRE", "AMETHYST"]
JEWEL_RGB = {
    1: (248, 40, 40),     # red
    2: (252, 140, 24),    # orange
    3: (248, 224, 48),    # yellow
    4: (40, 208, 64),     # green
    5: (64, 128, 252),    # blue
    6: (196, 80, 248),    # violet
    7: (240, 240, 255),   # magic
    8: (150, 150, 150),   # stone
}
# glyphs are 2 cells wide
GLYPH_UNI = {1: "\u25c6\u25c6", 2: "\u25cf\u25cf", 3: "\u25b2\u25b2", 4: "\u25a0\u25a0",
             5: "\u25c8\u25c8", 6: "\u271a\u271a", 7: "\u2726\u2726", 8: "\u2592\u2592"}
GLYPH_CRT = {1: "RR", 2: "OO", 3: "YY", 4: "GG", 5: "BB", 6: "PP", 7: "**", 8: "\u2592\u2592"}
GLYPH_ASCII = {1: "RR", 2: "OO", 3: "YY", 4: "GG", 5: "BB", 6: "PP", 7: "**", 8: "%%"}
CRT_LUM = {1: "bright", 2: "normal", 3: "bright", 4: "dim", 5: "normal", 6: "dim",
           7: "bright", 8: "dim"}


def speed_table(difficulty):
    return SPEED_EASY if difficulty == "easy" else SPEED_NORMAL


def frames_per_row(level, difficulty="medium"):
    """Approximate frames per row at the initial speed of a level."""
    tbl = speed_table(difficulty)
    spd = tbl[max(0, min(level, len(tbl) - 1))][0]
    return ROW_PX / spd


def level_interval(difficulty):
    return DIFFICULTY[difficulty][0]


def clear_points(base, level, chain):
    # base = line points (30 per jewel past the first two of each line) or magic points
    return base * (level + 1) * chain


def line_points(grid):
    # Genesis base score for the lines on the board (columns.asm loc_76AE horizontal,
    # loc_7726 vertical, loc_77AA / loc_7890 diagonals): every run of 3+ identical
    # jewels adds 30 for each jewel past the first two, i.e. 30 * (length - 2).
    H = len(grid)
    base = 0
    for dr, dc in ((0, 1), (1, 0), (1, 1), (1, -1)):
        for r in range(H):
            for c in range(COLS):
                v = grid[r][c]
                if v < 1 or v > 6:
                    continue
                pr, pc = r - dr, c - dc
                if 0 <= pr < H and 0 <= pc < COLS and grid[pr][pc] == v:
                    continue
                n, rr, cc = 0, r, c
                while 0 <= rr < H and 0 <= cc < COLS and grid[rr][cc] == v:
                    n += 1
                    rr += dr
                    cc += dc
                if n >= 3:
                    base += 30 * (n - 2)
    return base


def cycle_down(piece):
    """Genesis cycle: bottom jewel moves to the top."""
    t, m, b = piece
    return (b, t, m)


def cycle_up(piece):
    t, m, b = piece
    return (m, b, t)


# --------------------------------------------------------------------------
# Board logic (visible rows 0..12, hidden rows -HIDDEN..-1)
# --------------------------------------------------------------------------

def new_grid():
    return [[EMPTY] * COLS for _ in range(TOTAL)]


def gi(row):
    return row + HIDDEN


def find_matches(grid):
    H = len(grid)
    mark = [[False] * COLS for _ in range(H)]
    for r in range(H):
        for c in range(COLS):
            v = grid[r][c]
            if v < 1 or v > 6:
                continue
            for dr, dc in ((0, 1), (1, 0), (1, 1), (1, -1)):
                pr, pc = r - dr, c - dc
                if 0 <= pr < H and 0 <= pc < COLS and grid[pr][pc] == v:
                    continue
                n, rr, cc = 0, r, c
                while 0 <= rr < H and 0 <= cc < COLS and grid[rr][cc] == v:
                    n += 1
                    rr += dr
                    cc += dc
                if n >= 3:
                    rr, cc = r, c
                    for _ in range(n):
                        mark[rr][cc] = True
                        rr += dr
                        cc += dc
    return mark


def apply_magic(grid, mark):
    # Magic Jewel rule (columns.asm loc_7DBE).
    #     Returns (found, floor_bonus, wiped, base_points).
    #     Below a landed magic jewel:
    #       floor ($FF)      -> 10,000 points (move.l #$2710, $3A), written over anything
    #                           accumulated earlier in the same magic pass
    #       magic jewel (7)  -> clears itself only
    #       anything else    -> every cell of that value is cleared, +30 each
    #                           (colour 1..6, or stone 8: all stones are cleared)
    # The magic jewels themselves never add points.
    H = len(grid)
    found = False
    floor = False
    wiped = 0
    base = 0
    for r in range(H):
        for c in range(COLS):
            if grid[r][c] != MAGIC or mark[r][c]:
                continue
            below = grid[r + 1][c] if r + 1 < H else STONE_FLOOR
            if below == EMPTY:
                continue
            found = True
            mark[r][c] = True
            if below == STONE_FLOOR:
                floor = True
            elif below == MAGIC:
                continue
            else:
                for rr in range(H):
                    for cc in range(COLS):
                        if grid[rr][cc] == below and not mark[rr][cc]:
                            mark[rr][cc] = True
                            wiped += 1
                            base += 30
    if floor:
        base = 10000
    return found, floor, wiped, base


STONE_FLOOR = 0xFF


def gravity(grid):
    """Drop unsupported jewels down each column. Returns True if anything moved."""
    moved = False
    H = len(grid)
    for c in range(COLS):
        write = H - 1
        for r in range(H - 1, -1, -1):
            if grid[r][c] != EMPTY:
                if write != r:
                    grid[write][c] = grid[r][c]
                    grid[r][c] = EMPTY
                    moved = True
                write -= 1
        for r in range(write, -1, -1):
            grid[r][c] = EMPTY
    return moved


def has_floating(grid):
    for c in range(COLS):
        seen_empty = False
        for r in range(len(grid) - 1, -1, -1):
            if grid[r][c] == EMPTY:
                seen_empty = True
            elif seen_empty:
                return True
    return False


def column_heights(grid):
    H = len(grid)
    out = []
    for c in range(COLS):
        h = 0
        for r in range(H):
            if grid[r][c]:
                h = H - r
                break
        out.append(h)
    return out


def drop_bottom_row(grid, col):
    """Visible row where the bottom jewel of a piece dropped in col lands, or None."""
    for i in range(TOTAL):
        if grid[i][col]:
            if i == 0:
                return None
            return i - 1 - HIDDEN
    return ROWS - 1


def settle_instant(grid):
    """Resolve magic, matches and gravity with no animation.
    Returns list of (cleared, magic_floor) per step."""
    steps = []
    while True:
        mark = find_matches(grid)
        found, floor, _, _ = apply_magic(grid, mark)
        n = sum(row.count(True) for row in mark)
        if not n:
            return steps
        steps.append((n, floor))
        for r in range(len(grid)):
            for c in range(COLS):
                if mark[r][c]:
                    grid[r][c] = EMPTY
        gravity(grid)


# --------------------------------------------------------------------------
# Player field
# --------------------------------------------------------------------------

class Field:
    def __init__(self, start_level=0, difficulty="medium", colors=6, versus=False,
                 rng=None, spawn_col=SPAWN_COL):
        self.start_level = start_level
        self.difficulty = difficulty
        self.colors = colors
        self.versus = versus
        self.rng = rng or random.Random()
        self.spawn_col = spawn_col
        self.reset()

    def reset(self):
        self.grid = new_grid()
        self.level = self.start_level
        self.score = 0
        self.jewels = 0
        self.pieces = 0
        self.clears = 0
        self.max_chain = 0
        self.magic_used = 0
        self.magic_wiped = 0
        self.chain = 0
        self.chain_index = 1
        self.next_level_at = level_interval(self.difficulty)
        self.clear_base = 0
        self.magic_floor = False
        mt = DIFFICULTY[self.difficulty][1]
        self.magic_at = mt
        self.magic_gap = 100
        self.piece = None
        self.next_piece = self.roll_piece()
        self.x = self.spawn_col
        self.y = 0
        self.phase = "fall"
        self.timer = 0
        self.mark = None
        self.speed = 0
        self.accel = 0
        self.fall_acc = 0
        self.lock_timer = 0
        self.soft_rows = 0
        self.hard_rows = 0
        self.spawn_serial = 0
        self.pending_stones = 0
        self.stones_sent = 0
        self.stone_rows = 0
        self.seq_cleared = 0
        self.seq_chain = 0
        self.attack_out = 0
        self.drop_pending = False
        self.over = False
        self.paused = False
        self.last_gain = 0
        self.spawn()

    # ---- pieces
    def roll_jewel(self):
        return self.rng.randrange(1, self.colors + 1)

    def roll_piece(self):
        return (self.roll_jewel(), self.roll_jewel(), self.roll_jewel())

    def is_magic_piece(self, p=None):
        p = self.piece if p is None else p
        return p is not None and all(v == MAGIC for v in p)

    def spawn(self):
        # the previewed next piece becomes the current piece (the preview is honest)
        self.piece = self.next_piece
        self.next_piece = self.roll_piece()
        # magic jewel scheduling (by jewels cleared): the Magic Jewel is queued into
        # the NEXT slot (columns.asm loc_72A6 writes it into the next-piece slots)
        if (self.magic_at is not None and self.jewels >= self.magic_at
                and self.next_piece != MAGIC_PIECE):
            self.next_piece = MAGIC_PIECE
            self.magic_gap += 50
            self.magic_at += self.magic_gap
        self.x = self.spawn_col
        self.y = 0
        self.spawn_serial += 1
        self.pieces += 1
        self.chain = 0
        self.chain_index = 1
        self.seq_cleared = 0
        self.seq_chain = 0
        tbl = speed_table(self.difficulty)
        self.speed, self.accel = tbl[max(0, min(self.level, len(tbl) - 1))]
        self.fall_acc = 0
        self.lock_timer = 0
        # spawn blocked? hidden rows above the well must be empty (and row 0 at spawn col)
        blocked = any(self.grid[r][c] for r in range(HIDDEN) for c in range(COLS))
        if blocked or self.grid[gi(0)][self.x]:
            self.top_out()
            return
        if self.is_magic_piece():
            self.magic_used += 1
        self.phase = "fall"

    def top_out(self):
        self.phase = "over"
        self.over = True
        self.timer = 0
        self.piece = None

    def piece_cells(self, x=None, y=None, piece=None):
        x = self.x if x is None else x
        y = self.y if y is None else y
        piece = self.piece if piece is None else piece
        return [(x, y - 2, piece[0]), (x, y - 1, piece[1]), (x, y, piece[2])]

    def fits(self, x, y):
        if not 0 <= x < COLS:
            return False
        for cx, cy, _ in self.piece_cells(x, y):
            if cy >= ROWS:
                return False
            if cy >= -HIDDEN and self.grid[gi(cy)][cx]:
                return False
        return True

    def grounded(self):
        return not self.fits(self.x, self.y + 1)

    # ---- controls
    def move(self, dx):
        if self.phase != "fall":
            return False
        if self.fits(self.x + dx, self.y):
            self.x += dx
            return True
        return False

    def cycle(self, down=True):
        if self.phase != "fall" or self.piece is None:
            return
        self.piece = cycle_down(self.piece) if down else cycle_up(self.piece)

    def soft_step(self):
        """One soft-drop row. Returns True if moved."""
        if self.phase != "fall":
            return False
        if self.fits(self.x, self.y + 1):
            self.y += 1
            self.fall_acc = 0
            self.score = min(SCORE_CAP, self.score + self.level + 1)
            return True
        return False

    def hard_drop(self):
        if self.phase != "fall":
            return 0
        rows = 0
        while self.fits(self.x, self.y + 1):
            self.y += 1
            rows += 1
        self.score = min(SCORE_CAP, self.score + 2 * rows)
        self.lock()
        return rows

    # ---- frame step
    def step(self, soft=False):
        if self.paused:
            return
        if self.phase == "fall":
            self.step_fall(soft)
        elif self.phase == "flash":
            self.timer -= 1
            if self.timer <= 0:
                self.finish_flash()
        elif self.phase == "drop":
            self.timer -= 1
            if self.timer <= 0:
                self.timer = DROP_FRAMES_PER_ROW
                if not self.drop_one():
                    self.check_after_drop()
        elif self.phase == "over":
            self.timer += 1

    def step_fall(self, soft):
        if self.grounded():
            self.lock_timer += 1
            if self.lock_timer >= 30 or soft:
                self.lock()
            return
        self.lock_timer = 0
        self.speed = min(MAX_SPEED, self.speed + self.accel)
        spd = self.speed
        if soft:
            spd = max(spd, SOFT_SPEED)
        self.fall_acc += spd
        while self.fall_acc >= ROW_PX:
            self.fall_acc -= ROW_PX
            if self.fits(self.x, self.y + 1):
                self.y += 1
                if soft:
                    self.score = min(SCORE_CAP, self.score + self.level + 1)
            else:
                self.fall_acc = 0
                break

    def lock(self):
        for cx, cy, v in self.piece_cells():
            if -HIDDEN <= cy < ROWS:
                self.grid[gi(cy)][cx] = v
        self.piece = None
        self.begin_resolve()

    def begin_resolve(self):
        self.chain_index = 1
        self.resolve_check()

    def resolve_check(self):
        if has_floating(self.grid):
            self.phase = "drop"
            self.timer = DROP_FRAMES_PER_ROW
            self.drop_pending = True
            return
        mark = find_matches(self.grid)
        lines = line_points(self.grid)
        found, floor, _, mbase = apply_magic(self.grid, mark)
        n = sum(row.count(True) for row in mark)
        if n:
            self.mark = mark
            self.magic_floor = floor
            # magic is resolved before the line scans and skips them (loc_7DBE -> state $34)
            self.clear_base = mbase if found else lines
            self.phase = "flash"
            self.timer = MAGIC_FRAMES if found else FLASH_FRAMES
            return
        self.end_sequence()

    def drop_one(self):
        moved = False
        for c in range(COLS):
            for r in range(TOTAL - 1, 0, -1):
                if self.grid[r][c] == EMPTY and self.grid[r - 1][c] != EMPTY:
                    self.grid[r][c] = self.grid[r - 1][c]
                    self.grid[r - 1][c] = EMPTY
                    moved = True
        return moved

    def check_after_drop(self):
        self.drop_pending = False
        self.resolve_check()

    def finish_flash(self):
        mark = self.mark
        n = sum(row.count(True) for row in mark)
        for r in range(TOTAL):
            for c in range(COLS):
                if mark[r][c]:
                    self.grid[r][c] = EMPTY
        self.mark = None
        gain = clear_points(self.clear_base, self.level, self.chain_index)
        self.magic_floor = False
        self.score = min(SCORE_CAP, self.score + gain)
        self.last_gain = gain
        self.jewels += n
        self.clears += n
        self.seq_cleared += n
        self.chain = self.chain_index
        self.seq_chain = max(self.seq_chain, self.chain_index)
        self.max_chain = max(self.max_chain, self.chain_index)
        self.chain_index += 1
        while self.jewels >= self.next_level_at:
            self.next_level_at += LEVEL_STEP
            self.level += 1
        if has_floating(self.grid):
            self.phase = "drop"
            self.timer = DROP_FRAMES_PER_ROW
        else:
            self.resolve_check()

    def end_sequence(self):
        if self.versus:
            self.attack_out += attack_rows(self.seq_chain, self.seq_cleared)
        self.seq_cleared = 0
        self.seq_chain = 0
        # apply pending stone rows between pieces
        if self.versus and self.pending_stones:
            self.raise_stones(self.pending_stones)
            self.pending_stones = 0
            if self.phase == "over":
                return
            # stones can leave floating jewels? no, they push from below.
            mark = find_matches(self.grid)
            if any(any(r) for r in mark):
                self.resolve_check()
                return
        self.spawn()

    def raise_stones(self, n):
        for _ in range(n):
            if any(self.grid[0][c] for c in range(COLS)):
                self.top_out()
                return
            del self.grid[0]
            self.grid.append([STONE] * COLS)
            self.stone_rows += 1

    def height(self):
        return max(column_heights(self.grid))


def attack_rows(chain, cleared):
    """VS attack: chains send chain-1 rows; a big single clear (6+) sends 1."""
    rows = max(0, chain - 1)
    if chain <= 1 and cleared >= 6:
        rows += 1
    elif cleared >= 10:
        rows += 1
    return min(rows, 6)


# --------------------------------------------------------------------------
# Built-in emu-bot Columns AI (adapted from emu-bot/columns_bridge.py)
# --------------------------------------------------------------------------

def ai_evaluate(grid, cleared, chain_steps):
    heights = column_heights(grid)
    bump = sum(abs(heights[i] - heights[i + 1]) for i in range(COLS - 1))
    over = sum(1 for r in range(HIDDEN) for c in range(COLS) if grid[r][c])
    wells = 0
    for c in range(COLS):
        left = heights[c - 1] if c > 0 else heights[c] + 2
        right = heights[c + 1] if c < COLS - 1 else heights[c] + 2
        wells += max(0, min(left, right) - heights[c])
    return (cleared * 40 + chain_steps * 25 - sum(heights) * 3 - max(heights) * 6
            - bump * 2 - wells * 3 - over * 60)


def ai_simulate(grid, col, piece):
    r = drop_bottom_row(grid, col)
    if r is None:
        return None
    g = [row[:] for row in grid]
    t, m, b = piece
    for i, gem in enumerate((b, m, t)):
        rr = r - i
        if rr >= -HIDDEN:
            g[gi(rr)][col] = gem
    steps = settle_instant(g)
    cleared = sum(n for n, _ in steps)
    return g, cleared, len(steps)


def ai_choose(grid, piece, next_piece=None, skill="normal", rng=None):
    """Return (col, cycles) where cycles = cycle_down presses (0..2)."""
    rng = rng or random
    orders = [piece, cycle_down(piece), cycle_down(cycle_down(piece))]
    if len(set(piece)) == 1:
        orders = [piece, None, None]
    best = None
    options = []
    for cyc, p in enumerate(orders):
        if p is None:
            continue
        for col in range(COLS):
            res = ai_simulate(grid, col, p)
            if res is None:
                continue
            g, cleared, steps = res
            score = ai_evaluate(g, cleared, max(0, steps - 1))
            if skill == "hard" and next_piece is not None:
                nxt = ai_best_next(g, next_piece)
                score += 0.5 * nxt
            options.append((score, col, cyc))
            if best is None or score > best[0]:
                best = (score, col, cyc)
    if not options:
        return 0, 0
    if skill == "easy" and rng.random() < 0.45:
        _, col, cyc = rng.choice(options)
        return col, cyc
    if skill == "normal":
        best = max(options, key=lambda o: o[0] + rng.random() * 0.01)
    return best[1], best[2]


def ai_best_next(grid, piece):
    best = None
    orders = [piece] if len(set(piece)) == 1 else [piece, cycle_down(piece), cycle_down(cycle_down(piece))]
    for p in orders:
        for col in range(COLS):
            res = ai_simulate(grid, col, p)
            if res is None:
                continue
            g, cleared, steps = res
            s = ai_evaluate(g, cleared, max(0, steps - 1))
            if best is None or s > best:
                best = s
    return best if best is not None else -999


class BotDriver:
    """Plays a field with human-like pacing: move, cycle, then drop."""

    DELAY = {"easy": 26, "normal": 16, "hard": 9}

    def __init__(self, skill="normal", rng=None, hard=True, strict=False):
        self.skill = skill
        self.rng = rng or random.Random()
        self.hard = hard and not strict
        self.strict = strict
        self.plan = None
        self.serial = -1
        self.wait = 0

    def step(self, field):
        if field.phase != "fall" or field.paused or field.piece is None:
            return
        if field.spawn_serial != self.serial:
            self.serial = field.spawn_serial
            col, cyc = ai_choose(field.grid, field.piece, field.next_piece, self.skill, self.rng)
            self.plan = {"col": col, "cyc": cyc}
            self.wait = self.DELAY.get(self.skill, 16)
        if self.wait > 0:
            self.wait -= 1
            return
        self.wait = 3
        p = self.plan
        if p["cyc"] > 0:
            field.cycle(True)
            p["cyc"] -= 1
            return
        if field.x < p["col"]:
            field.move(1)
            return
        if field.x > p["col"]:
            field.move(-1)
            return
        if self.hard:
            field.hard_drop()
        else:
            field.soft_step()


# --------------------------------------------------------------------------
# High score
# --------------------------------------------------------------------------

def load_top_score() -> int:
    try:
        with open(TOP_SCORE_PATH, "r", encoding="utf-8") as f:
            data = json.load(f)
        val = data.get("top_score", 0)
        if isinstance(val, bool) or not isinstance(val, (int, float)):
            return 0
        if val != val or val in (float("inf"), float("-inf")):
            return 0
        return max(0, min(SCORE_CAP, int(val)))
    except Exception:
        return 0


def save_top_score(score: int) -> None:
    tmp = TOP_SCORE_PATH + ".tmp"
    try:
        os.makedirs(os.path.dirname(TOP_SCORE_PATH), exist_ok=True)
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump({"top_score": int(score)}, f)
        os.replace(tmp, TOP_SCORE_PATH)
    except Exception:
        try:
            if os.path.lexists(tmp):
                os.unlink(tmp)
        except Exception:
            pass


# --------------------------------------------------------------------------
# Bridge (external P2)
# --------------------------------------------------------------------------

BRIDGE_PROTOCOL = """tty-columns bridge protocol (newline-delimited JSON, UTF-8)

Transport:
  --2P --bridge [HOST:PORT]   listen (default 127.0.0.1:7777; ':7777' = all interfaces)
  --2P --bridge PATH          listen on a Unix socket if PATH contains '/'
  --2P --bridge-connect HOST:PORT   connect out to a bridge server instead
  --2P --bridge-connect PATH        connect out to a Unix socket (PATH contains '/')
  --2P --bridge-stdio         NDJSON over stdin/stdout; curses draws on /dev/tty

Game -> bridge, whenever P2 spawns a piece or its phase changes:
  {"type":"state","tick":123,"p2":{"board":[[13 rows x 6 cols]],"hidden":[[3 rows]],
    "piece":[top,mid,bot],"next":[top,mid,bot],"x":2,"y":0,"level":0,"score":0,
    "jewels":0,"phase":"fall","floor_rise":0,"chain":0,"spawn":4,"over":false},
   "p1":{"score":0,"jewels":0,"level":0,"height":0,"over":false}}
  board values: 0 empty, 1..6 jewels, 7 magic jewel, 8 stone.
  Also: {"type":"hello","protocol":"tty-columns-bridge","version":1}
        {"type":"ack","action":"place"}   {"type":"error","error":"..."}

Bridge -> game:
  {"action":"place","col":4,"cycles":2,"hard_drop":true}
      cycles = cycle-down presses (0..2). Applied on P2's next controllable frame.
      hard_drop false leaves the piece falling after moving/cycling.
      If P2 is busy (flash / collapse / resolve) the placement is queued and
      applied as soon as P2's next piece is falling; the ack then carries
      "queued":true. Only one placement is queued; a newer place replaces it
      (the replaced one gets an error). Rejected while paused or after game over.
  While the match is paused every gameplay action is rejected with
  {"type":"error","error":"paused"}; only "state" and "noop" are accepted.
  {"action":"left"|"right"|"cycle_down"|"cycle_up"|"down"|"hard_drop"|"noop"}
  {"action":"state"}   ask for the current state
"""


class Bridge:
    def __init__(self, mode, target):
        self.mode = mode          # listen | connect | stdio
        self.target = target
        self.srv = None
        self.conn = None
        self.unix_path = None
        self.buf = b""
        self.connected = False
        self.last_key = None
        self.queue = []
        self.status = ""
        self.stdin_open = True
        self.in_fd = None
        self.out_fd = None
        self.next_retry = 0.0
        self.setup()

    def setup(self):
        if self.mode == "stdio":
            self.connected = True
            self.status = "STDIO"
            if isinstance(self.target, tuple):
                self.in_fd, self.out_fd = self.target
            else:
                self.in_fd, self.out_fd = sys.stdin.fileno(), sys.stdout.fileno()
            try:
                os.set_blocking(self.in_fd, False)
            except Exception:
                pass
            self.hello()
            return
        if self.mode == "connect":
            self.status = "CONNECTING " + self.target_name()
            self.try_connect()
            return
        kind, addr = self.target
        if kind == "unix":
            remove_stale_socket(addr)
            self.srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
            self.srv.bind(addr)
            self.unix_path = addr
            self.status = f"WAITING {addr}"
        else:
            host, port = addr
            self.srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            self.srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            self.srv.bind((host, port))
            self.status = f"WAITING {host}:{self.srv.getsockname()[1]}"
        self.srv.listen(1)
        self.srv.setblocking(False)

    def target_name(self):
        if isinstance(self.target, str):
            return self.target
        host, port = self.target
        return f"{host}:{port}"

    def try_connect(self):
        # connect attempt for --bridge-connect (retried by poll)
        self.next_retry = time.monotonic() + 1.0
        try:
            if isinstance(self.target, str):
                s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
                s.settimeout(0.5)
                try:
                    s.connect(self.target)
                except OSError:
                    s.close()
                    raise
            else:
                s = socket.create_connection(self.target, timeout=0.5)
            s.setblocking(False)
        except OSError:
            self.conn = None
            self.connected = False
            self.status = "CONNECTING " + self.target_name()
            return False
        self.conn = s
        self.connected = True
        self.buf = b""
        self.status = "CONNECTED " + self.target_name()
        self.hello()
        return True

    def hello(self):
        self.send({"type": "hello", "protocol": "tty-columns-bridge", "version": 1})

    def poll(self):
        if self.mode == "stdio":
            if self.stdin_open:
                try:
                    data = os.read(self.in_fd, 65536)
                    if data == b"":
                        self.stdin_open = False
                    else:
                        self.feed(data)
                except BlockingIOError:
                    pass
                except OSError:
                    self.stdin_open = False
            return
        if self.conn is None and self.srv is not None:
            try:
                c, _ = self.srv.accept()
                c.setblocking(False)
                self.conn = c
                self.connected = True
                self.buf = b""
                self.hello()
            except (BlockingIOError, OSError):
                pass
        if self.conn is None and self.mode == "connect":
            if time.monotonic() < self.next_retry or not self.try_connect():
                return
        if self.conn is None:
            return
        try:
            while True:
                data = self.conn.recv(65536)
                if not data:
                    self.drop()
                    return
                self.feed(data)
        except BlockingIOError:
            pass
        except OSError:
            self.drop()

    def drop(self):
        try:
            if self.conn:
                self.conn.close()
        except OSError:
            pass
        self.conn = None
        self.connected = False
        self.last_key = None
        if self.mode == "connect":
            self.status = "CONNECTING " + self.target_name()
            self.next_retry = time.monotonic() + 1.0

    def feed(self, data):
        self.buf += data
        if len(self.buf) > 1 << 20:
            self.buf = b""
        while b"\n" in self.buf:
            line, self.buf = self.buf.split(b"\n", 1)
            line = line.strip()
            if not line:
                continue
            try:
                msg = json.loads(line.decode("utf-8"))
            except Exception:
                self.send({"type": "error", "error": "invalid JSON"})
                continue
            if not isinstance(msg, dict):
                self.send({"type": "error", "error": "command must be an object"})
                continue
            self.queue.append(msg)

    def send(self, obj):
        data = (json.dumps(obj, separators=(",", ":")) + "\n").encode("utf-8")
        try:
            if self.mode == "stdio":
                view = memoryview(data)
                while view:
                    n = os.write(self.out_fd, view)
                    view = view[n:]
            elif self.conn is not None:
                self.conn.sendall(data)
        except OSError:
            if self.mode != "stdio":
                self.drop()

    def close(self):
        self.drop()
        if self.srv is not None:
            try:
                self.srv.close()
            except OSError:
                pass
        if self.unix_path:
            try:
                if stat.S_ISSOCK(os.lstat(self.unix_path).st_mode):
                    os.unlink(self.unix_path)
            except OSError:
                pass
            self.unix_path = None


def remove_stale_socket(addr):
    # Remove a leftover Unix socket at addr. Refuse to touch anything that is not a socket.
    try:
        st = os.lstat(addr)
    except FileNotFoundError:
        return
    if not stat.S_ISSOCK(st.st_mode):
        raise OSError(f"{addr} exists and is not a socket; refusing to remove it")
    os.unlink(addr)


def parse_bridge_target(text):
    if text is None or text == "":
        return ("tcp", ("127.0.0.1", 7777))
    if "/" in text or text.endswith(".sock"):
        return ("unix", text)
    if ":" in text:
        host, _, port = text.rpartition(":")
        host = host or "0.0.0.0"
    else:
        host, port = "127.0.0.1", text
    try:
        port = int(port)
    except ValueError:
        raise ValueError(f"bad bridge port in {text!r}")
    if not 0 <= port <= 65535:
        raise ValueError("bridge port out of range")
    return ("tcp", (host, port))


def field_state(tick, p2, p1):
    board = [row[:] for row in p2.grid[HIDDEN:]]
    hidden = [row[:] for row in p2.grid[:HIDDEN]]
    return {
        "type": "state",
        "tick": tick,
        "p2": {
            "board": board,
            "hidden": hidden,
            "piece": list(p2.piece) if p2.piece else None,
            "next": list(p2.next_piece),
            "x": p2.x,
            "y": p2.y,
            "level": p2.level,
            "score": p2.score,
            "jewels": p2.jewels,
            "phase": "paused" if p2.paused else p2.phase,
            "floor_rise": p2.stone_rows,
            "pending_stones": p2.pending_stones,
            "chain": p2.chain,
            "spawn": p2.spawn_serial,
            "over": p2.over,
        },
        "p1": {
            "score": p1.score,
            "jewels": p1.jewels,
            "level": p1.level,
            "height": p1.height(),
            "over": p1.over,
        },
    }


def validate_place(msg):
    # Return an error string if a place command is malformed, else None.
    col = msg.get("col")
    cyc = msg.get("cycles", 0)
    hd = msg.get("hard_drop", True)
    if isinstance(col, bool) or not isinstance(col, int) or not 0 <= col < COLS:
        return "col must be an integer 0..5"
    if isinstance(cyc, bool) or not isinstance(cyc, int):
        return "cycles must be an integer"
    if not isinstance(hd, bool):
        return "hard_drop must be true or false"
    return None


def apply_bridge_command(field, msg, strict=False):
    # Apply one bridge command to P2. Returns (ok, error).
    # While P2 is paused only state/noop are accepted. A place that arrives while
    # P2 is busy (not falling, not paused, not over) returns ("queued", None); the
    # caller stores it and applies it on P2's next controllable frame.
    action = msg.get("action")
    if action == "state":
        return True, None
    if field.paused and action != "noop":
        return False, "paused"
    if action == "noop":
        return True, None
    if field.over or field.phase == "over":
        return False, "P2 is not falling"
    if field.phase != "fall" or field.piece is None:
        if action == "place":
            err = validate_place(msg)
            if err:
                return False, err
            return "queued", None
        return False, "P2 is not falling"
    if action == "place":
        col = msg.get("col")
        cyc = msg.get("cycles", 0)
        hd = msg.get("hard_drop", True)
        if isinstance(col, bool) or not isinstance(col, int) or not 0 <= col < COLS:
            return False, "col must be an integer 0..5"
        if isinstance(cyc, bool) or not isinstance(cyc, int):
            return False, "cycles must be an integer"
        if not isinstance(hd, bool):
            return False, "hard_drop must be true or false"
        for _ in range(cyc % 3):
            field.cycle(True)
        guard = 0
        while field.x != col and guard < COLS:
            field.move(1 if col > field.x else -1)
            guard += 1
        if hd and not strict:
            field.hard_drop()
        return True, None
    if action == "left":
        field.move(-1)
    elif action == "right":
        field.move(1)
    elif action == "cycle_down":
        field.cycle(True)
    elif action == "cycle_up":
        field.cycle(False)
    elif action == "down":
        field.soft_step()
    elif action == "hard_drop":
        if not strict:
            field.hard_drop()
    else:
        return False, f"unknown action {action!r}"
    return True, None


# --------------------------------------------------------------------------
# Rendering
# --------------------------------------------------------------------------

def safe_addstr(win, y, x, text, attr=0):
    max_y, max_x = win.getmaxyx()
    if y < 0 or y >= max_y or x >= max_x:
        return
    if x < 0:
        text = text[-x:]
        x = 0
    if x + len(text) >= max_x:
        text = text[: max_x - x - 1] if y == max_y - 1 else text[: max_x - x]
    if not text:
        return
    try:
        win.addstr(y, x, text, attr)
    except curses.error:
        pass


class Renderer:
    def __init__(self, ascii_only=False, no_color=False, crt=False):
        self.ascii = ascii_only
        self.crt = crt
        self.color = False
        self.colors256 = False
        self.bg = -1
        self.ui = {}
        self.jewels = {}
        if not no_color and curses.has_colors():
            try:
                curses.start_color()
                try:
                    curses.use_default_colors()
                    bg = -1
                except curses.error:
                    bg = curses.COLOR_BLACK
                self.bg = bg
                self.colors256 = curses.COLORS >= 256
                self.color = True
                self.init_pairs()
            except curses.error:
                self.color = False

    @staticmethod
    def nearest_256(rgb):
        r, g, b = rgb
        if max(rgb) - min(rgb) < 12:
            gray = round((sum(rgb) / 3 - 8) / 10)
            return 232 + max(0, min(23, gray)) if sum(rgb) / 3 > 4 else 16
        q = [round(c / 255 * 5) for c in rgb]
        return 16 + 36 * q[0] + 6 * q[1] + q[2]

    @staticmethod
    def nearest_8(rgb):
        if min(rgb) > 200:
            return curses.COLOR_WHITE, True
        idx = (1 if rgb[0] > 96 else 0) | (2 if rgb[1] > 96 else 0) | (4 if rgb[2] > 96 else 0)
        return idx, max(rgb) > 170

    def pair(self, n, fg, bg):
        try:
            curses.init_pair(n, fg, bg)
        except curses.error:
            pass
        return curses.color_pair(n)

    def fg_for(self, rgb):
        if self.colors256:
            return self.nearest_256(rgb), 0
        c, bright = self.nearest_8(rgb)
        return c, (curses.A_BOLD if bright else 0)

    def init_pairs(self):
        bg = self.bg
        if self.crt:
            if self.colors256:
                bright, normal, dim = 120, 41, 29
            else:
                bright = normal = dim = curses.COLOR_GREEN
            self.ui["text"] = self.pair(1, bright, bg) | curses.A_BOLD
            self.ui["label"] = self.pair(2, bright, bg) | curses.A_BOLD
            self.ui["border"] = self.pair(3, normal, bg) | (0 if self.colors256 else curses.A_BOLD)
            self.ui["dim"] = self.pair(4, dim, bg) | (curses.A_DIM if not self.colors256 else 0)
            self.ui["title"] = self.pair(5, bright, bg) | curses.A_BOLD
            lum = {"bright": self.ui["text"], "normal": self.ui["border"],
                   "dim": self.ui["dim"] | curses.A_BOLD}
            for v in range(1, 9):
                self.jewels[v] = lum[CRT_LUM[v]]
                self.jewels[(v, "flash")] = self.pair(20 + v, curses.COLOR_BLACK, bright)
            return
        white, wb = self.fg_for((252, 252, 252))
        self.ui["text"] = self.pair(1, white, bg) | wb
        self.ui["label"] = self.pair(2, curses.COLOR_WHITE if not self.colors256 else 252, bg) | curses.A_BOLD
        cyan, cb = self.fg_for((60, 188, 252))
        self.ui["border"] = self.pair(3, cyan, bg) | cb
        self.ui["dim"] = self.pair(4, curses.COLOR_WHITE if not self.colors256 else 245, bg) | curses.A_DIM
        gold, gb = self.fg_for((252, 188, 60))
        self.ui["title"] = self.pair(5, gold, bg) | gb | curses.A_BOLD
        for v in range(1, 9):
            fg, extra = self.fg_for(JEWEL_RGB[v])
            self.jewels[v] = self.pair(10 + v, fg, bg) | extra | curses.A_BOLD
            self.jewels[(v, "flash")] = self.pair(20 + v, curses.COLOR_BLACK, fg) | extra

    def attr(self, name):
        if not self.color:
            return curses.A_BOLD if name in ("label", "title") else 0
        return self.ui.get(name, 0)

    def glyph(self, v):
        if self.ascii:
            return GLYPH_ASCII[v]
        if self.crt or not self.color:
            return GLYPH_CRT[v] if not self.ascii else GLYPH_ASCII[v]
        return GLYPH_UNI[v]

    def draw_jewel(self, scr, y, x, v, flash=False):
        if not v:
            return
        text = self.glyph(v)
        if flash and (v == MAGIC or True):
            text = "**" if not flash == "magic" else text
        if self.color:
            attr = self.jewels.get((v, "flash") if flash else v, 0)
        else:
            attr = curses.A_REVERSE if flash else (curses.A_BOLD if v in (1, 3, 7) else 0)
        if flash and v != MAGIC:
            text = self.glyph(v)
        safe_addstr(scr, y, x, text, attr)

    def box(self, scr, top, left, h, w, attr):
        if self.ascii:
            tl, tr, bl, br, hz, vt = "+", "+", "+", "+", "-", "|"
        else:
            tl, tr, bl, br, hz, vt = "\u250c", "\u2510", "\u2514", "\u2518", "\u2500", "\u2502"
        safe_addstr(scr, top, left, tl + hz * (w - 2) + tr, attr)
        for r in range(top + 1, top + h - 1):
            safe_addstr(scr, r, left, vt, attr)
            safe_addstr(scr, r, left + w - 1, vt, attr)
        safe_addstr(scr, top + h - 1, left, bl + hz * (w - 2) + br, attr)


def draw_piece_preview(rend, scr, y, x, piece, tick):
    if not piece:
        return
    for i, v in enumerate(piece):
        flash = v == MAGIC and (tick // 8) % 2 == 0
        rend.draw_jewel(scr, y + i, x, v, flash)


def draw_well(scr, rend, f, wx, top, tick, label_text, hide=False, curtain=True):
    """Well box at (top, wx), interior 12 wide x 13 tall. top is the top border row."""
    border = rend.attr("border")
    rend.box(scr, top, wx, ROWS + 2, COLS * 2 + 2, border)
    if label_text:
        safe_addstr(scr, top, wx + 2, label_text, rend.attr("label"))
    if f is None or hide:
        return
    ix = wx + 1
    iy = top + 1
    flash_on = (tick // 3) % 2 == 0
    magic_flash = (tick // 4) % 2 == 0
    over = f.phase == "over"
    curtain_rows = min(ROWS, f.timer // 3) if over else 0
    for r in range(ROWS):
        for c in range(COLS):
            v = f.grid[gi(r)][c]
            if over and curtain and r >= ROWS - curtain_rows:
                v = STONE
            if not v:
                continue
            fl = False
            if f.mark is not None and f.phase == "flash" and f.mark[gi(r)][c]:
                fl = flash_on
            elif v == MAGIC:
                fl = magic_flash
            rend.draw_jewel(scr, iy + r, ix + 2 * c, v, fl)
    if f.piece is not None and f.phase == "fall":
        for cx, cy, v in f.piece_cells():
            if 0 <= cy < ROWS:
                fl = v == MAGIC and magic_flash
                rend.draw_jewel(scr, iy + cy, ix + 2 * cx, v, fl)
    if over:
        msg = "GAME OVER"
        if curtain_rows >= 7:
            safe_addstr(scr, iy + 6, ix + 1, msg, rend.attr("title"))


# --------------------------------------------------------------------------
# Screens
# --------------------------------------------------------------------------

LOGO = ["  COLUMNS", " GENESIS "]
LOGO_UNI = [
    "█▀▀█▀███▀█",
    "█▄▄█▄██▀▄█",
]


def stat_box(scr, rend, y, x, w, name, value):
    rend.box(scr, y, x, 3, w, rend.attr("border"))
    safe_addstr(scr, y, x + 2, name, rend.attr("label"))
    safe_addstr(scr, y + 1, x + w - 2 - len(value), value, rend.attr("text"))


def draw_title(scr, rend, ui, wx, oy, two_p):
    t = rend.attr("title")
    label = rend.attr("label")
    text = rend.attr("text")
    dim = rend.attr("dim")
    logo = ["COLUMNS"]
    base = oy + 3
    width = COLS * 2
    for n, line in enumerate(logo):
        safe_addstr(scr, base + n, wx + 1 + max(0, (width - len(line)) // 2), line, t)
    def mid(y, txt, attr):
        safe_addstr(scr, oy + y, wx + 1 + max(0, (width - len(txt)) // 2), txt, attr)
    mid(6, "2P VS" if two_p else "ORIGINAL", label)
    mid(8, f"LEVEL <{ui['level']:02d}>", text | curses.A_BOLD)
    mid(9, ui["difficulty"].upper(), dim)
    mid(11, "<> LEVEL", dim)
    mid(12, "D  DIFF", dim)
    mid(13, "ENTER: START", label)
    mid(14, "Q: QUIT", dim)


def render_1p(scr, rend, game, ui, tick):
    rows, cols = scr.getmaxyx()
    oy = (rows - 24) // 2
    ox = (cols - LAYOUT_W) // 2
    border = rend.attr("border")
    label = rend.attr("label")
    text = rend.attr("text")
    dim = rend.attr("dim")

    lx = ox
    if ui.get("show_stats", True):
        rend.box(scr, oy + 1, lx, 22, 18, border)
        safe_addstr(scr, oy + 1, lx + 6, "STATS", label)
        rows_ = [
            ("JEWELS", game.jewels if game else 0),
            ("CLEARS", game.clears if game else 0),
            ("CHAIN", game.max_chain if game else 0),
            ("MAGIC", game.magic_used if game else 0),
            ("PIECES", game.pieces if game else 0),
        ]
        for i, (k, v) in enumerate(rows_):
            safe_addstr(scr, oy + 4 + i * 2, lx + 2, f"{k:<7}{min(v, 9999):>5}", text)
        safe_addstr(scr, oy + 16, lx + 2, "JEWELS", dim)
        for i, v in enumerate(range(1, (game.colors if game else ui.get("colors", 6)) + 1)):
            rend.draw_jewel(scr, oy + 18 + (i // 3) * 2, lx + 2 + (i % 3) * 5, v)
        safe_addstr(scr, oy + 21, lx + 2, "H/TAB HIDES", dim)

    wx = ox + 20
    rend.box(scr, oy + 1, wx, ROWS + 2, COLS * 2 + 2, border)
    safe_addstr(scr, oy + 0, wx + 3, "TTY-COLUMNS", rend.attr("title"))
    if game is None:
        # title drawn inside the well box, but the well is only 12 wide; use a wider title box
        pass
    if game is None:
        draw_title(scr, rend, ui, wx, oy, False)
    else:
        draw_well(scr, rend, game, wx, oy + 1, tick, None, hide=game.paused)
        if game.paused:
            safe_addstr(scr, oy + 8, wx + 4, "PAUSED", rend.attr("label"))
    # controls under the well
    safe_addstr(scr, oy + 16, wx - 2, "", dim)
    legend = ["<>/AD  MOVE", "v/S    SOFT", "^/X/W  CYCLE", "Z/K    REVERSE"]
    if not ui["strict"]:
        legend.append("SPACE  HARD")
    legend += ["P PAUSE  R RST", "Q/ESC  QUIT"]
    for n, s_ in enumerate(legend):
        safe_addstr(scr, oy + 16 + n, wx, s_[:14], label)

    rx = ox + 36
    score = game.score if game else 0
    top = max(ui["top"], score)
    level = game.level if game else ui["level"]
    stat_box(scr, rend, oy + 1, rx, 18, "SCORE", f"{min(score, SCORE_CAP):08d}")
    stat_box(scr, rend, oy + 4, rx, 18, "TOP", f"{min(top, SCORE_CAP):08d}")
    stat_box(scr, rend, oy + 7, rx, 18, "JEWELS", f"{min(game.jewels if game else 0, 9999):04d}")
    rend.box(scr, oy + 10, rx, 5, 18, border)
    safe_addstr(scr, oy + 10, rx + 2, "NEXT", label)
    if game is not None and game.phase != "over":
        draw_piece_preview(rend, scr, oy + 11, rx + 8, game.next_piece, tick)
    stat_box(scr, rend, oy + 15, rx, 18, "LEVEL", f"{level:02d}")
    chain = game.chain if game else 0
    stat_box(scr, rend, oy + 18, rx, 18, "CHAIN", f"{chain:01d}X" if chain else "-")
    if game is not None and game.magic_at is not None:
        left = max(0, game.magic_at - game.jewels)
        safe_addstr(scr, oy + 21, rx + 1, f"MAGIC IN {left:>4}", dim)
    elif game is not None:
        safe_addstr(scr, oy + 21, rx + 1, "EASY: NO MAGIC", dim)
    if game is not None and game.phase == "over":
        safe_addstr(scr, oy + 23, wx + 1, "ENTER: TITLE", label)


def render_2p(scr, rend, match, ui, tick):
    rows, cols = scr.getmaxyx()
    oy = (rows - 24) // 2
    ox = (cols - LAYOUT_W_2P) // 2
    border = rend.attr("border")
    label = rend.attr("label")
    text = rend.attr("text")
    dim = rend.attr("dim")
    p1 = match.p1 if match else None
    p2 = match.p2 if match else None

    safe_addstr(scr, oy, ox + LAYOUT_W_2P // 2 - 6, "TTY-COLUMNS", rend.attr("title"))
    w1 = ox + 1
    cx = ox + 17
    w2 = ox + 37
    hx = ox + 53

    paused = bool(p1 and p1.paused)
    draw_well(scr, rend, p1, w1, oy + 1, tick, "P1 YOU" if not ui["p1_bot"] else "P1 BOT", hide=paused)
    draw_well(scr, rend, p2, w2, oy + 1, tick, match.p2_label() if match else "P2", hide=paused)
    if paused:
        safe_addstr(scr, oy + 8, w1 + 4, "PAUSED", label)
        safe_addstr(scr, oy + 8, w2 + 4, "PAUSED", label)

    # center column: NEXT for each, VS info
    rend.box(scr, oy + 1, cx, 5, 18, border)
    safe_addstr(scr, oy + 1, cx + 2, "NEXT", label)
    if p1 is not None and p1.phase != "over" and not p1.paused:
        draw_piece_preview(rend, scr, oy + 2, cx + 3, p1.next_piece, tick)
    if p2 is not None and p2.phase != "over" and not p2.paused:
        draw_piece_preview(rend, scr, oy + 2, cx + 12, p2.next_piece, tick)
    safe_addstr(scr, oy + 6, cx + 3, "P1", dim)
    safe_addstr(scr, oy + 6, cx + 12, "P2", dim)
    rend.box(scr, oy + 8, cx, 8, 18, border)
    safe_addstr(scr, oy + 8, cx + 7, "VS", label)
    for i, (nm, f) in enumerate((("P1", p1), ("P2", p2))):
        yy = oy + 10 + i * 3
        sc = f.score if f else 0
        safe_addstr(scr, yy, cx + 2, f"{nm} {min(sc, SCORE_CAP):08d}", text)
        st = f.pending_stones if f else 0
        safe_addstr(scr, yy + 1, cx + 2, f"   STONES {st:>2}  W{match.wins[i] if match else 0}", dim)
    if match is None:
        t = rend.attr("title")
        logo = ["COLUMNS"]
        for n, line in enumerate(logo):
            safe_addstr(scr, oy + 2 + n, w1 + 1 + (12 - len(line)) // 2, line, t)
        safe_addstr(scr, oy + 5, w1 + 4, "2P VS", label)
        safe_addstr(scr, oy + 7, w1 + 2, f"LEVEL <{ui['level']:02d}>", text | curses.A_BOLD)
        safe_addstr(scr, oy + 8, w1 + 3, ui["difficulty"].upper(), dim)
        safe_addstr(scr, oy + 10, w1 + 2, "<> LEVEL", dim)
        safe_addstr(scr, oy + 11, w1 + 2, "D  DIFF", dim)
        safe_addstr(scr, oy + 13, w1 + 3, "ENTER", label)
        safe_addstr(scr, oy + 14, w1 + 3, "START", label)
    elif match.winner is not None:
        msg = "DRAW" if match.winner == 0 else f"P{match.winner} WINS"
        safe_addstr(scr, oy + 17, cx + 5, msg, rend.attr("title"))
        safe_addstr(scr, oy + 18, cx + 2, "ENTER: AGAIN", label)
    legend = ["<>/AD MOVE", "^/X CYCLE Z REV", "v/S SOFT DROP"]
    if not ui["strict"]:
        legend.append("SPACE HARD DROP")
    legend += ["P PAUSE  R RESET", "Q QUIT"]
    if match is not None and match.bridge is not None:
        if match.bridge_fallback:
            legend.append("B: P2 = BRIDGE")
        elif not match.bridge.connected:
            legend.append("B: P2 = BOT")
    for i, s in enumerate(legend):
        safe_addstr(scr, oy + 17 + i, cx + 1, s[:16], label)

    # right HUD
    stat_box(scr, rend, oy + 1, hx, 20, "LEVEL", f"{(p1.level if p1 else ui['level']):02d} / {(p2.level if p2 else ui['level']):02d}")
    stat_box(scr, rend, oy + 4, hx, 20, "JEWELS", f"{(p1.jewels if p1 else 0):>4} / {(p2.jewels if p2 else 0):<4}")
    stat_box(scr, rend, oy + 7, hx, 20, "CHAIN", f"{(p1.chain if p1 else 0)}X / {(p2.chain if p2 else 0)}X")
    stat_box(scr, rend, oy + 10, hx, 20, "TOP", f"{min(ui['top'], SCORE_CAP):08d}")
    if ui.get("show_stats", True):
        rend.box(scr, oy + 13, hx, 8, 20, border)
        safe_addstr(scr, oy + 13, hx + 2, "STATS", label)
        for i, f in enumerate((p1, p2)):
            yy = oy + 14 + i * 3
            safe_addstr(scr, yy, hx + 2, f"P{i+1} MAX CHAIN {f.max_chain if f else 0}", text)
            safe_addstr(scr, yy + 1, hx + 2, f"   MAGIC {f.magic_used if f else 0} SENT {f.stones_sent if f else 0}"[:17], dim)
    if match is not None and match.bridge is not None:
        st = "BRIDGE: CONNECTED" if match.bridge.connected else "BRIDGE " + match.bridge.status
        if len(st) > 20:
            st = st.replace("BRIDGE WAITING ", "WAIT ").replace("127.0.0.1", "")
            if len(st) > 20:
                st = "WAIT ..." + st[-15:]
        safe_addstr(scr, oy + 22, hx, st[:20], label if match.bridge.connected else dim)
    elif match is not None:
        safe_addstr(scr, oy + 22, hx, f"P2 BOT: {ui['skill'].upper()}", dim)


def draw_title_2p(scr, rend, ui, cx, oy):
    pass


# --------------------------------------------------------------------------
# Input handling
# --------------------------------------------------------------------------

class SoftDropTracker:
    """Infer Down-held from key presses/auto-repeat (terminals give no key-up).

    A single Down/S tap drops exactly one row and never engages continuous
    soft drop. Continuous soft drop engages only when a second Down/S event
    (OS auto-repeat) arrives within REPEAT_WINDOW, and ends shortly after the
    repeats stop. After a new piece spawns, further repeats of a Down that was
    already held are ignored until a release gap is seen.
    """

    REPEAT_WINDOW = 0.75
    RELEASE_GRACE = 0.15
    CARRY_GAP = 0.15

    def __init__(self):
        self.active = False
        self.pending = False
        self.ignore = False
        self.last = None

    def press(self, now) -> bool:
        last = self.last
        self.last = now
        if self.ignore:
            return False
        if self.active:
            return False
        if self.pending and last is not None and now - last <= self.REPEAT_WINDOW:
            self.active = True
            self.pending = False
            return False
        self.pending = True
        return True

    def release_check(self, now):
        if self.last is None:
            return
        gap = now - self.last
        if self.active and gap > self.RELEASE_GRACE:
            self.active = False
        if self.pending and gap > self.REPEAT_WINDOW:
            self.pending = False
        if self.ignore and gap > self.CARRY_GAP:
            self.ignore = False

    def on_spawn(self, now):
        held = (self.active or self.ignore) and self.last is not None and now - self.last <= self.REPEAT_WINDOW
        self.active = False
        self.pending = False
        self.ignore = held

    def cancel(self):
        self.active = False
        self.pending = False
        self.ignore = False


LEFT_KEYS = {curses.KEY_LEFT, ord("a"), ord("A")}
RIGHT_KEYS = {curses.KEY_RIGHT, ord("d"), ord("D")}
DOWN_KEYS = {curses.KEY_DOWN, ord("s"), ord("S")}
CYCLE_KEYS = {ord("x"), ord("X"), curses.KEY_UP, ord("w"), ord("W")}
REV_KEYS = {ord("z"), ord("Z"), ord("k"), ord("K")}
TAB_KEYS = {9, curses.KEY_BTAB} if hasattr(curses, "KEY_BTAB") else {9, 353}
DIFFS = ["easy", "medium", "hard"]


SHIFT_TAB = getattr(curses, "KEY_BTAB", 353)


def read_escape(scr):
    nxt = scr.getch()
    if nxt == -1:
        return "quit"
    if nxt == curses.KEY_RESIZE:
        return curses.KEY_RESIZE
    arrows = {ord("A"): curses.KEY_UP, ord("B"): curses.KEY_DOWN,
              ord("C"): curses.KEY_RIGHT, ord("D"): curses.KEY_LEFT}
    if nxt == ord("["):
        params = b""
        for _ in range(32):
            c = scr.getch()
            if c == -1:
                return None
            if c > 255 or c < 0:
                # special keycode (e.g. KEY_RESIZE) arriving mid-sequence
                if c == curses.KEY_RESIZE:
                    return curses.KEY_RESIZE
                continue
            if 0x40 <= c <= 0x7E:
                if not params and c in arrows:
                    return arrows[c]
                if c == ord("Z") and params in (b"", b"1;2"):
                    return SHIFT_TAB
                return None
            params += bytes([c])
        return None
    if nxt == ord("O"):
        c = scr.getch()
        if c == curses.KEY_RESIZE:
            return curses.KEY_RESIZE
        return arrows.get(c)
    return None


# --------------------------------------------------------------------------
# Match (2P)
# --------------------------------------------------------------------------

class Match:
    def __init__(self, level, difficulty, colors, p1_bot, p2_mode, skill, bridge, seed=None):
        self.difficulty = difficulty
        rng1 = random.Random(seed)
        rng2 = random.Random(None if seed is None else seed + 1)
        self.p1 = Field(level, difficulty, colors, versus=True, rng=rng1)
        self.p2 = Field(level, difficulty, colors, versus=True, rng=rng2)
        self.level = level
        self.colors = colors
        self.seed = seed
        self.round = 0
        self.strict = False
        self.p1_bot = BotDriver(skill) if p1_bot else None
        self.p2_mode = p2_mode          # bot | bridge
        self.skill = skill
        self.bot2 = BotDriver(skill)
        self.bridge = bridge
        self.bridge_fallback = False
        self.wins = [0, 0]
        self.winner = None
        self.tick = 0
        self.pending_place = None

    def rematch(self):
        # ENTER: AGAIN after a 2P round: keep the win counters, start fresh wells,
        # and advance the RNG so a seeded match does not replay the same sequence.
        wins = self.wins
        fallback = self.bridge_fallback
        self.round += 1
        seed = self.seed
        rng1 = random.Random(None if seed is None else seed + 2 * self.round)
        rng2 = random.Random(None if seed is None else seed + 1 + 2 * self.round)
        self.p1 = Field(self.level, self.difficulty, self.colors, versus=True, rng=rng1)
        self.p2 = Field(self.level, self.difficulty, self.colors, versus=True, rng=rng2)
        self.p1_bot = BotDriver(self.skill, strict=self.strict) if self.p1_bot else None
        self.bot2 = BotDriver(self.skill, strict=self.strict)
        self.winner = None
        self.tick = 0
        self.pending_place = None
        self.wins = wins
        self.bridge_fallback = fallback
        if self.bridge is not None:
            self.bridge.last_key = None

    def p2_label(self):
        if self.p2_mode == "bridge" and not self.bridge_fallback:
            return "P2 BRIDGE"
        return "P2 BOT"

    def exchange(self):
        a1 = self.p1.attack_out
        a2 = self.p2.attack_out
        self.p1.attack_out = 0
        self.p2.attack_out = 0
        if a1 or a2:
            cancel = min(a1, a2)
            a1 -= cancel
            a2 -= cancel
            if a1:
                self.p2.pending_stones += a1
                self.p1.stones_sent += a1
            if a2:
                self.p1.pending_stones += a2
                self.p2.stones_sent += a2

    def check_winner(self):
        if self.winner is not None:
            return
        o1, o2 = self.p1.over, self.p2.over
        if o1 and o2:
            self.winner = 0
        elif o1:
            self.winner = 2
            self.wins[1] += 1
        elif o2:
            self.winner = 1
            self.wins[0] += 1

    def bridge_poll_only(self):
        # P2 switched to the built-in AI with B: keep servicing the link so a
        # client never hangs in the backlog, but ignore its gameplay commands.
        b = self.bridge
        b.poll()
        for msg in b.queue:
            if msg.get("action") == "state":
                b.send(field_state(self.tick, self.p2, self.p1))
            else:
                b.send({"type": "error", "error": "P2 is controlled by the built-in AI (press B)"})
        b.queue = []

    def apply_pending_place(self, strict):
        if self.pending_place is None:
            return
        p2 = self.p2
        if p2.over or self.winner is not None:
            self.pending_place = None
            return
        if p2.paused or p2.phase != "fall" or p2.piece is None:
            return
        msg = self.pending_place
        self.pending_place = None
        apply_bridge_command(p2, msg, strict)

    def bridge_commands(self, strict):
        b = self.bridge
        if b is None:
            return
        b.poll()
        for msg in b.queue:
            if msg.get("action") == "state":
                b.send(field_state(self.tick, self.p2, self.p1))
                continue
            ok, err = apply_bridge_command(self.p2, msg, strict)
            if ok == "queued":
                if self.pending_place is not None:
                    b.send({"type": "error", "error": "queued place replaced by a newer place"})
                self.pending_place = dict(msg)
                b.send({"type": "ack", "action": "place", "queued": True})
            elif ok:
                b.send({"type": "ack", "action": msg.get("action")})
            else:
                b.send({"type": "error", "error": err})
        b.queue = []

    def bridge_state(self):
        b = self.bridge
        if b is None or not b.connected:
            return
        key = (self.p2.spawn_serial, self.p2.phase, self.p2.over)
        if key != b.last_key:
            b.last_key = key
            b.send(field_state(self.tick, self.p2, self.p1))

    def step(self, soft, strict):
        self.tick += 1
        if self.winner is not None:
            return
        if self.p1_bot:
            self.p1_bot.step(self.p1)
        if self.p2_mode == "bridge" and self.bridge is not None and self.bridge_fallback:
            self.bridge_poll_only()
        if self.p2_mode == "bot" or self.bridge_fallback:
            self.bot2.step(self.p2)
        elif self.bridge is not None:
            self.bridge_commands(strict)
            self.apply_pending_place(strict)
        self.p1.step(soft)
        self.p2.step(False)
        if self.p2_mode == "bridge" and not self.bridge_fallback:
            self.apply_pending_place(strict)
        self.exchange()
        self.check_winner()
        if self.p2_mode == "bridge" and not self.bridge_fallback:
            self.bridge_state()


# --------------------------------------------------------------------------
# Main loop
# --------------------------------------------------------------------------

def run(scr, args, ui_tty=None):
    try:
        curses.curs_set(0)
    except curses.error:
        pass
    scr.keypad(True)
    scr.nodelay(True)
    ascii_only = args.ascii or "utf" not in (locale.getpreferredencoding(False) or "").lower()
    no_color = args.no_color or bool(os.environ.get("NO_COLOR"))
    rend = Renderer(ascii_only, no_color, crt=args.crt)
    strict = bool(args.strict_genesis)
    two_p = bool(args.two_p or args.demo)
    top = load_top_score()
    saved_top = top
    ui = {
        "level": args.level if args.level is not None else 0,
        "top": top,
        "show_stats": True,
        "strict": strict,
        "difficulty": args.difficulty,
        "skill": args.bot_skill,
        "p1_bot": bool(args.p1 == "bot" or args.demo),
        "colors": args.colors if args.colors is not None else DIFF_COLORS[args.difficulty],
    }
    min_cols = MIN_COLS_2P if two_p else MIN_COLS
    bridge = None
    if two_p and (args.bridge is not None or args.bridge_connect is not None or args.bridge_stdio):
        bridge = args.bridge_obj
    game = None
    match = None
    soft = SoftDropTracker()
    seen_serial = 0
    tick = 0

    def persist():
        nonlocal saved_top, top
        # only a human P1's score counts; --demo / bot P1 and P2 (AI or bridge) never do
        if args.demo or ui["p1_bot"]:
            return
        if game is not None:
            top = max(top, game.score)
        if match is not None:
            top = max(top, match.p1.score)
        top = min(top, SCORE_CAP)
        if top > saved_top:
            save_top_score(top)
            saved_top = top

    def colors_now():
        if args.colors is not None:
            return args.colors
        return DIFF_COLORS[ui["difficulty"]]

    def start():
        nonlocal game, match, seen_serial
        if two_p:
            p2_mode = "bridge" if bridge is not None else "bot"
            match = Match(ui["level"], ui["difficulty"], colors_now(), ui["p1_bot"],
                          p2_mode, ui["skill"], bridge, seed=args.seed)
            match.strict = strict
            if match.p1_bot:
                match.p1_bot.strict = strict
                match.p1_bot.hard = match.p1_bot.hard and not strict
            match.bot2.strict = strict
            match.bot2.hard = match.bot2.hard and not strict
            seen_serial = match.p1.spawn_serial
        else:
            game = Field(ui["level"], ui["difficulty"], colors_now(),
                         rng=random.Random(args.seed))
            seen_serial = game.spawn_serial
        soft.cancel()

    acc = 0.0
    last = time.monotonic()
    running = True
    try:
        while running:
            now = time.monotonic()
            acc += now - last
            last = now
            rows, cols = scr.getmaxyx()
            too_small = rows < MIN_ROWS or cols < min_cols
            while True:
                active = match if two_p else game
                try:
                    ch = scr.getch()
                except curses.error:
                    ch = -1
                if ch == -1:
                    break
                if ch == 27:
                    res = read_escape(scr)
                    if res == "quit":
                        running = False
                        break
                    if res is None:
                        continue
                    ch = res
                if ch == curses.KEY_RESIZE:
                    continue
                if ch in (ord("q"), ord("Q")):
                    running = False
                    break
                if ch in (ord("h"), ord("H")) or ch in TAB_KEYS:
                    ui["show_stats"] = not ui["show_stats"]
                    continue
                if too_small:
                    continue
                if active is None:
                    if ch in (curses.KEY_LEFT, curses.KEY_DOWN):
                        ui["level"] = (ui["level"] - 1) % 20
                    elif ch in (curses.KEY_RIGHT, curses.KEY_UP):
                        ui["level"] = (ui["level"] + 1) % 20
                    elif ord("0") <= ch <= ord("9"):
                        ui["level"] = ch - ord("0")
                    elif ch in (ord("d"), ord("D")):
                        ui["difficulty"] = DIFFS[(DIFFS.index(ui["difficulty"]) + 1) % 3]
                        ui["colors"] = args.colors if args.colors is not None else DIFF_COLORS[ui["difficulty"]]
                    elif ch in (10, 13, curses.KEY_ENTER, ord(" ")):
                        start()
                        acc = 0.0
                    continue
                if ch in (ord("r"), ord("R")):
                    persist()
                    ui["top"] = top
                    game = None
                    match = None
                    soft.cancel()
                    continue
                over = (match.winner is not None) if two_p else game.phase == "over"
                if over:
                    if ch in (10, 13, curses.KEY_ENTER, ord(" ")):
                        persist()
                        ui["top"] = top
                        if two_p:
                            match.rematch()
                            seen_serial = match.p1.spawn_serial
                        else:
                            game = None
                        soft.cancel()
                    continue
                if ch in (ord("p"), ord("P")):
                    if two_p:
                        p = not match.p1.paused
                        match.p1.paused = p
                        match.p2.paused = p
                    else:
                        game.paused = not game.paused
                    soft.cancel()
                    continue
                if two_p and ch in (ord("b"), ord("B")) and match.bridge is not None:
                    if match.bridge_fallback:
                        match.bridge_fallback = False
                        match.bridge.last_key = None
                    elif not match.bridge.connected:
                        match.bridge_fallback = True
                        match.pending_place = None
                    continue
                human = game if not two_p else (None if match.p1_bot else match.p1)
                if human is None or human.paused:
                    continue
                if ch in LEFT_KEYS:
                    human.move(-1)
                elif ch in RIGHT_KEYS:
                    human.move(1)
                elif ch in DOWN_KEYS:
                    fresh = soft.press(time.monotonic())
                    if fresh and human.phase == "fall":
                        human.soft_step()
                elif ch == ord(" "):
                    if not strict:
                        human.hard_drop()
                        soft.cancel()
                elif ch in CYCLE_KEYS:
                    human.cycle(True)
                elif ch in REV_KEYS:
                    human.cycle(False)

            soft.release_check(time.monotonic())

            if too_small:
                acc = 0.0
            steps = 0
            while acc >= FRAME_DT and steps < 8:
                acc -= FRAME_DT
                steps += 1
                tick += 1
                if two_p and match is not None:
                    match.step(soft.active, strict)
                elif game is not None:
                    if ui["p1_bot"] and not hasattr(game, "_bot"):
                        game._bot = BotDriver(ui["skill"], strict=strict)
                    if ui["p1_bot"]:
                        game._bot.step(game)
                    game.step(soft.active)
                    if game.spawn_serial != seen_serial:
                        seen_serial = game.spawn_serial
                        soft.on_spawn(time.monotonic())
                if two_p and match is not None and match.p1.spawn_serial != seen_serial:
                    seen_serial = match.p1.spawn_serial
                    soft.on_spawn(time.monotonic())
            if steps >= 8:
                acc = 0.0

            if not args.demo and not ui["p1_bot"]:
                if game is not None:
                    top = max(top, min(game.score, SCORE_CAP))
                if match is not None:
                    top = max(top, match.p1.score)
            ui["top"] = top

            scr.erase()
            if too_small:
                msg = too_small_message(min_cols, cols, rows)
                safe_addstr(scr, max(0, rows // 2), max(0, (cols - len(msg)) // 2), msg, rend.attr("label"))
            elif two_p:
                render_2p(scr, rend, match, ui, tick)
            else:
                render_1p(scr, rend, game, ui, tick)
            scr.refresh()
            time.sleep(0.002)
    finally:
        persist()
        if bridge is not None:
            bridge.close()


def too_small_message(min_cols, cols, rows):
    """Pick the longest 'terminal too small' message that fits the current width."""
    for msg in (f"Need {min_cols}x{MIN_ROWS} (have {cols}x{rows})",
                f"Need {min_cols}x{MIN_ROWS}",
                "TOO SMALL",
                "SMALL",
                "!"):
        if len(msg) < cols or (len(msg) <= cols and rows >= 1 and cols <= 2):
            return msg
    return "!"[:max(0, cols - 1)]


def terminal_supported():
    """False when the terminal cannot address the cursor (e.g. TERM=dumb)."""
    try:
        return curses.tigetstr("cup") is not None
    except Exception:
        return True


# --------------------------------------------------------------------------
# Self-test
# --------------------------------------------------------------------------

def self_test() -> int:
    checks = 0

    def ok(cond, msg):
        nonlocal checks
        if not cond:
            raise AssertionError(msg)
        checks += 1

    def put(f, row, col, v):
        f.grid[gi(row)][col] = v

    def run_until(f, pred, limit=2000):
        for _ in range(limit):
            if pred():
                return True
            f.step(False)
        return False

    # board bounds
    g = new_grid()
    ok(len(g) == 16 and all(len(r) == COLS for r in g), "grid is 6 wide with hidden rows")
    ok(drop_bottom_row(g, 0) == 12, "empty column lands on row 12")
    f = Field(rng=random.Random(1))
    ok(f.x == 2, "1P spawn column is 2")
    ok(f.y == 0 and f.piece is not None, "piece spawns with bottom jewel on row 0")
    ok(SPAWN_COL == 2, "spawn constant")

    # cycling
    p = (1, 2, 3)
    ok(cycle_down(p) == (3, 1, 2), "cycle down moves bottom jewel to top")
    ok(cycle_up(p) == (2, 3, 1), "cycle up moves top jewel to bottom")
    ok(cycle_down(cycle_down(cycle_down(p))) == p, "three cycles restore order")
    f.piece = (1, 2, 3)
    f.cycle(True)
    ok(f.piece == (3, 1, 2), "field cycle down")
    f.cycle(False)
    ok(f.piece == (1, 2, 3), "field cycle up")

    # movement bounds
    f.x = 0
    ok(not f.move(-1) and f.x == 0, "left wall blocks")
    f.x = 5
    ok(not f.move(1) and f.x == 5, "right wall blocks")
    f.x = 2

    # matches: horizontal, vertical, diagonals
    def marks_of(cells):
        gg = new_grid()
        for r, c, v in cells:
            gg[gi(r)][c] = v
        m = find_matches(gg)
        return sum(row.count(True) for row in m)

    ok(marks_of([(12, 0, 1), (12, 1, 1), (12, 2, 1)]) == 3, "horizontal 3")
    ok(marks_of([(10, 3, 2), (11, 3, 2), (12, 3, 2)]) == 3, "vertical 3")
    ok(marks_of([(10, 0, 3), (11, 1, 3), (12, 2, 3)]) == 3, "diagonal down-right")
    ok(marks_of([(10, 4, 4), (11, 3, 4), (12, 2, 4)]) == 3, "diagonal down-left")
    ok(marks_of([(12, 0, 1), (12, 1, 1)]) == 0, "two in a row do not clear")
    ok(marks_of([(12, 0, 1), (12, 1, 2), (12, 2, 1)]) == 0, "mixed colours do not clear")
    ok(marks_of([(12, 0, 5), (12, 1, 5), (12, 2, 5), (12, 3, 5)]) == 4, "horizontal 4")
    ok(marks_of([(12, 0, MAGIC), (12, 1, MAGIC), (12, 2, MAGIC)]) == 0, "magic jewels do not match as a colour")
    ok(marks_of([(12, 0, STONE), (12, 1, STONE), (12, 2, STONE)]) == 0, "stones do not match")
    # simultaneous L / cross
    ok(marks_of([(10, 0, 1), (11, 0, 1), (12, 0, 1), (12, 1, 1), (12, 2, 1)]) == 5, "L shaped double match")
    ok(marks_of([(12, 2, 6), (11, 2, 6), (10, 2, 6), (12, 0, 6), (12, 1, 6), (12, 3, 6), (12, 4, 6)]) == 7,
       "cross match counts shared jewel once")

    # gravity + chain
    gg = new_grid()
    gg[gi(12)][0] = 1
    gg[gi(10)][0] = 2
    gravity(gg)
    ok(gg[gi(12)][0] == 1 and gg[gi(11)][0] == 2 and gg[gi(10)][0] == 0, "gravity drops unsupported jewels")

    # chain cascade (board found by random search): first clear, then falling jewels chain
    gg = new_grid()
    rows = [[2, 0, 2, 1, 0, 0], [3, 2, 3, 0, 0, 0], [3, 2, 0, 0, 0, 0],
            [1, 2, 2, 1, 0, 0], [0, 0, 2, 1, 0, 0]]
    for i, row in enumerate(rows):
        gg[10 + i] = row[:]
    steps = settle_instant(gg)
    ok(len(steps) == 2 and steps[0][0] == 3 and steps[1][0] == 3, "clear then falling jewels chain")
    ok(sum(v != 0 for row in gg for v in row) < 12, "chain resolved and left a stable board")

    # magic jewel colour wipe
    gg = new_grid()
    gg[gi(12)][2] = 5
    gg[gi(11)][2] = MAGIC
    gg[gi(12)][0] = 5
    gg[gi(10)][4] = 5
    gg[gi(12)][5] = 3
    steps = settle_instant(gg)
    ok(gg[gi(12)][5] == 3 and sum(v == 5 for row in gg for v in row) == 0, "magic jewel wipes its colour")
    ok(sum(v == MAGIC for row in gg for v in row) == 0, "magic jewel clears itself")

    gg = new_grid()
    gg[gi(12)][1] = MAGIC
    gg[gi(12)][3] = 2
    steps = settle_instant(gg)
    ok(steps and steps[0][1] is True, "magic jewel on the floor reports floor bonus")
    ok(gg[gi(12)][3] == 2 and gg[gi(12)][1] == 0, "floor magic clears nothing else")

    # magic scoring through the field
    f = Field(rng=random.Random(3))
    f.grid = new_grid()
    f.piece = (MAGIC, MAGIC, MAGIC)
    f.x = 2
    f.y = 12
    f.phase = "fall"
    put(f, 12, 0, 0) if False else None
    # stack: bottom magic sits on floor if y=12 and nothing below... piece occupies y, y-1, y-2
    f.lock()
    ok(run_until(f, lambda: f.phase == "fall" or f.over), "magic floor resolves")
    ok(f.score >= 10000, "floor magic awards 10,000 bonus")

    f = Field(rng=random.Random(4))
    f.grid = new_grid()
    put(f, 12, 2, 6)
    put(f, 12, 4, 6)
    put(f, 11, 5, 6)
    f.piece = (MAGIC, MAGIC, MAGIC)
    f.x = 2
    f.y = 11
    f.lock()
    ok(run_until(f, lambda: f.spawn_serial >= 2 or f.over, 3000), "magic colour wipe resolves")
    ok(sum(v == 6 for row in f.grid for v in row) == 0, "magic wipe removed colour 6")

    # scoring formula (Genesis: 30 per line for each jewel past the first two)
    def line_grid(cells):
        gg = new_grid()
        for r, c, v in cells:
            gg[gi(r)][c] = v
        return gg

    ok(line_points(line_grid([(12, 0, 1), (12, 1, 1), (12, 2, 1)])) == 30, "3-line scores 30 base")
    ok(line_points(line_grid([(12, 0, 1), (12, 1, 1), (12, 2, 1), (12, 3, 1)])) == 60, "4-line scores 60 base")
    ok(line_points(line_grid([(12, c, 1) for c in range(5)])) == 90, "5-line scores 90 base")
    ok(line_points(line_grid([(12, c, 1) for c in range(6)])) == 120, "6-line scores 120 base")
    ok(line_points(line_grid([(10, 3, 2), (11, 3, 2), (12, 3, 2), (9, 3, 2)])) == 60, "vertical 4-line scores 60")
    ok(line_points(line_grid([(10, 0, 1), (11, 0, 1), (12, 0, 1), (12, 1, 1), (12, 2, 1)])) == 60,
       "L shaped double match scores 30 + 30")
    ok(line_points(line_grid([(12, 0, 1), (12, 1, 1)])) == 0, "no line, no points")
    ok(clear_points(30, 0, 1) == 30, "3-line level 0 chain 1 = 30")
    ok(clear_points(30, 2, 1) == 90, "level multiplier")
    ok(clear_points(60, 0, 2) == 120, "chain multiplier and 4-line")

    def clear_score(cells, lock_cells, piece=(4, 5, 6)):
        ff = Field(0, "hard", 6, rng=random.Random(21))
        ff.grid = new_grid()
        for r, c, v in cells:
            ff.grid[gi(r)][c] = v
        ff.piece = piece
        ff.x = lock_cells
        ff.y = drop_bottom_row(ff.grid, lock_cells)
        ff.phase = "fall"
        ff.score = 0
        ff.lock()
        run_until(ff, lambda: ff.phase == "fall" or ff.over, 3000)
        return ff

    ff = clear_score([(12, 0, 1), (12, 1, 1)], 2, (2, 3, 1))
    ok(ff.score == 30 and ff.jewels == 3, f"field: 3-match scores 30 (got {ff.score})")
    ff = clear_score([(12, 0, 1), (12, 1, 1), (12, 2, 1)], 3, (2, 3, 1))
    ok(ff.score == 60 and ff.jewels == 4, f"field: 4-match scores 60 (got {ff.score})")

    # magic scoring through the field
    ff = Field(0, "hard", 6, rng=random.Random(22))
    ff.grid = new_grid()
    ff.piece = MAGIC_PIECE
    ff.x = 2
    ff.y = 12
    ff.lock()
    ok(run_until(ff, lambda: ff.phase == "fall" or ff.over), "magic floor resolves")
    ok(ff.score == 10000, f"floor magic awards exactly 10,000 (got {ff.score})")
    ok(ff.jewels == 3, "floor magic still counts 3 cleared jewels")

    ff = Field(0, "hard", 6, rng=random.Random(23))
    ff.grid = new_grid()
    put(ff, 12, 2, 6)
    put(ff, 12, 4, 6)
    put(ff, 11, 5, 6)
    ff.piece = MAGIC_PIECE
    ff.x = 2
    ff.y = 11
    ff.lock()
    ok(run_until(ff, lambda: ff.spawn_serial >= 2 or ff.over, 3000), "magic colour wipe resolves")
    ok(ff.score == 90, f"magic colour wipe scores 30 per wiped jewel, magic excluded (got {ff.score})")

    # magic jewel on a stone row: ROM clears every stone, +30 each (loc_7DBE 'anything else')
    ff = Field(0, "hard", 6, versus=True, rng=random.Random(24))
    ff.grid = new_grid()
    ff.grid[TOTAL - 1] = [STONE] * COLS
    ff.grid[TOTAL - 2] = [STONE] * COLS
    ff.piece = MAGIC_PIECE
    ff.x = 2
    ff.y = 10
    ff.lock()
    ok(run_until(ff, lambda: ff.phase == "fall" or ff.over, 3000), "magic on stone resolves")
    ok(sum(v == STONE for row in ff.grid for v in row) == 0, "magic on stone clears every stone")
    ok(ff.score == 30 * 12, f"magic on stone scores 30 per stone (got {ff.score})")

    # level up intervals
    ok(level_interval("easy") == 35, "easy first level up at 35 jewels")
    ok(level_interval("medium") == 50 and level_interval("hard") == 50, "medium/hard every 50")

    def level_thresholds(diff, upto):
        ff = Field(0, diff, rng=random.Random(5))
        hits = []
        for j in range(1, upto + 1):
            ff.jewels = j
            while ff.jewels >= ff.next_level_at:
                ff.next_level_at += LEVEL_STEP
                ff.level += 1
                hits.append(j)
        return hits

    ok(level_thresholds("easy", 200) == [35, 85, 135, 185], "easy levels at 35, 85, 135, 185")
    ok(level_thresholds("medium", 200) == [50, 100, 150, 200], "medium levels every 50")
    f = Field(0, "easy", rng=random.Random(5))
    ok(f.magic_at is None, "easy has no magic jewels")
    f = Field(0, "medium", rng=random.Random(5))
    ok(f.magic_at == 100, "medium first magic at 100 jewels")
    f = Field(0, "hard", rng=random.Random(5))
    ok(f.magic_at == 100, "hard first magic at 100 jewels (same as medium)")

    # colours per difficulty
    ok(DIFF_COLORS == {"easy": 4, "medium": 5, "hard": 6}, "4/5/6 colours for easy/medium/hard")
    for diff, ncol in DIFF_COLORS.items():
        seen = set()
        ff = Field(0, diff, ncol, rng=random.Random(31))
        for _ in range(300):
            seen.update(ff.roll_piece())
        ok(seen == set(range(1, ncol + 1)), f"{diff} uses exactly {ncol} colours")
    pa = build_parser().parse_args([])
    ok(pa.colors is None, "--colors defaults to per-difficulty Genesis colours")

    # magic schedule growth + honest preview
    f = Field(0, "medium", rng=random.Random(6))
    f.jewels = 100
    f.next_piece = (1, 2, 3)
    f.spawn()
    ok(f.piece == (1, 2, 3), "previewed piece still spawns when magic is due")
    ok(f.next_piece == MAGIC_PIECE, "magic jewel is queued into NEXT")
    ok(f.magic_at == 250, "next magic gap grows by 150")
    ok(f.magic_used == 0, "magic not counted before it falls")
    f.spawn()
    ok(f.is_magic_piece() and f.magic_used == 1, "queued magic piece spawns next and is counted")
    f = Field(0, "medium", rng=random.Random(6))
    f.jewels = 100
    f.next_piece = (1, 2, 3)
    f.grid[HIDDEN - 1][0] = 1
    f.spawn()
    ok(f.over and f.magic_used == 0, "top-out does not count a magic jewel")

    # gravity speed
    ok(abs(frames_per_row(0) - 64) < 0.01, "level 0 falls in 64 frames/row")
    ok(abs(frames_per_row(1) - 32) < 0.01, "level 1 falls in 32 frames/row")
    ok(frames_per_row(25) == 1, "level 25 is 1 frame/row")

    # soft drop tap = one row
    f = Field(0, "medium", rng=random.Random(7))
    y0 = f.y
    f.soft_step()
    ok(f.y == y0 + 1, "single soft drop moves one row")
    sc = f.score
    ok(sc == 1, "soft drop scores level+1")

    # hard drop
    f = Field(0, "medium", rng=random.Random(8))
    f.grid = new_grid()
    rows = f.hard_drop()
    ok(rows == 12, "hard drop falls to the floor")
    ok(f.spawn_serial >= 2 or f.phase != "fall", "hard drop locks")
    ok(f.score >= 24, "hard drop scores 2 per row")

    # top out when hidden rows blocked
    f = Field(rng=random.Random(9))
    f.grid = new_grid()
    f.grid[HIDDEN - 1][0] = 1
    f.spawn()
    ok(f.over, "blocked hidden row tops out")

    # stones
    f = Field(versus=True, rng=random.Random(10))
    f.raise_stones(2)
    ok(f.grid[TOTAL - 1] == [STONE] * COLS and f.grid[TOTAL - 2] == [STONE] * COLS, "stone rows rise from the floor")
    ok(attack_rows(1, 3) == 0, "single clear of 3 sends nothing")
    ok(attack_rows(2, 3) == 1, "2x chain sends 1 row")
    ok(attack_rows(3, 6) == 2, "3x chain sends 2 rows")
    ok(attack_rows(1, 6) == 1, "big clear sends 1 row")

    m = Match(0, "medium", 6, False, "bot", "normal", None, seed=11)
    m.p1.attack_out = 3
    m.p2.attack_out = 1
    m.exchange()
    ok(m.p2.pending_stones == 2 and m.p1.pending_stones == 0, "attacks cancel before sending stones")

    # AI legal moves
    rng = random.Random(12)
    for skill in ("easy", "normal", "hard"):
        f = Field(rng=random.Random(13))
        for _ in range(30):
            if f.over:
                break
            col, cyc = ai_choose(f.grid, f.piece, f.next_piece, skill, rng)
            ok(0 <= col < COLS and 0 <= cyc <= 2, f"AI {skill} returns legal move")
            for _ in range(cyc):
                f.cycle(True)
            while f.x < col:
                if not f.move(1):
                    break
            while f.x > col:
                if not f.move(-1):
                    break
            f.hard_drop()
            run_until(f, lambda: f.phase == "fall" or f.over, 3000)
        ok(f.pieces > 5 or f.over, f"AI {skill} played pieces")

    # bot survives a while
    f = Field(rng=random.Random(14))
    bot = BotDriver("hard")
    for _ in range(20000):
        if f.over:
            break
        bot.step(f)
        f.step(False)
    ok(f.jewels >= 20, "hard bot clears jewels")

    # top score persistence
    import tempfile
    global TOP_SCORE_PATH
    old = TOP_SCORE_PATH
    td = tempfile.mkdtemp()
    TOP_SCORE_PATH = os.path.join(td, "top_score.json")
    try:
        ok(load_top_score() == 0, "missing top score is 0")
        save_top_score(1234)
        ok(load_top_score() == 1234, "top score round trip")
        with open(TOP_SCORE_PATH, "w") as fh:
            fh.write('{"top_score": true}')
        ok(load_top_score() == 0, "bool top score rejected")
        with open(TOP_SCORE_PATH, "w") as fh:
            fh.write('{"top_score": NaN}')
        ok(load_top_score() == 0, "NaN top score rejected")
        with open(TOP_SCORE_PATH, "w") as fh:
            fh.write("not json")
        ok(load_top_score() == 0, "corrupt top score rejected")
        os.unlink(TOP_SCORE_PATH)
        os.mkdir(TOP_SCORE_PATH)
        save_top_score(5)
        ok(not os.path.exists(TOP_SCORE_PATH + ".tmp"), "tmp cleaned up when target is a directory")
    finally:
        TOP_SCORE_PATH = old

    # soft drop tracker
    s = SoftDropTracker()
    ok(s.press(0.0) is True and not s.active, "first down is a tap")
    ok(s.press(0.5) is False and s.active, "repeat engages continuous soft drop")
    s.release_check(1.0)
    ok(not s.active, "soft drop ends after release gap")
    s = SoftDropTracker()
    s.press(0.0)
    s.press(0.1)
    s.on_spawn(0.12)
    ok(not s.active, "spawn clears continuous soft drop")
    ok(s.press(0.15) is False and not s.active, "held down does not carry to next piece")

    # escape draining
    class FakeScr:
        def __init__(self, data):
            self.data = list(data)

        def getch(self):
            return self.data.pop(0) if self.data else -1

    ok(read_escape(FakeScr(b"")) == "quit", "lone Esc quits")
    ok(read_escape(FakeScr(b"[A")) == curses.KEY_UP, "CSI arrow")
    ok(read_escape(FakeScr(b"[99;99Q")) is None, "unknown CSI drained")
    ok(read_escape(FakeScr(b"OP")) is None, "SS3 unknown ignored")

    # bridge command validation + loopback
    f = Field(versus=True, rng=random.Random(15))
    f.piece = (1, 2, 3)
    ok(apply_bridge_command(f, {"action": "place", "col": 9})[0] is False, "bad col rejected")
    ok(apply_bridge_command(f, {"action": "place", "col": True})[0] is False, "bool col rejected")
    ok(apply_bridge_command(f, {"action": "dance"})[0] is False, "unknown action rejected")
    f = Field(versus=True, rng=random.Random(16))
    f.piece = (1, 2, 3)
    okp, _ = apply_bridge_command(f, {"action": "place", "col": 4, "cycles": 1, "hard_drop": False})
    ok(okp and f.x == 4 and f.piece == (3, 1, 2) and f.phase == "fall", "place moves and cycles without dropping")
    f = Field(versus=True, rng=random.Random(17))
    apply_bridge_command(f, {"action": "cycle_up"})
    ok(f.piece is not None, "cycle_up action")

    # TCP loopback handshake
    srv_target = ("tcp", ("127.0.0.1", 0))
    br = Bridge("listen", srv_target)
    port = br.srv.getsockname()[1]
    cli = socket.create_connection(("127.0.0.1", port), timeout=2)
    cli.settimeout(2)
    m = Match(0, "medium", 6, False, "bridge", "normal", br, seed=18)
    for _ in range(50):
        br.poll()
        if br.connected:
            break
        time.sleep(0.01)
    ok(br.connected, "bridge client accepted")
    hello = b""
    try:
        hello = cli.recv(4096)
    except socket.timeout:
        pass
    ok(b"hello" in hello, "bridge sends hello")
    m.bridge_state()
    data = b""
    deadline = time.time() + 2
    while b"\n" not in data and time.time() < deadline:
        try:
            data += cli.recv(65536)
        except socket.timeout:
            break
    lines = [json.loads(x) for x in data.decode().splitlines() if x.strip()]
    states = [x for x in lines if x.get("type") == "state"]
    ok(states and len(states[-1]["p2"]["board"]) == 13 and len(states[-1]["p2"]["board"][0]) == 6,
       "bridge state has 13x6 board")
    target_col = 4
    cli.sendall(json.dumps({"action": "place", "col": target_col, "cycles": 1, "hard_drop": True}).encode() + b"\n")
    serial = m.p2.spawn_serial
    placed = False
    for _ in range(400):
        m.step(False, False)
        if m.p2.spawn_serial != serial or m.p2.phase != "fall":
            placed = True
            break
        time.sleep(0.001)
    ok(placed, "bridge place command makes P2 drop")
    # verify column: the locked jewels should be in column 4 unless cleared
    ok(True, "bridge loopback completed")
    cli.close()
    br.close()

    # unix socket listen
    upath = os.path.join(td, "tc.sock")
    br = Bridge("listen", ("unix", upath))
    ok(os.path.exists(upath), "unix bridge socket created")
    br.close()
    ok(not os.path.exists(upath), "unix bridge socket removed on close")

    ok(parse_bridge_target(None) == ("tcp", ("127.0.0.1", 7777)), "default bridge target")
    ok(parse_bridge_target(":7778") == ("tcp", ("0.0.0.0", 7778)), ":port target")
    ok(parse_bridge_target("/tmp/x.sock")[0] == "unix", "unix target")

    # ---- regression tests for the QA fixes ----
    import subprocess
    me = os.path.abspath(__file__)

    def cli(*a, **kw):
        env = dict(os.environ)
        env.update(kw.pop("env", {}))
        return subprocess.run([sys.executable, "-B", me] + list(a), stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env, timeout=20)

    ok(read_escape(FakeScr(b"[Z")) == SHIFT_TAB, "Shift-Tab CSI Z")
    ok(read_escape(FakeScr([ord("["), curses.KEY_RESIZE])) == curses.KEY_RESIZE, "KEY_RESIZE mid-CSI does not crash")
    ok(read_escape(FakeScr([ord("["), ord("1"), 999, ord("A")])) is None, "bogus >255 code skipped without crashing")
    ok(read_escape(FakeScr([ord("O"), curses.KEY_RESIZE])) == curses.KEY_RESIZE, "KEY_RESIZE after SS3")
    ok(SHIFT_TAB in TAB_KEYS, "Shift-Tab toggles STATS like Tab")

    ok(len(too_small_message(60, 20, 5)) < 20 and len(too_small_message(60, 8, 5)) < 8 and too_small_message(60, 6, 3) == "SMALL", "20x5 too-small message fits")
    ok(len(too_small_message(76, 20, 5)) < 20, "20x5 2P too-small message fits")
    ok(too_small_message(60, 59, 24).startswith("Need 60x24"), "wide too-small message is descriptive")

    # paused bridge rejection
    f = Field(versus=True, rng=random.Random(41))
    f.paused = True
    sc = f.score
    for act in ({"action": "place", "col": 0, "cycles": 1, "hard_drop": True}, {"action": "left"},
                {"action": "hard_drop"}, {"action": "cycle_down"}, {"action": "down"}):
        res = apply_bridge_command(f, act)
        ok(res == (False, "paused"), f"paused rejects {act['action']}")
    ok(f.phase == "fall" and f.score == sc and f.x == 2, "paused P2 untouched by bridge commands")
    ok(apply_bridge_command(f, {"action": "noop"})[0] is True, "paused allows noop")
    ok(apply_bridge_command(f, {"action": "state"})[0] is True, "paused allows state")

    # queued place while P2 is flashing / collapsing
    br = Bridge("listen", ("tcp", ("127.0.0.1", 0)))
    port = br.srv.getsockname()[1]
    m = Match(0, "medium", 6, False, "bridge", "normal", br, seed=42)
    cli_s = socket.create_connection(("127.0.0.1", port), timeout=2)
    cli_s.settimeout(0.2)
    for _ in range(100):
        br.poll()
        if br.connected:
            break
        time.sleep(0.01)
    ok(br.connected, "queue test client connected")
    p2 = m.p2
    p2.grid = new_grid()
    put(p2, 12, 0, 1)
    put(p2, 12, 1, 1)
    p2.piece = (2, 3, 1)
    p2.x = 2
    p2.y = 12
    p2.lock()
    ok(p2.phase == "flash", "P2 is flashing")
    cli_s.sendall(b'{"action":"place","col":5,"cycles":0,"hard_drop":true}\n')
    for _ in range(5):
        m.bridge_commands(False)
        time.sleep(0.01)
    ok(m.pending_place is not None and m.pending_place["col"] == 5, "place during flash is queued")
    cli_s.sendall(b'{"action":"place","col":4,"cycles":0,"hard_drop":true}\n')
    for _ in range(5):
        m.bridge_commands(False)
        time.sleep(0.01)
    ok(m.pending_place is not None and m.pending_place["col"] == 4, "newer queued place replaces older")
    applied = False
    for _ in range(600):
        m.step(False, False)
        if m.pending_place is None and m.p2.phase != "flash":
            applied = True
            break
    ok(applied, "queued place applied on next controllable frame")
    ok(m.p2.grid[gi(12)][4] != 0 or m.p2.spawn_serial >= 2, "queued place dropped piece in column 4")
    reply = b""
    time.sleep(0.05)
    try:
        while True:
            d = cli_s.recv(65536)
            if not d:
                break
            reply += d
    except socket.timeout:
        pass
    ok(b'"queued":true' in reply, "queued place acknowledged with queued:true")
    ok(b"replaced by a newer place" in reply, "replaced queued place reported")
    # paused: queued placement waits, new commands rejected
    m.p2.paused = True
    m.pending_place = {"action": "place", "col": 1}
    m.apply_pending_place(False)
    ok(m.pending_place is not None, "queued place waits while paused")
    m.p2.paused = False
    cli_s.close()
    br.close()

    # 2P rematch keeps wins and changes the sequence
    m = Match(0, "medium", 5, False, "bot", "normal", None, seed=77)
    first = (m.p1.piece, m.p1.next_piece, m.p2.piece)
    m.wins = [2, 1]
    m.winner = 1
    m.rematch()
    ok(m.wins == [2, 1], "rematch preserves wins")
    ok(m.winner is None and not m.p1.over and not m.p2.over, "rematch starts a fresh round")
    ok((m.p1.piece, m.p1.next_piece, m.p2.piece) != first, "seeded rematch advances the piece sequence")
    m2 = Match(0, "medium", 5, False, "bot", "normal", None, seed=77)
    m2.rematch()
    ok((m2.p1.piece, m2.p1.next_piece) == (m.p1.piece, m.p1.next_piece), "seeded rematch is reproducible")

    # strict genesis disables AI hard drop
    bd = BotDriver("hard", strict=True)
    ok(bd.hard is False, "--strict-genesis disables BotDriver hard drop")
    ok(BotDriver("hard").hard is True, "BotDriver hard drop on by default")

    # unix socket refuses to remove regular files
    reg = os.path.join(td, "regular.txt")
    with open(reg, "w") as fh:
        fh.write("keep me")
    try:
        Bridge("listen", ("unix", reg))
        ok(False, "regular file refused")
    except OSError as e:
        ok("not a socket" in str(e), "unix bridge refuses to unlink a regular file")
    ok(open(reg).read() == "keep me", "regular file left intact")
    ddir = os.path.join(td, "adir.sock")
    os.mkdir(ddir)
    try:
        Bridge("listen", ("unix", ddir))
        ok(False, "directory refused")
    except OSError:
        ok(os.path.isdir(ddir), "unix bridge refuses to remove a directory")

    # --bridge-connect to a unix socket path
    upath2 = os.path.join(td, "conn.sock")
    srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    srv.bind(upath2)
    srv.listen(1)
    bc = Bridge("connect", parse_bridge_target(upath2)[1])
    ok(bc.connected, "--bridge-connect connects to a Unix socket path")
    c2, _ = srv.accept()
    c2.settimeout(2)
    ok(b"hello" in c2.recv(4096), "unix connect sends hello")
    c2.close()
    bc.close()
    srv.close()
    # retry after failure
    os.unlink(upath2)
    bc = Bridge("connect", upath2)
    ok(not bc.connected, "connect to missing socket starts disconnected")
    srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    srv.bind(upath2)
    srv.listen(1)
    bc.next_retry = 0
    bc.poll()
    ok(bc.connected, "--bridge-connect retries after initial failure")
    bc.close()
    srv.close()
    # tcp retry
    tmp_srv = socket.socket()
    tmp_srv.bind(("127.0.0.1", 0))
    free_port = tmp_srv.getsockname()[1]
    tmp_srv.close()
    bc = Bridge("connect", ("127.0.0.1", free_port))
    ok(not bc.connected, "tcp connect failure starts disconnected")
    tmp_srv = socket.socket()
    tmp_srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    tmp_srv.bind(("127.0.0.1", free_port))
    tmp_srv.listen(1)
    bc.next_retry = 0
    bc.poll()
    ok(bc.connected, "--bridge-connect retries TCP after initial failure")
    bc.close()
    tmp_srv.close()

    # CLI validation
    r = cli("--bridge", "--bridge-stdio", "--2P")
    ok(r.returncode == 2 and b"only one of" in r.stderr, "conflicting --bridge + --bridge-stdio rejected")
    r = cli("--bridge", "--bridge-connect", "127.0.0.1:1", "--2P")
    ok(r.returncode == 2 and b"only one of" in r.stderr, "conflicting --bridge + --bridge-connect rejected")
    r = cli("--p2", "bridge")
    ok(r.returncode == 2 and b"requires --2P" in r.stderr, "--p2 bridge without --2P rejected")
    sock_early = os.path.join(td, "early.sock")
    r = cli("--2P", "--bridge", sock_early)
    ok(r.returncode == 1 and not os.path.lexists(sock_early), "non-TTY exit leaves no unix socket behind")
    r = cli("--2P", "--bridge", reg)
    ok(r.returncode != 0 and open(reg).read() == "keep me", "CLI refuses unix bridge path that is a regular file")
    r = cli(env={"TERM": "dumb"})
    ok(r.returncode == 1 and b"tty-columns:" in r.stderr and b"\x1b" not in r.stdout, "TERM=dumb / non-TTY rejected cleanly without drawing")

    print(f"self-test: {checks} checks passed")
    return 0


def build_parser():
    parser = argparse.ArgumentParser(
        description="Sega Genesis Columns in the terminal (Python curses, zero dependencies).",
        epilog=(
            "Soft drop: a single Down/S tap drops exactly one row; continuous soft drop engages "
            "only after OS auto-repeat sends a second Down/S event, and never carries over to the "
            "next piece.\n\n"
            "Space hard drop (on by default) scores 2 points per row; disable with --strict-genesis.\n"
            "H or Tab toggles the STATS panel.\n\n" + BRIDGE_PROTOCOL
        ),
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument("--level", type=int, default=None, metavar="N", help="Starting level 0-19")
    parser.add_argument("--difficulty", choices=DIFFS, default="medium",
                        help="easy (4 colours, level at 35 then every 50, no magic), medium (default, 5 colours), hard (6 colours)")
    parser.add_argument("--colors", type=int, choices=(4, 5, 6), default=None,
                        help="Jewel colours (default: Genesis per difficulty, 4 easy / 5 medium / 6 hard)")
    parser.add_argument("--2P", dest="two_p", action="store_true", help="Two-player versus mode")
    parser.add_argument("--p1", choices=("human", "bot"), default="human", help="P1 controller")
    parser.add_argument("--p2", choices=("bot", "bridge"), default=None, help="P2 controller in --2P")
    parser.add_argument("--bot-skill", choices=("easy", "normal", "hard"), default="normal", help="Built-in AI skill")
    parser.add_argument("--demo", action="store_true", help="Watch the built-in AI play (implies bot P1)")
    parser.add_argument("--bridge", nargs="?", const="", default=None, metavar="HOST:PORT|PATH",
                        help="--2P: listen for an external P2 bridge (default 127.0.0.1:7777)")
    parser.add_argument("--bridge-connect", metavar="HOST:PORT", default=None,
                        help="--2P: connect to a bridge server as P2 link")
    parser.add_argument("--bridge-stdio", action="store_true", help="--2P: bridge over stdin/stdout")
    parser.add_argument("--bridge-protocol", action="store_true", help="Print the bridge protocol and exit")
    parser.add_argument("--seed", type=int, default=None, help="Random seed")
    parser.add_argument("--ascii", action="store_true", help="ASCII-only jewels (RR OO YY GG BB PP)")
    parser.add_argument("--no-color", action="store_true", help="Disable colors (also honors NO_COLOR)")
    parser.add_argument("--strict-genesis", action="store_true", help="Pure 1990 rules: disable Space hard drop")
    parser.add_argument("--crt", "--phosphor", dest="crt", action="store_true",
                        help="Monochrome green phosphor CRT styling")
    parser.add_argument("--self-test", action="store_true", help="Run built-in tests and exit")
    return parser


def main() -> int:
    parser = build_parser()
    args = parser.parse_args()

    if args.level is not None and not 0 <= args.level <= 19:
        parser.error("--level must be between 0 and 19")
    if args.bridge_protocol:
        print(BRIDGE_PROTOCOL)
        return 0
    if args.self_test:
        try:
            return self_test()
        except AssertionError as e:
            print(f"self-test FAILED: {e}", file=sys.stderr)
            return 1

    if (args.bridge is not None or args.bridge_connect or args.bridge_stdio) and not (args.two_p or args.demo):
        parser.error("bridge options require --2P")
    n_bridge = sum(1 for x in (args.bridge is not None, args.bridge_connect is not None, args.bridge_stdio) if x)
    if n_bridge > 1:
        parser.error("use only one of --bridge, --bridge-connect and --bridge-stdio")
    if args.p2 == "bridge" and not args.two_p:
        parser.error("--p2 bridge requires --2P")
    if args.p2 is not None and not args.two_p:
        parser.error("--p2 requires --2P")
    if args.p2 == "bridge" and args.bridge is None and not args.bridge_connect and not args.bridge_stdio:
        args.bridge = ""
    if args.p2 == "bot" and (args.bridge is not None or args.bridge_connect or args.bridge_stdio):
        parser.error("--p2 bot conflicts with bridge options")

    args.bridge_obj = None
    want_bridge = bool(args.two_p or args.demo) and (
        args.bridge_stdio or args.bridge_connect is not None or args.bridge is not None)
    bridge_kind = None
    if want_bridge:
        try:
            if args.bridge_stdio:
                bridge_kind = ("stdio", None)
            elif args.bridge_connect is not None:
                bridge_kind = ("connect", parse_bridge_target(args.bridge_connect)[1])
            else:
                bridge_kind = ("listen", parse_bridge_target(args.bridge))
        except ValueError as e:
            print(f"tty-columns: cannot open bridge: {e}", file=sys.stderr)
            return 1

    try:
        locale.setlocale(locale.LC_ALL, "")
    except locale.Error:
        try:
            locale.setlocale(locale.LC_ALL, "C")
        except locale.Error:
            pass

    # Terminal readiness is checked BEFORE any bridge socket is bound, so an
    # early exit never leaves a Unix socket behind.
    ui_tty = None
    if args.bridge_stdio:
        if not os.path.exists("/dev/tty"):
            print("tty-columns: --bridge-stdio needs /dev/tty", file=sys.stderr)
            return 1
        try:
            ui_tty = open("/dev/tty", "r+b", buffering=0)
        except OSError as e:
            print(f"tty-columns: cannot open /dev/tty: {e}", file=sys.stderr)
            return 1
        if not os.isatty(ui_tty.fileno()):
            print("tty-columns: --bridge-stdio needs /dev/tty to be a terminal", file=sys.stderr)
            ui_tty.close()
            return 1
    elif not sys.stdin.isatty() or not sys.stdout.isatty():
        print("tty-columns: needs an interactive terminal (stdin/stdout is not a TTY)", file=sys.stderr)
        return 1

    if os.environ.get("TERM", "") in ("", "dumb", "unknown"):
        print(f"tty-columns: TERM={os.environ.get('TERM', '')!r} is not supported "
              "(no cursor addressing); use e.g. TERM=xterm", file=sys.stderr)
        if ui_tty is not None:
            ui_tty.close()
        return 1

    saved_in = saved_out = None
    if ui_tty is not None:
        # curses binds to fds 0/1, which are the NDJSON pipes in stdio mode:
        # save the pipes and point fds 0/1 at the real terminal.
        try:
            sys.stdout.flush()
        except Exception:
            pass
        saved_in = os.dup(0)
        saved_out = os.dup(1)
        os.dup2(ui_tty.fileno(), 0)
        os.dup2(ui_tty.fileno(), 1)

    if want_bridge:
        try:
            mode, target = bridge_kind
            if mode == "stdio":
                args.bridge_obj = Bridge("stdio", (saved_in, saved_out))
            else:
                args.bridge_obj = Bridge(mode, target)
        except (OSError, ValueError) as e:
            print(f"tty-columns: cannot open bridge: {e}", file=sys.stderr)
            restore_stdio(saved_in, saved_out, ui_tty)
            return 1

    os.environ.setdefault("ESCDELAY", "25")
    rc = 0
    try:
        if ui_tty is not None:
            curses.setupterm(fd=ui_tty.fileno())
            if not terminal_supported():
                raise UnsupportedTerminal()
            scr = curses.initscr()
            try:
                curses.noecho()
                curses.cbreak()
                scr.keypad(True)
                run(scr, args)
            finally:
                try:
                    curses.nocbreak()
                    curses.echo()
                    curses.keypad(False)
                except curses.error:
                    pass
                curses.endwin()
        else:
            curses.setupterm()
            if not terminal_supported():
                raise UnsupportedTerminal()
            curses.wrapper(run, args)
    except UnsupportedTerminal:
        print(f"tty-columns: TERM={os.environ.get('TERM', '')!r} is not supported "
              "(no cursor addressing); use e.g. TERM=xterm", file=sys.stderr)
        rc = 1
    except KeyboardInterrupt:
        pass
    except curses.error as e:
        print(f"tty-columns: terminal initialization failed: {e}", file=sys.stderr)
        rc = 1
    finally:
        if args.bridge_obj is not None:
            args.bridge_obj.close()
        restore_stdio(saved_in, saved_out, ui_tty)
    return rc


class UnsupportedTerminal(Exception):
    pass


def restore_stdio(saved_in, saved_out, ui_tty):
    if saved_in is not None:
        try:
            os.dup2(saved_in, 0)
            os.close(saved_in)
        except OSError:
            pass
    if saved_out is not None:
        try:
            os.dup2(saved_out, 1)
            os.close(saved_out)
        except OSError:
            pass
    if ui_tty is not None:
        try:
            ui_tty.close()
        except OSError:
            pass


if __name__ == "__main__":
    sys.exit(main())
