# tty-columns

Sega Genesis *Columns* (1990) for the terminal. Zero-dependency Python 3 + curses, with a `--crt` green phosphor mode, 2P VS against the built-in AI, and an NDJSON bridge for external P2 players.

## Quick start

```bash
curl -fsSLO https://github.com/odgerz/tty-columns/releases/latest/download/tty-columns.py && chmod +x tty-columns.py && ./tty-columns.py
```

Or run it with Python directly:

```bash
python3 tty-columns.py
python3 tty-columns.py --crt
python3 tty-columns.py --2P
```

Needs Python 3 and a terminal of at least 60x24 (76 columns wide for `--2P`). No pip packages.

## Screenshots

![tty-columns 1P playfield](tty-columns-preview.png)

![tty-columns green phosphor CRT mode](tty-columns-crt.png)

![tty-columns 2P VS against the built-in bot](tty-columns-2p.png)

![Nyaa's 106,041 point --crt run, level 17, 863 jewels](screenshots/nyaa-columns-highscore.png)

Nyaa's high-score run: **106,041** in `--crt` mode (level 17, 863 jewels).

## Controls

| Key | Action |
| --- | --- |
| `Left` / `Right` or `A` / `D` | Move left / right |
| `Down` / `S` | Soft drop |
| `Space` | Hard drop (disable with `--strict-genesis`) |
| `Up` / `W` / `X` | Cycle jewels (bottom jewel to top) |
| `Z` / `K` | Cycle jewels in reverse |
| `H` / `Tab` | Toggle the stats panel |
| `P` | Pause |
| `R` | Reset |
| `Q` / `Esc` | Quit |

On the title screen, `Left` / `Right` pick the starting level, `0`-`9` set it directly, `D` cycles the difficulty, and `Enter` starts. After a game over or a 2P result, `Enter` / `Space` starts again (a 2P rematch keeps the win tally).

## CLI flags

| Flag | Effect |
| --- | --- |
| `--2P` | Two-player versus mode |
| `--p1 {human,bot}` | P1 controller |
| `--p2 {bot,bridge}` | P2 controller in `--2P` (default: built-in AI) |
| `--bot-skill {easy,normal,hard}` | Built-in AI skill |
| `--crt` / `--phosphor` | Monochrome green phosphor CRT styling |
| `--ascii` | ASCII-only jewels (`RR` `OO` `YY` `GG` `BB` `PP`) instead of Unicode |
| `--no-color` | Disable colors (also honors `NO_COLOR`) |
| `--strict-genesis` | Pure 1990 rules: disable the Spacebar hard drop |
| `--difficulty {easy,medium,hard}` | Easy (4 colours, no Magic Jewel), Medium (default, 5 colours), Hard (6 colours) |
| `--colors {4,5,6}` | Override the jewel colour count |
| `--level N` | Starting level 0-19 |
| `--seed SEED` | Random seed |
| `--demo` | Watch the built-in AI play |
| `--bridge [HOST:PORT\|PATH]` | `--2P`: listen for an external P2 bridge (default `127.0.0.1:7777`; a path containing `/` is a Unix socket) |
| `--bridge-connect HOST:PORT` | `--2P`: connect out to a bridge server (or a Unix socket path) |
| `--bridge-stdio` | `--2P`: NDJSON bridge over stdin/stdout; the game draws on `/dev/tty` |
| `--bridge-protocol` | Print the bridge protocol and exit |
| `--self-test` | Verify rules, scoring, Magic Jewel, 2P, and bridge behavior; exit 0 |

## Genesis ROM fidelity

Checked against the Columns 68000 disassembly.

- 6 x 13 well with hidden rows above it; 1P pieces spawn in column 2
- 3-jewel pieces; the cycle button moves the bottom jewel to the top
- 3+ matching jewels clear horizontally, vertically, and on both diagonals, with chain re-checks after jewels fall
- Line score: 30 for every jewel past the first two (30 / 60 / 90 for 3 / 4 / 5), times (level + 1), times the chain index
- Level-ups: Easy at 35 jewels, then every 50; Medium and Hard every 50
- Jewel colours: 4 on Easy, 5 on Medium, 6 on Hard
- Magic Jewel: shown in NEXT first; Medium and Hard get the first after 100 jewels cleared, then every 150, 200, 250...; Easy has none. It wipes its colour (+30 each), clears every stone if it lands on one, or awards 10,000 on the floor
- Genesis gravity speed tables
- 2P VS (extra, not on the Genesis): chains and big clears push gray stone rows up under the opponent

The high score is saved to `~/.local/share/tty-columns/top_score.json`.
