# From a keyboard to an optimal layout

[ManimCE](https://www.manim.community/) pilot for [Fern](../VIDEO_FACTORY.md). From the repository root, run
`lake build Fern.Solver.Data.Mr Fern.Solver.Spec`, then
`lake env lean --run anim/export/Export.lean export --group main --out anim/data/export.json`.
The pilot needs no full solve. The narrated preview uses local Kokoro speech, captions and original key sounds.

**Every number comes from Lean.** The exporter (`export/`) writes `data/export.json`, and Python
reads it only through `leanvid.facts`, which hands out opaque `Fact`s that scenes format with
`leanvid.fmt`. Each fact carries a tier: **K** (kernel-checked), **N** (rests on compiled code,
`native_decide`) or **unchecked** (dev only, watermarked). A release render refuses anything that
is not K or N.

| Path | Holds |
|---|---|
| `export/` | the Lean → JSON exporter and its manifest `Facts.lean` ([`export/README.md`](export/README.md)) |
| `data/export.json` | the committed export (generated; never edit it) |
| `episodes/eNN/script.toml` | an episode's beats: narration (`say`), `hold`, `facts`, `{f:REF\|STYLE}` placeholders |
| `scenes/eNN.py` | the episode's scene (`GREEDY`, …), a `BeatScene` with one `beat_<id>` method per beat |
| `registry/` | terms, gates, banned phrases and descriptions the lint enforces ([`registry/README.md`](registry/README.md)) |
| `leanvid/` | facts, formatting, theme, layout, components and the `leanvid` toolchain |
| `config.toml` | mode (`dev`/`release`), narration rate, render profiles, budget window, release floor |

## Commands (from `anim/`)

```sh
unset VIRTUAL_ENV; uv sync                  # first time: installs manim into .venv
uv run pytest -q                            # the Python tests (fixtures; no Lean needed)
mkdir -p media/kokoro
for file in kokoro-v1.0.onnx voices-v1.0.bin; do
  curl -fL "https://github.com/thewh1teagle/kokoro-onnx/releases/download/model-files-v1.1/$file" -o "media/kokoro/$file"
done
uv run --frozen --with kokoro-onnx==0.6.1 --with num2words==0.5.14 python narrate.py
export LEANVID_VOICE=tts
for scene in keyboard greedy optimum; do
  uv run leanvid lint "$scene" || exit 1
  uv run manim -qm --disable_caching "scenes/$scene.py" "$(echo "$scene" | tr '[:lower:]' '[:upper:]')" || exit 1
done
uv run python preview.py   # media/preview/keyboard-to-optimum-narrated.mp4 and matching SRT
```

Output lands in `media/videos/<ep>/<quality>/` with `<Scene>.cues.json` (per-beat timing) beside
the movie. No LaTeX is assumed: scenes use `Text`/`MarkupText` only, and the lint rejects
`MathTex`, `Tex`, `Integer`, `DecimalNumber`, `Table`, `Brace`, `Title` and friends.

## Numbers in narration

Every number is a placeholder, `{f:REF|STYLE}`: `REF` is a fact key, optionally `#role` and `[index]`;
`STYLE` is one of `digits rounded sci spoken spoken_sci factorial factorial_spoken` (`leanvid.fmt`).
A **share** of one fact in another (D(n) / n!) takes two refs and a slash:

```toml
say   = "Roughly {f:derangements#value/orderings#value|pct_spoken} of the orderings leave nobody home."
facts = ["derangements#value/orderings#value|pct"]      # lists both facts; drawn on screen as `36.8%`
```

| Ratio style | Gives (368 out of 1000) | 1 out of 2 |
|---|---|---|
| `pct` | `36.8%` | `50%` |
| `pct0` | `37%` | `50%` |
| `pct_spoken` | `about thirty-seven percent` | `fifty percent` |
| `pct_spoken1` | `thirty-six point eight percent` | `fifty percent` |

Both operands must be single integer facts (index a list: `values[3]`), the denominator positive, and
each must be listed in the beat's `facts` (a `NUM/DEN|STYLE` entry lists both). They count as
mentioned in that beat. The quotient is rounded half up in exact integer arithmetic (`fmt.share`);
trailing zeros are dropped, and `about` is said only when rounding lost something. In a scene,
`self.ratio("derangements#value", "orderings#value", "pct")` returns the string (draw it with
`theme.text`); from code, `fmt.share(num_fact, den_fact, places=1)` and
`fmt.share_spoken(num_fact, den_fact, places=0)`. Grammar: `leanvid/script.py`, "Ratios".

## A pilot

A pilot episode (`p1`) is an episode: `episodes/p1/script.toml`, `scenes/p1.py` and
**`registry/p1.toml`**. Until the registry exists `leanvid lint p1` fails with a single line naming
the file to create; the smallest valid one is

```toml
[episode]
id = "p1"
```

Add `[[term]]`, `[[gate]]` and `[description]` rows as the lint asks. Ids sort alphabetically and
terms are series-wide, so `p1` comes after every `eNN`; see `registry/README.md`, "Register a pilot".

## Tests and your config

`uv run pytest -q` runs on fixtures and passes for any valid `config.toml`: tests that need a
different config parse it and write their own temp file (`config_doc` / `write_config` in
`tests/conftest.py`), the budget tests pin their own window, and every test runs in dev mode.
