# The term registry

`leanvid lint <ep>` enforces the vocabulary and numbers rules. It reads the episode's script
(`episodes/eNN/script.toml`), its scene (`scenes/eNN.py`, parsed, never imported), and this
directory:

| File | Holds |
|---|---|
| `eNN.toml` | one per episode: terms shown then named, meaning gates, keyed phrases, the description |
| `lint.toml` | the series' own rules: meanings, banned phrases, pre-signed aliases, the native qualifier |
| `allowed_phrases.toml` | count-free idioms with number words that the number rule lets through |

Episodes are ordered by id (`e01`, `e02`, …). Terms and gates are **series-wide**: the lint reads
every `eNN.toml`, so a term named in `e03` is an error if `e02` says it. Keyed rows and the
description belong to their own episode only.

## Register a pilot (or any episode with no registry yet)

A pilot is an episode like any other: `leanvid lint <ep>` needs `registry/<ep>.toml`, and a script
with no registry file fails with one line saying so (nothing else is checked until it exists):

```
$ uv run leanvid lint p1
leanvid lint p1  (root: …/anim)
  ERROR   registry   registry/p1.toml: no registry for episode 'p1', so nothing else was checked: create it …
```

To lint a pilot, create the smallest registry, then add rows as the lint asks for them:

```sh
printf '[episode]\nid = "p1"\n' > registry/p1.toml      # `id` must equal the episode id (the folder name)
uv run leanvid lint p1
```

That file is valid and passes for a pilot whose narration says no registered term early and draws no
glyph. Each error after that is a real finding: a term the lint wants a `[[term]]` row for, a glyph
(`×`, `!`, …) a row must license, a number word to key. Do not copy another episode's rows to make
errors disappear; register what the pilot actually shows then names.

Episode ids are ordered **alphabetically**, and terms and gates are series-wide. `p1` therefore sorts
after every `eNN`: the series' terms are already named when the pilot runs, and the pilot's own
`[[term]]` rows count against `eNN` episodes that say them (they would be "used before named"). If
the pilot is meant to come *before* the series, give it an id that sorts first (`e00`), or keep its
terms out of the later episodes. The pilot's scene and script follow the usual layout
(`scenes/<ep>.py`, `episodes/<ep>/script.toml`); a missing scene file is only a warning.

## The two rules that always run

- **No number is typed by hand.** Every digit and number word (two…ninety, hundred, thousand,
  million, billion, dozen, twice, double, half, ordinals; "one" and "a" are exempt) in narration,
  the title, the description and scene display strings must be a `{f:REF|STYLE}` placeholder, a
  `fmt.*` call on a Fact, a `[[keyed]]` row, or an allowed idiom. Digits in `say` are refused when
  the script is parsed.
- **Show, then name.** A registered term may not be said or shown before its `named_at` beat, and
  that beat must say or show it. Glyphs (`!`, `×`, `÷`, superscripts, "n choose k", the open
  bracket) are terms too: a glyph no row licenses is an error.

## A worked example: `registry/e01.toml`

```toml
[episode]
id = "e01"
title_at = "party"           # the beat during which the title is on screen (default: the first)

[[term]]
term = "handshake"           # the name; "s"/"es" plurals are automatic, spaces and dashes interchangeable
forms = ["shake"]            # other spellings that count as the name
shown_at = "party"           # the beat where the object is first shown (must not follow named_at)
named_at = "party"           # the beat where the name is first said or shown; it must contain it
source = "handshakes_ten#value"   # what Lean says about it: a fact ref, or decl:Name

[[term]]                     # a glyph is a term too: "×" may not be drawn before this beat
term = "choices multiply"
named_at = "count"
source = "decl:MyProject.card_prod"
glyphs = ["×"]

[[gate]]                     # a meaning from lint.toml: its words are legal from here on, series-wide
meaning = "knowing"
opens_at = "party"           # this beat must list `source` in its facts
source = "handshakes_ten"

[[keyed]]                    # a number word (or gated word) that is a claim about something else
phrase = "twice"
source = "two_mul_handshakes"
where = ["description"]      # beat ids, "title", "description"; omit for the whole episode
reason = "the closed form's factor"

[description]                # `leanvid describe`; same placeholders as narration
one_idea = "Among {f:handshakes_ten#people|spoken} people there are {f:handshakes_ten#value|digits} handshakes."
body = """
Free text, linted like narration.
"""
```

## Fields

**`[[term]]`**: `term` and `source` required; `named_at` required unless `description_only`;
optional `shown_at`, `forms`, `shown_as` (viewer words used while showing it; errors after
`named_at` unless listed in `aliases`), `aliases` (need a `lint.toml` `[[alias]]` pair or a
`signed` reviewer), `glyphs`, `description_only` (a standard name the video never says), `note`.

**`[[gate]]`**: `meaning` (declared in `lint.toml`), `opens_at`, `source` (the meaning's `fact` if
it declares one). One gate per meaning in the whole series.

**`[[keyed]]`**: `phrase`, `source`, optional `where`, `reason`. A keyed phrase passes the number
rule, and passes a meaning gate when its source is not the gate's own fact.

Placeholders (`{f:REF|STYLE}`) in a description or in narration may also be ratios,
`{f:NUM/DEN|pct_spoken}` (see `leanvid/script.py`, "Ratios"). Both facts are checked like any fact
ref, including `[native]` and meaning gates. A ratio is not a valid `source`: a term or gate is
keyed to one fact (or `decl:`).

## `lint.toml`

```toml
[[meaning]]                  # words that make a claim only Lean can license
name = "least"
fact = "my_optimum"          # optional: gates must cite it; mentioning it before the gate is an error
words = ["least", "fewest", "minimum"]

[[banned]]                   # `words` (literal phrases) or `pattern` (a regex; `case = true` to match case)
label = "run times"
pattern = '\b(?:hours?|memory)\b'
description_ok = false       # true: allowed in the description only

[[alias]]                    # pre-signed (term word, alias) pairs
term = "partition"
alias = "bag"

[native]                     # a beat with a tier-N fact that says a knowing word must say a qualifier
knowing = ["proved", "checked"]
qualifier = ["compiled code"]
```

Without `lint.toml` only the generic rules run.

## Also checked

- **latex**: `MathTex`, `Tex`, `Integer`, `DecimalNumber`, `Table`, `Brace`, `Title`, … or `<sup>`
  in the scene. No LaTeX is assumed: use `Text` / `MarkupText` and `leanvid.notation`.
- **value** (warning): scene code reading `.value`.
- **registry**, **script**, **scene**: malformed files, unknown sources, missing beat methods.

Scene display strings are the arguments of `Text`, `MarkupText`, `Code`, `Paragraph`,
`theme.text`, `notation.*` and `caption.show`; `label`/`labels`/`total_label`/`title`/`caption`/
`text` keywords; and any other literal with a space in it. A string in a helper counts at the first
beat that reaches the helper. Docstrings and comments are not scanned.
