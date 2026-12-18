# Fern: what can a keyboard forget?

On September 17, 2026, Richard had a keyboard layout that scored 6,701 same-finger bigrams. He also had a reason to doubt it. In a conversation he shared just after the merge, he described crossing expensive letter pairs off a list, then wondered:

> i wonder if this removes too many layouts  
> maybe the prune is too greedy

He remembered a real proposal. The solver had taken a different route. The difference goes back to a definition Richard gave before he had asked for a solver at all. [Claude, u33 and reply, lines 37059–37136][C]

## Before the search: what counts as the same layout?

The March ancestor, `baelean`, could draw a physical keyboard and extract n-grams from text. Its keys had positions in millimetres. In September Richard copied it into `fern` and told Codex he wanted to formalize keyboard layout theory. Among his proposed rules for a three-row, ten-column keyboard were these two:

> a layout is a set of columns  
> all layouts with the same set of columns regardless of ordering are equivalent

A *column* meant all the keys one finger operates. An index finger spans two geometric columns. That gives eight finger groups: six triples and two groups of six. But Richard also wanted to talk about which index keys were closer to the centre. An unordered set of groups couldn't answer that question.

Codex proposed keeping the concrete grid and defining a second way to compare layouts. That preserved the geometry for questions that needed it. For others, the comparison could forget rows, hands and even which finger owned which group. [Opening exchange and first implementation][G] · `56500d6` → `b189b16`

The payoff was a converse. Suppose someone erases the grid and gives you only the possible same-finger bigrams (SFBs): ordered pairs of distinct keys on one finger. Pick a key, collect every key that can follow it on that finger, and put the original key back. You've recovered its whole group. Repeat for the other keys.

The SFBs tell you **exactly** which layout distinctions Richard's definition kept. [Recovering a column](Fern/Ortholinear.lean#L317) · [Equivalence in both directions](Fern/Ortholinear.lean#L356)

## September 16: the invariant that couldn't rank keyboards

The shared Codex conversation ends as work begins on lookup, classification, symmetry and swaps. Richard pasted that same plan into Claude after a rate limit. Claude reported a clean tree at the handoff. The first formalization was already there. The extension landed as `20e6f34`. [Codex extension plan][G] · [Claude, u2–u5, lines 3876–9292][C]

For a fixed alphabet of 30 keys, each equivalence class contains

$$
(3!)^6(6!)^2\,6!\,2! = 34{,}828{,}517{,}376{,}000
$$

concrete layouts. The first two factors rearrange keys inside groups. The last two exchange whole groups of equal size. Dividing $30!$ by that number still leaves **7,615,967,597,718,480,000** classes. Lean counted them by bijection. [Symmetries](Fern/Ortholinear/Symmetry.lean#L427) · [Classes](Fern/Ortholinear/Symmetry.lean#L566)

Every layout has exactly [96 possible SFBs](Fern/Ortholinear.lean#L406). So why is one layout any better than another? The identities of those pairs change. Some occur far more often in actual prose.

> wire the ngram functions into the layout model

That short request connected the two parts of `baelean`. The resulting theorem distinguished **the same score on one text** from **the same score on every text**. If two layouts disagree about even one pair, say `th`, the two-character corpus `th` scores one on one layout and zero on the other. That's enough to separate the classes. [Claude, u6 and report, lines 9336–12265][C] · `bb7b5a6` · [Pair test](Fern/Ortholinear/Corpus.lean#L50) · [All corpora](Fern/Ortholinear/Corpus.lean#L85)

## September 17, 00:55–01:14: could another symmetry help?

Richard asked how many layouts the symmetries eliminated, then whether any symmetries were missing. The pair test gave an unusually decisive answer. No further merger of whole classes could preserve this score **for every corpus**. A particular text might admit extra ties. A score that also cared about hands would distinguish layouts the current relation identified.

That enormous class count was a limit on universal interchangeability, not a minimum number of computations. In its answer at 01:14, Claude suggested treating the problem as a weighted partition and considering branch-and-bound. The key observation was already there: the total is a sum of costs inside groups. [Claude, u8–u9, lines 12519–12784][C]

## 01:26–01:49: the puzzle on the wrong board

Richard proposed placing bigrams such as `TH` first, removing their letters from the pool, then filling the holes with single keys. He asked about horizontal versus vertical placement, noticed an odd/even pattern and suggested filtering frequent pairs after choosing a text. [Claude, u10–u14, lines 12785–13250][C]

These ideas addressed different obstacles:

- **Can the shapes fit?** A domino crossing a vertical boundary accounts for one square on its left. Dominoes wholly on the left account for two. With three rows, the required crossing parity alternates. That insight constrains a tiling. It says nothing about the cost of a completed finger group. Two keys on the same finger count even when another key sits between them.
- **Can the letters fit?** Richard pointed out that the surviving pairs must still cover every letter. Claude sharpened that test: each key needs two mutually compatible partners for a triple, or five for an index group. Merely appearing in a surviving pair doesn't suffice.
- **Is a cutoff safe?** A pair that alone costs more than a known complete solution cannot belong to a better one. An arbitrary cutoff has no such guarantee. Minimizing the worst pair and minimizing the sum can give different answers.

The transcript explores these possibilities. Fern's final solver needs none of these filters. [Claude, replies at lines 12886, 13082 and 13353][C] · [Actual search](FernImpl/Solve.lean#L38)

## 01:49–01:56: the pieces lose their shapes

At 01:49 Claude proposed splitting the keys between the two index fingers and the six other fingers. Choosing **which twelve keys** go to the index fingers determines the other eighteen. Every way of dividing those twelve leaves exactly the same problem on the other side.

Two minutes later Richard wrote:

> Sorry for the diversion but I just want to say this feels kind of like a really unique game of Tetris

Then he asked to incorporate that thought into the plan. Claude pointed back to `Layout.columns`. The code already had pieces without shapes. The analogy gave the search its vocabulary and exposed a missing proof. **Can every legal collection of pieces actually go back onto a keyboard?** [Claude, u14–u17, lines 13353–13608][C]

The answer was yes. A [bijection](Fern/Ortholinear/Pieces.lean#L281) shows that searching piece-sets admits no impossible keyboard and misses no equivalence class. A [separate theorem](Fern/Ortholinear/Pieces.lean#L57) shows that adding the pieces' costs gives exactly the layout score. Both landed in `57b4a97`.

The chronology matters. The weighted partition idea preceded the domino discussion. The exact decomposition preceded the Tetris remark. Richard's analogy connected the search back to his original definition and shaped what Fern then formalized.

## What the solver remembers

For the simple fingers, take the highest-numbered remaining key. Every partition puts it in exactly one triple. Try **every** pair of companions and compare the cost of that triple plus the cheapest completion. The empty set costs zero.

Why can Fern reuse a completion? Suppose two different histories leave the same keys. The same triples are legal and have the same costs in both. If a supposedly optimal partition had a cheaper completion, replacing just that completion would lower its total. This is the intuition behind the recurrence. The Lean proof establishes attainability and a lower bound separately. [Minimum](Fern/Solver/Spec.lean#L247) · [Recurrence](Fern/Solver/Spec.lean#L257)

The executable uses a bit for each key. It fills a table for triple subproblems through fifteen keys. For eighteen keys it takes one more step against that table. It considers all 86,493,225 choices of twelve index keys and all 462 unordered splits of each choice into two sixes. Fixing the highest key on one side avoids counting both orders of the same split. [Table](FernImpl/Solve.lean#L51) · [Index split and scan](FernImpl/Solve.lean#L86) · [Search counts](README.md#the-exact-search)

The first reduction forgot the **positions** of keys because the score couldn't see them. The second forgot the **history** of a partial solution because the remaining problem couldn't see it. Neither required predicting which letters would be bad neighbours.

## 01:57–03:07: what would the number mean?

Richard chose a fully proved Lean solver, both text and table inputs, and a real run backed by native evaluation. He suggested the AKL community's `mr.txt`, or *monkeyracer*, a collection of TypeRacer and Monkeytype quotes. Then he asked: “Why not keep the space as a bigram?” [Claude, decisions at lines 13734–14082][C]

The earlier [keymap adapter](Fern/Ortholinear/Corpus.lean#L361) dropped unmapped characters. It could turn `a b` into `ab`. The new [text reader](Fern/Ortholinear/Text.lean#L31) keeps only adjacent mapped characters. A space breaks the bigram. The outer letters of `a b` still count as a *spacegram*, separately from a skipgram across a mapped key. The two APIs answer different questions. `d507083` · [Counting rules](data/README.md)

Hands now mattered again. Fix one index piece on one side. Choose three of the six simple pieces to join it. That leaves $\binom{6}{3}=20$ hand splits up to reflection. Richard asked where twenty came from before selecting a proved tie-break. Fern could minimize same-hand spacegrams **within the returned grouping** without changing the primary score. It didn't optimize both metrics jointly. [Claude, u19–u23 and decisions, lines 14083–14591][C] · [Twenty choices](Fern/Ortholinear/Hands.lean#L179) · [Exhaustiveness](Fern/Ortholinear/Hands.lean#L311)

## 06:31–08:46: a number, a witness and a doubt

The general correctness proof landed before the monkeyracer answer. `73ee8ed` established the [reference minimum over layouts](Fern/Solver/Spec.lean#L511). `7c2819d` connected the fast implementation to it. [The solver theorem](Fern/Solver/Theorem.lean#L34) keeps the condition `solve cnt = some k`. The implementation can decline weights that don't fit its table. [Claude, lines 29788–30103][C]

At 07:28 Claude reported the independent recount. At 07:35 Richard asked to see a keyboard with that score. The [stored pieces](data/mr.result) and the [displayed layout](README.md#result-the-fewest-same-finger-bigrams-on-monkeyracer) answer different parts of that request. You can change the rows without changing the answer. Choosing a convenient home row doesn't prove anything about comfort.

| Claim about the monkeyracer tables | Evidence |
|---|---|
| A layout achieves 6,701 SFBs out of 1,425,006 mapped bigrams. | [Kernel-checked witness](Fern/Solver/Data/Mr.lean#L69) and [table provenance](data/README.md). |
| No layout in this model scores lower. | [Native run plus the general theorem](FernResults.lean#L22). The run trusts the compiler and runtime. |
| For those pieces, the best hand split has 193,879 same-hand spacegrams. | [Kernel-checked tie-break](Fern/Solver/Data/MrHands.lean#L59). |

The proof concerns the supplied counts. The transcript reports an independent count from the text. Neither the proof nor the recount establishes a unique optimum. [Claude, lines 34934–34969 and 36157–36487][C] · `34f43fb` · merge `4f09c0d`

After the merge came the screenshot about greedy pruning. The reassuring answer was subtle. Keeping `t` and `h` apart happens to be safe here: [th](data/mr.tsv#L583) alone occurs 52,220 times, more than the whole winning score. But the solver never needed to make even that safe exclusion. It tried all companion pairs and reused the cheapest remainders. [Claude, u33 and reply][C]

The export ends with a new corpus, `shai`. Claude reported matching counts and a streaming reader, then asked whether to commit and solve. That's the end of the evidence in these conversations, not another certified optimum. [Claude, u34–u35, lines 37137–37772][C]

## After the transcripts: one winner or trillions?

A separate local branch, `claude/unique-layouts-global-minimums-696ee8`, later answered the question the first run left open. These results are outside the September 17 merge.

On September 19, `221322b` established `mr_layouts_equivalent`: any two layouts scoring 6,701 on the monkeyracer table have the same finger groups. The proof uses additional native evaluations. In `d7aa266`, `FernResults.lean` combines that result with the original symmetry count in `mr_optimal_card`.

The answer depends on what Richard meant by “a layout.” There is **one optimal set of finger groups** and **34,828,517,376,000 optimal arrangements**. The first definition of equivalence tells us why both answers are right.

## A test for Spore, found afterwards

This example comes from the committed data, not from the conversations. Take two triples from the winning set, `zxr` and `vsb`. Separate the six tiles. If you start with `z`, which two companions should you choose?

| Triple containing `z` | Its cost | Remaining triple | Its cost | Total |
|---|---:|---|---:|---:|
| `zxb` | 4 | `rvs` | 5,825 | 5,829 |
| `zxv` | 4 | `rsb` | 7,515 | 7,519 |
| `zxr` | 6 | `vsb` | 448 | 454 |

These are the three cheapest first triples among all ten choices. Each cost sums the six directed off-diagonal entries for that triple in [mr.tsv](data/mr.tsv). Comparing all ten totals gives 454 as the minimum. The two cheapest first moves both lose. This small calculation illustrates the recurrence. It isn't a separate Lean certificate.

For a screening, show only the first two columns. Let the viewer pick before revealing the cost of the keys left behind. Then ask the question Richard asked after the merge: **did the search throw away the winning layout?**

## Reading the sources

- **[G: Rebrand Fern for keyboard theory][G]** is the shared Codex conversation. It records the original definitions, the first implementation and the extension plan.
- **C: `new-session-transcript.html`** is Richard's private Claude export. Open it locally and append a prompt anchor such as `#u33` to the address. Line numbers refer to the HTML source. Times use the export's clock. Git author dates around midnight can differ because of the time zone.
- The main account follows commits through `4f09c0d`. For the later branch, see `git show 221322b` and `git show d7aa266:FernResults.lean`. The conversations record proposals and reported runs. The Lean statements and stored tables determine the scope of the results.

[G]: https://chatgpt.com/s/cx_6b24f405bf80819187971b8a79dd85d5
[C]: #reading-the-sources
