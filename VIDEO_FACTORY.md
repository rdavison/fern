# How low can a keyboard's same-finger count go?

The first screening started too late. Letters, costs and triples appeared before the viewer knew what a keyboard layout was. The new cut follows the same board from an ordinary word to an optimal layout. Keep the project codename and personal names out of the picture, captions, audio and file metadata.

Use [Fern's history](FERN_HISTORY.md) for the questions, and the Lean declarations for the claims. Put the name, source module and full type beside the object each statement describes. Read the inference in everyday language. Keep the hypotheses. Leave out tactics.

## Screening order

1. **Keyboard.** Type *art* on a rectangular QWERTY layout. R and T share a finger. Can we spare that reach? Fix the repertoire and fingering before comparing layouts. Count possible pairs, then occurrences in monkeyracer. Swap R and G inside one group. The unchanged pairs explain why we can lift the finger groups off the grid.
2. **Choice.** Each group contributes independently. Freeze the other groups and leave six keys for two fingers. Ask the viewer to choose a group for Z before revealing the other group's cost. The cheap starts leave R and S together. A different split costs 454 for this subproblem only. See the [ten-split calculation](FERN_HISTORY.md#a-test-for-spore-found-afterwards).
3. **Optimum.** With more keys, a cheaper completion would improve the whole partition. Try every pair for the highest remaining key, reuse identical remainders, then account for every index assignment. Show why the mathematical minimum covers every layout and why the fast solver returns it. Finish with an actual grid. Separate the kernel witness from the recorded native search.

See the [outcome contracts](anim/factory/spore/plan.toml) for the questions and [screening record](anim/factory/spore/goals.md) for the feedback. This is a local captioned preview. It grants no production or publication approval.

## Source trail for the cut

| Step | Statement | What it licenses |
|---|---|---|
| Fix the model | [Layout](Fern/Ortholinear.lean#L23), [columnAt](Fern/Ortholinear.lean#L60), [positions_card](Fern/Ortholinear.lean#L113) | Keys are distinct. The index finger covers two grid columns. |
| Define a bad pair | [isSFB_iff](Fern/Ortholinear.lean#L278), [sfbs_card](Fern/Ortholinear.lean#L406) | Different keys on the same finger count. The number of possible pairs is constant. |
| Score a text | [sfbCountIn_eq_sfbWeight](Fern/Ortholinear/Pieces.lean#L77), [corpus rules](data/README.md) | Add each pair's occurrences in the text. Spaces break pairs. |
| Remove redundant arrangements | [equivalent_iff_sfbs_eq](Fern/Ortholinear.lean#L356), [layoutClassEquiv](Fern/Ortholinear/Pieces.lean#L281), [sfbWeight_eq_pieceCost](Fern/Ortholinear/Pieces.lean#L57) | Every legal grouping fits. Only within-group pairs contribute. |
| Find the best completion | [bestTriplesRef_step](Fern/Solver/Spec.lean#L257), [bestTriplesRef_isLeast](Fern/Solver/Spec.lean#L247) | Minimize each triple plus its cheapest remainder. The replacement argument explains why. |
| Restore index groups | [indexCostTop_le](Fern/Solver/Spec.lean#L317), [optimumRef_isLeast_layouts](Fern/Solver/Spec.lean#L511) | Each choice of index keys leaves a complete triple problem. The minimum covers all layouts. |
| Connect code to proof | [solve_eq](Fern/Solver/Theorem.lean#L22), [solve_isLeast](Fern/Solver/Theorem.lean#L34) | When the weights fit, the solver agrees with the specification. Any returned score is attainable and unbeatable. |
| Read the result | [mr_upper](Fern/Solver/Data/Mr.lean#L73), [mr_solve and mr_optimal](FernResults.lean#L22), [winning grid](README.md#result-the-fewest-same-finger-bigrams-on-monkeyracer) | The witness attains 6,701. The lower bound also relies on native execution. No uniqueness or comfort claim. |

## Candidate chapters in discovery order

These are options for expanding the film. The six-letter example belongs inside the argument, never before the keyboard.

| Chapter | Question for the viewer | Visual argument and evidence |
|---|---|---|
| 1. The same keyboard | When do two layouts count as the same? | Erase the grid. Recover each finger group from a key and its [same-finger partners](Fern/Ortholinear.lean#L317). |
| 2. Thirty factorial | How many arrangements repeat the same information? | Shuffle rows and exchange whole groups. Count [one equivalence class](Fern/Ortholinear/Symmetry.lean#L427), then [all classes](Fern/Ortholinear/Symmetry.lean#L566). |
| 3. Ninety-six | If every layout has [96 possible same-finger bigrams](Fern/Ortholinear.lean#L406), why are some worse? | Type the same [two letters](Fern/Ortholinear/Corpus.lean#L50) on two layouts. Distinguish possible pairs from how often they occur. |
| 4. The jigsaw puzzle | Could we just cross off expensive pairs? | Try dominoes and a frequency cutoff. Separate a tiling constraint from a score constraint. An arbitrary cutoff can lose the winner. [The original proposals](FERN_HISTORY.md#01260149-the-puzzle-on-the-wrong-board) never became solver rules. |
| 5. Shapeless Tetris | Can we throw away the board? | Lift the finger groups off the grid. Show that [every legal partition fits](Fern/Ortholinear/Pieces.lean#L281) and [costs add](Fern/Ortholinear/Pieces.lean#L57). |
| 6. The cheapest mistake | Why can the cheapest first move lose? | Run the six-letter pilot. Then use the replacement argument to explain [optimal substructure](Fern/Solver/Spec.lean#L257). |
| 7. Remembering less | What can we forget about the choices we've made? | Bring two histories to the same remaining keys. Reuse [one table entry](FernImpl/Solve.lean#L41). Restore the [index groups](FernImpl/Solve.lean#L86) to account for the full search. |
| 8. Six thousand seven hundred and one | How do we know nothing better exists? | Pair the [attaining layout](Fern/Solver/Data/Mr.lean#L73) with the [lower bound](FernResults.lean#L27). Show the actual [solve_isLeast signature](Fern/Solver/Theorem.lean#L34), including `solve cnt = some k`. Explain the native run separately. |
| 9. One or thirty-four trillion? | Is the winner unique? | Return to the first shuffle. One optimal grouping yields 34,828,517,376,000 physical arrangements. This requires the [later branch results](FERN_HISTORY.md#after-the-transcripts-one-winner-or-trillions), not `solve_isLeast` alone. |

The ending needs a source decision. The September 17 merge `4f09c0d` establishes the minimum but leaves ties open. On the later branch, `221322b` proves uniqueness up to equivalence. `d7aa266` counts the optimal arrangements. If we stay on the original revision, end with the open question. Don't import later conclusions into the earlier story.

## Evidence for the pilot

Use the installed `youtube-of-lean` skill and `references/factory.md`. Follow the [factory protocol](video-factory/Factory.tla) for review and release. The private transcript and its screenshots are research material. Keep personal messages and deck links out of the video.

The [winning pieces](data/mr.result) supply `zxr` and `vsb`. The [count table](data/mr.tsv) supplies the directed weights, including [`rs`](data/mr.tsv#L534) and [`sr`](data/mr.tsv#L563). For each triple, sum all six ordered pairs of distinct keys. Choose each unordered pair from the five companions of `z` once. Its complement supplies the other triple.

The [manifest](anim/export/Facts.lean#L169) exports the theorem signatures, keyboard arrangements and table calculations. Compare the splits and both complete grid scores against the TSV. This calculation is not a new theorem. Keep the DEV mark until the release exporter rechecks it. Cite `FernResults.lean` as a recorded native run, not a fresh evaluation.

## Decisions after the screening

- Can the viewer explain what the model counts, what a change of rows preserves and why the solver covers every keyboard? Revise the first missing link.
- Keep captions or record narration? For speech, supply the WAV for each beat before animation. Never pad a cut to meet a duration target.
- Which revision and native evaluations may support the ending? Get permission before any expensive build or branch change.

Stay local by default. Code2Video may critique visuals only with explicit remote permission. It cannot certify comprehension. Don't change Fern sources or dependency pins, commit, push or upload during the pilot.
