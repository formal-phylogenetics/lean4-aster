# Zhang, Mirarab 2022b (wASTRAL)

C. Zhang, S. Mirarab, *Weighting by Gene Tree Uncertainty Improves Accuracy of Quartet-based
Species Trees*, Molecular Biology and Evolution 39(12) (2022) msac215,
[doi:10.1093/molbev/msac215](https://doi.org/10.1093/molbev/msac215), with its Supplementary
Material.

Formalized in [lean4-wastral](https://github.com/formal-phylogenetics/lean4-wastral), which this
repository requires. Each statement of [`Weights.lean`](Weights.lean), [`Search.lean`](Search.lean)
and [`Consistency.lean`](Consistency.lean) is stated with lean4-wastral's definitions and proved by
the theorem of lean4-wastral that its docstring names, but `score_unweighted`, proved by the argument
of [`Wastral.score_unweighted_eq_astral`](https://github.com/formal-phylogenetics/lean4-wastral/blob/f3f51d358c25d9c38dd13174068099213f166707/Wastral/Algorithm/Hardness.lean#L61), whose module is not imported (it also restates lean4-astral's
NP-hardness under a name that lean4-astral-iii declares); the labels are those of lean4-wastral's
routes, prefixed with `wastral:`. ASTER's claims are stated from them in
[`Aster/Tools/Wastral.lean`](../../Tools/Wastral.lean).

## The statements and how ASTER uses them

| Lean | wASTRAL | ASTER |
| --- | --- | --- |
| `hybrid_special` | `hybrid:special`: the hybrid weight (5) of a gene tree with all lengths `0` is its support weight (3), with all supports `1` its length weight (4), with both its unweighted weight (2) | "By default, wASTRAL utilizes both branch lengths and branch supports, though it can use each individually" (`sec-wastral:weights`, [`Aster.wastral_weights`](../../Tools/Wastral.lean#L89)) |
| `score_unweighted` | `disc:nphard`: with the weights (2), on gene trees with all the species, the score (1) is ASTRAL's | ASTRAL-IV "adopts the ASTER algorithm" (`aster:same-strategy`, [`Aster.astraliv_score_eq`](../../Tools/Wastral.lean#L110)) |
| `thm3` | Theorem 3: `Place` (Algorithm S1) returns a placement of the new species of largest score | "(i) the greedy inference of a set of initial trees using the sequential placement of species into a growing tree" (`aster:placement`, [`Aster.aster_placement_optimal`](../../Tools/Wastral.lean#L316), [`Aster.aster_placement_round`](../../Tools/Wastral.lean#L405)) |
| `thm4`, `thm4_weighting` | Theorem 4: under condition (6) for a tree `S*`, Algorithm S2 returns `S*`, for each weighting | the search "first introduced by Zhang and Mirarab (2022b) for weighted ASTRAL", which ASTER uses for all its tools (`aster:same-strategy`, [`Aster.aster_search_eq`](../../Tools/Wastral.lean#L445)) |
| `prop4` | Proposition 4: Algorithm S2 takes `O(r k H n² log n)` operations | "ASTRAL-IV scales linearly with the number of genes k" (`astraliv:linear`, [`Aster.astraliv_linear_in_genes`](../../Tools/Wastral.lean#L475)) |
| `thm5`, `thm6` | Theorems 5 and 6: under condition (6), Algorithm S3 takes `O(n^{1.5+ε} k H)` operations with probability at least `1 - δ`, and returns the tree `S*` that satisfies condition (6) when every subsample has at least four species | "a divide-and-conquer strategy is used to further improve the speed" (`aster:dac`, [`Aster.aster_dac`](../../Tools/Wastral.lean#L514)) |
| `thm1_consistency`, `consistent_DStrict` | Theorem 1 and its proof: under the MSC+Error+Support model, with parameters in the strict `D` (which contains the strict `D'`), the species tree is, with probability tending to `1`, the unique optimum of the score weighted by support | the score weighted by support is "proved to be statistically consistent under the multi-species coalescent (MSC) model ... for a quartet" (`intro:consistent-sum`, `sec-wastral:weights`; [`Aster.wastral_support_isQuartetConsistent`](../../Tools/Wastral.lean#L135), [`Aster.wastral_consistent_support`](../../Tools/Wastral.lean#L163)) |
| `rem1_support`, `rem2_support` | Remarks 1 and 2 for weighting by support: condition (6) holds, and Algorithms S2 and S3 return the species tree, with probability tending to `1` | the same claim, for the search ([`Aster.wastral_consistent_support`](../../Tools/Wastral.lean#L163)) |
| `rem1_mscNaive`, `rem2_mscNaive`, `rem1_mscVariable`, `rem2_mscVariable` | Remarks 1 and 2 for weighting by length, under the naive and the variable-rate models on any number of taxa | the score weighted by length is consistent (`intro:consistent-sum`, `sec-wastral:weights`; [`Aster.wastral_length_isQuartetConsistent`](../../Tools/Wastral.lean#L195), [`Aster.wastral_consistent_length`](../../Tools/Wastral.lean#L217), [`Aster.wastral_length_variable_isQuartetConsistent`](../../Tools/Wastral.lean#L250), [`Aster.wastral_consistent_length_variable`](../../Tools/Wastral.lean#L271)) |

## How the Lean forms relate to the source

* The algorithms compute the hybrid weights (5). The other weightings are computed on modified gene
  trees: lengths set to `0` for weighting by support, supports set to `1` for weighting by length,
  both for ASTRAL's count (`hybrid_special`).
* Running times are counts of operations, as wASTRAL counts them: the gene tree nodes visited when
  the counters are updated, and the table entries that a dynamic program can examine. The bound of
  Proposition 4 is `r |T|² (log |T| + 1) (11 Σ_G (H_G + 1) + 16)`, with `H_G` the height of the gene
  tree `G`; for gene trees of height at most `H` it is at most a constant times `k`.
* Theorem 3 and Proposition 4 assume that every species is a leaf of some gene tree (condition
  (6) implies it, on at least four species), and Theorem 6 that every subsample has at least four
  species (lean4-wastral's report, E11 and E15).
  Consistency is stated with the strict inequalities that it needs (lean4-wastral's report, E6).

## What is not stated

wASTRAL proves consistency for weighting by support (Theorem 1, Remarks 1 and 2) and for weighting
by length (Remarks 1 and 2), and only conjectures it for the hybrid weighting, its default (Remark
1: "We conjecture that wASTRAL-h can also be proved statistically consistent"). No statement here
concerns the consistency of the hybrid weighting. ASTER's claim that every tool optimizes a score
proved consistent is discussed in [the report](../../../docs/Aster/REPORT.md), E1.
