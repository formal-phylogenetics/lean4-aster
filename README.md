# ASTER (Zhang, Nielsen, Mirarab 2025), in Lean

[![Lean Action CI](https://github.com/formal-phylogenetics/lean4-aster/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-phylogenetics/lean4-aster/actions/workflows/lean_action_ci.yml)

This repository is a Lean 4 formalization of Chao Zhang, Rasmus Nielsen and Siavash Mirarab (2025), "ASTER: A Package for Large-Scale Phylogenomic Reconstructions", Molecular Biology
and Evolution 42(8), msaf172,
[doi:10.1093/molbev/msaf172](https://doi.org/10.1093/molbev/msaf172). ASTER gathers the tools of
the ASTRAL family (ASTRAL-IV, weighted ASTRAL, ASTRAL-Pro 3, CASTER, WASTER) around one idea and
one search: each tool weights the quartet trees by a score that is statistically consistent for
each quartet, and looks for the tree with the largest total weight of its quartet trees, by greedy
placement of the species, nearest-neighbor interchanges and a dynamic program over the
tripartitions of the trees found.

The paper states its mathematics without proofs. The formalization proves the framework that
connects the tools, the guarantees of the search, the places of ASTRAL's, wASTRAL's, ASTRAL-Pro's
and CASTER's scores in the framework, the four-taxon theorem of the multispecies coalescent and its
failure under gene flow, and CASTER's weights of pairs of sites on one gene tree. What the paper
restates from wASTRAL, ASTRAL-II, ASTRAL-III, ASTRAL-Pro, ASTRAL-multi and CASTER, CASTER's
consistency theorem, its step on one gene tree for single sites and the inclusions between its
models among them, is proved from the repositories of the collection that formalize those papers.
The paper belongs to the hub
[lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree), in
the collection rooted at
[lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).

## Status

| Part of the paper | Status |
| --- | --- |
| Introduction: a consistent score per quartet, summed over all `C(n, 4)` quartets | Proved (the framework, for any weights; ASTRAL's, wASTRAL's support and length, and CASTER's scores in it; ASTRAL-Pro's consistency as its sources state it). wASTRAL's default weighting is only conjectured consistent (E1) |
| Introduction: the sum optimized without listing quartets | Proved for the scores of ASTRAL, ASTRAL-Pro and CASTER (its counting formulas, lean4-caster) |
| Section ASTER: placement, NNI moves, dynamic program over tripartitions | Proved, as a specification over all the search's choices; under dominance every output is the dominant tree, so the search is consistent for every score consistent for each quartet; wASTRAL's placement is optimal, its rounds are greedy placement, and under dominance its search returns the species tree; the divide-and-conquer's speed and output (wASTRAL's Theorems 3 to 6) |
| ASTRAL-IV: consistency; multiple individuals; polytomies | Proved: ASTRAL's consistency (lean4-astral), ASTRAL-multi's (lean4-astral-multi), the weights of tripartitions with polytomies (lean4-astral-ii) |
| ASTRAL-IV: linear in `k`, ASTRAL-III `O(k^2.73)` | Proved as upper bounds (lean4-wastral, lean4-astral-iii); "super-quadratically" has no lower bound (E3) |
| Weighted ASTRAL | The weights and their special cases; the consistency of the support and length weightings (lean4-wastral) |
| ASTRAL-Pro 3 | ASTRAL-Pro's score is ASTER's objective for an explicit weight, so the search's guarantees hold for it; its score from the nodes; its agreement with ASTRAL on single-copy gene trees (lean4-astral-pro) |
| CASTER: score summed over quartets and sites; its models; its weights on one gene tree | Proved |
| CASTER: statistical consistency (its Theorem 1) | Proved for CASTER-site under F84 and JC69 and CASTER-pair under the LM models, with the multispecies coalescent and rates varying across genes and along the species tree's branches (lean4-caster) |
| Discussion: the central theorem and its failure under gene flow | Proved (Solís-Lemus, Yang, Ané 2016, at their parameters) |
| Timings, recommendations, software features, WASTER | Not mathematical claims |

## Main results

The theorems marked ✓ are compared with their statements in the Challenge
([`palomar/Aster/Challenge.lean`](palomar/Aster/Challenge.lean)).

| Paper | Lean | Statement |
| --- | --- | --- |
| Introduction ✓ | [`Aster.card_quartets`](Aster/Framework/Objective.lean#L47), [`Phylogenetics.IsBinaryTree.existsUnique_displays`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Splits.lean#L922) | There are `C(n, 4)` quartets, and a binary tree displays exactly one quartet tree on each. |
| Introduction ✓ | [`Aster.quartetSupport_lt_of_dominates`](Aster/Framework/Objective.lean#L77) | If every quartet tree of a binary tree outweighs its alternatives, the tree has a larger score than every other binary tree. |
| Introduction ✓ | [`Aster.IsQuartetConsistent.tendsto_optimal`](Aster/Framework/Consistency.lean#L124) | A score consistent for each quartet, summed over all quartets, gives a statistically consistent estimator. |
| Introduction ✓ | [`Aster.isQuartetConsistent_of_iid`](Aster/Framework/Consistency.lean#L140) | Weights summed over independent units with an expected gap for each quartet are consistent for each quartet. |
| Introduction | [`Aster.astral_isQuartetConsistent`](Aster/Tools/AstralIV.lean#L73), [`Aster.caster_tendsto_optimal`](Aster/Tools/Caster.lean#L141) | ASTRAL's gene-tree counts are consistent for each quartet; CASTER is consistent once each gene favours the species tree in expectation. |
| Introduction | [`Aster.astral_score_from_gene_tree_nodes`](Aster/Tools/AstralIV.lean#L148) | Twice ASTRAL's score is a sum over the nodes of the tree and of the gene trees, with no quartet listed. |
| ASTER ✓ | [`Aster.aster_search`](Aster/Search/Algorithm.lean#L88) | For initial trees built by placement and improved by moves, the dynamic program returns a binary tree drawing its tripartitions from them, optimal among such trees, and at least as good as each. |
| ASTER ✓ | [`Aster.exists_isInitialTree`](Aster/Search/Algorithm.lean#L69), [`Aster.exists_aster_run`](Aster/Search/Algorithm.lean#L113) | From any given order of the species, placement builds a tree and NNI moves from it stop at a tree that no move improves; the search runs for any number of initial trees. |
| ASTER | [`Aster.aster_dp`](Aster/Search/DP.lean#L599), [`Phylogenetics.IsBinaryClusterTree.place`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/Placement.lean#L155), [`Phylogenetics.IsBinaryTree.nni`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/NNI.lean#L291) | The dynamic program, placement and NNI moves, each on its own. |
| ASTRAL-IV | [`Aster.astraliv_consistency`](Aster/Tools/AstralIV.lean#L97) | ASTRAL (Mirarab et al. 2014, Theorem 2) is consistent, exact and in default mode. |
| ASTER ✓ | [`Aster.isAsterOutput_eq_of_dominates`](Aster/Search/Dominance.lean#L147), [`Aster.IsQuartetConsistent.tendsto_aster_output`](Aster/Search/Dominance.lean#L179), [`Aster.astral_tendsto_aster_output`](Aster/Search/Dominance.lean#L192) | If the quartet trees of a binary tree dominate, every output of the search, whatever its choices, is that tree; so the search is a consistent estimator for every score consistent for each quartet, ASTRAL's under the multispecies coalescent among them. |
| ASTER | [`Aster.aster_placement_optimal`](Aster/Tools/Wastral.lean#L314), [`Aster.aster_placement_round`](Aster/Tools/Wastral.lean#L404), [`Aster.aster_search_eq`](Aster/Tools/Wastral.lean#L444), [`Aster.aster_dac`](Aster/Tools/Wastral.lean#L513) | wASTRAL's placement puts each species where the score is largest, and its rounds are greedy placement in ASTER's sense; under dominance its search returns the species tree, and so does its divide-and-conquer, whose running time is at most `O(n^{1.5+ε} k H)` with high probability, below the `O(r k H n² log n)` bound of the search without it. |
| ASTRAL-IV | [`Aster.astraliv_multi`](Aster/Tools/AstralIVFamily.lean#L55), [`Aster.astraliv_polytomies`](Aster/Tools/AstralIVFamily.lean#L188) | ASTRAL-multi is consistent; ASTRAL's weights of tripartitions from the gene trees hold with polytomies. |
| ASTRAL-IV | [`Aster.astraliv_linear_in_genes`](Aster/Tools/Wastral.lean#L474), [`Aster.astral3_running_time_k`](Aster/Tools/AstralIVFamily.lean#L125) | wASTRAL's placement and dynamic program take at most a constant times `k` operations; ASTRAL-III at most `c k^2.73` for a fixed set of species. |
| Weighted ASTRAL | [`Aster.wastral_support_isQuartetConsistent`](Aster/Tools/Wastral.lean#L133), [`Aster.wastral_length_isQuartetConsistent`](Aster/Tools/Wastral.lean#L193), [`Aster.wastral_consistent_support`](Aster/Tools/Wastral.lean#L161), [`Aster.wastral_consistent_length`](Aster/Tools/Wastral.lean#L215) | wASTRAL's support and length weightings are consistent for each quartet, and its search returns the species tree with probability tending to one. |
| ASTRAL-Pro 3 | [`Aster.plScore_eq_quartetSupport`](Aster/Tools/AstralPro.lean#L233), [`Aster.astralpro_aster_search`](Aster/Tools/AstralPro.lean#L264), [`Aster.astralpro_score_from_nodes`](Aster/Tools/AstralPro.lean#L313), [`Aster.astralpro_single_copy`](Aster/Tools/AstralPro.lean#L346), [`Aster.astralpro_consistency_gdl`](Aster/Tools/AstralPro.lean#L378) | ASTRAL-Pro's per-locus score is ASTER's objective for an explicit weight, so the search's guarantees hold for it; it is a sum over the speciation nodes of the gene trees; on single-copy gene trees it is ASTRAL's; it is consistent under duplication and loss. |
| CASTER | [`Aster.caster_site_consistent`](Aster/Tools/Caster.lean#L190), [`Aster.caster_pair_consistent`](Aster/Tools/Caster.lean#L234), [`Aster.caster_score_from_counters`](Aster/Tools/Caster.lean#L290) | CASTER-site and CASTER-pair are consistent estimators of the species tree under the multispecies coalescent (CASTER's Theorem 1, from lean4-caster); CASTER's score is computed from counters at the nodes, without listing quartets. |
| CASTER | [`External.Zhang2025.f84_expected_gap`](Aster/External/Zhang2025/Prop2.lean#L63), `jc69_expected_gap`, `pair_expected_true` | On one gene tree, the topology of the gene tree has the largest expected weight under F84, JC69 and, for pairs of sites, the lumpable models. |
| CASTER | [`External.Zhang2025.isLM_RY_of_isTN93`](Aster/External/Zhang2025/Inclusions.lean#L44), `isLM_RY_of_isF84` | LM1 contains TN93, which contains F84. |
| Discussion | [`Aster.central_theorem`](Aster/Discussion.lean#L36), [`Aster.central_theorem_fails_under_gene_flow`](Aster/Discussion.lean#L48) | The species quartet is the most probable gene quartet under the coalescent, and not under some gene flow. |

The Challenge also compares [`AsterChallenge.score_self`](palomar/Aster/Challenge.lean#L403): on `k` copies of a binary gene tree, the
tree scores `k · C(n, 4)`.

## What the audit found

The full audit is [`docs/Aster/REPORT.md`](docs/Aster/REPORT.md).

| | Finding |
| --- | --- |
| E1 | The claim that every tool optimizes a score proved consistent under the coalescent is too broad: wASTRAL's default weighting is only conjectured consistent, and ASTRAL-Pro is proved consistent under duplication and loss without incomplete lineage sorting. |
| E2, E3 | The NNI step comes from ASTRAL-Pro 2, not wASTRAL; "super-quadratically" for ASTRAL-III is not established by a lower bound. |
| C1 | In CASTER, a cited work, Fig. 1D and the supplementary table print two F84 weights exchanged. With them the step of its Theorem 1 on one gene tree fails (a Lean counterexample), and so does the theorem for species trees with little incomplete lineage sorting. CASTER's proof and ASTER's implementation use the consistent weights, which the formalization uses. |

## Trust

- `lake build` succeeds with no `sorry` outside the Challenge's statements, no `admit` and no
  `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library, of the
  libraries it requires and of the Solution depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and
  [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound), and lists what each claim uses from prior work.
- The Solution proves each theorem of the Challenge, with the Challenge's definitions shown equal
  to the library's ([`Aster/Bridge.lean`](Aster/Bridge.lean)).
- The paper gives no proofs, so no proof departs from it; the arguments are listed in the report,
  Section 7.

## Dependencies

| Library | Provides |
| --- | --- |
| [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics) (`Phylogenetics`) | trees as split families, quartet trees and their scores, nearest-neighbor interchanges, ASTRAL's dynamic program, the multispecies coalescent on topologies and with coalescence times, and the network multispecies coalescent |
| [lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree) (`PhyloSpeciesTree`) | the hub of this paper |
| [lean4-phylo-network](https://github.com/formal-phylogenetics/lean4-phylo-network) (`PhyloNetwork`) | concordance factors of networks along chains, and the network of Solís-Lemus, Yang, Ané 2016 with its concordance factors |
| [lean4-phylo-astral](https://github.com/formal-phylogenetics/lean4-phylo-astral) (`PhyloAstral`) | the library of ASTRAL and the methods built on it: the placement of a species on a rooted binary tree, the weights restricted to the species placed so far, and the dominance of a tree's quartet trees, under which it is the only binary tree of largest score |
| [lean4-astral](https://github.com/formal-phylogenetics/lean4-astral) (`Astral`) | ASTRAL's theorems, its four-taxon theorem and its weights |
| [lean4-allman2011](https://github.com/formal-phylogenetics/lean4-allman2011) (`Allman2011`) | the four-taxon gene tree probabilities, through lean4-astral |
| [lean4-wastral](https://github.com/formal-phylogenetics/lean4-wastral) (`Wastral`) | wASTRAL's weights, the consistency of its weightings, its placement, its cost and its divide-and-conquer |
| [lean4-astral-ii](https://github.com/formal-phylogenetics/lean4-astral-ii) (`AstralII`) | the weights of tripartitions with polytomies in gene trees |
| [lean4-astral-iii](https://github.com/formal-phylogenetics/lean4-astral-iii) (`AstralIII`) | ASTRAL-III's running time |
| [lean4-astral-pro](https://github.com/formal-phylogenetics/lean4-astral-pro) (`AstralPro`) | ASTRAL-Pro's score and its consistency |
| [lean4-astral-multi](https://github.com/formal-phylogenetics/lean4-astral-multi) (`AstralMulti`) | ASTRAL-multi's consistency |
| [lean4-caster](https://github.com/formal-phylogenetics/lean4-caster) (`Caster`) | CASTER's Theorem 1 with its average over the multispecies coalescent, its step on one gene tree for single sites, the inclusions between its models, its counting formulas, the parameters of its models |

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)). The Palomar files are in
[`palomar/Aster/`](palomar/Aster).

## Building

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

## Related work and credits

- The paper's place in the literature: the report, Section 10.
- Authors and maintainer: The-Anh Vu-Le. How this formalization was made, with the AI systems that
  wrote it: [`docs/Aster/CREDITS.md`](docs/Aster/CREDITS.md).

## License

Apache-2.0: [LICENSE](LICENSE).
