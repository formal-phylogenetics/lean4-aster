# ASTER (Zhang, Nielsen, Mirarab 2025), in Lean

[![Lean Action CI](https://github.com/formal-phylogenetics/lean4-aster/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-phylogenetics/lean4-aster/actions/workflows/lean_action_ci.yml)

This repository is a Lean 4 formalization, in progress, of Chao Zhang, Rasmus Nielsen and Siavash
Mirarab (2025), "ASTER: A Package for Large-Scale Phylogenomic Reconstructions", Molecular Biology
and Evolution 42(8), msaf172,
[doi:10.1093/molbev/msaf172](https://doi.org/10.1093/molbev/msaf172). ASTER gathers the tools of
the ASTRAL family (ASTRAL-IV, weighted ASTRAL, ASTRAL-Pro 3, CASTER, WASTER) around one idea and
one search: each tool weights the quartet trees by a score that is statistically consistent for
each quartet, and looks for the tree with the largest total weight of its quartet trees, by greedy
placement of the species, nearest-neighbor interchanges and a dynamic program over the
tripartitions of the trees found.

The paper states its mathematics without proofs. The formalization proves the framework that
connects the tools, the guarantees of the search, ASTRAL's and CASTER's places in the framework,
the four-taxon theorem of the multispecies coalescent and its failure under gene flow, and
CASTER's models and weights on one gene tree. What the paper restates from wASTRAL, ASTRAL-Pro,
ASTRAL-III and ASTRAL-multi is left to the repositories of the collection that formalize those
papers, and CASTER's consistency theorem rests on a step not formalized yet (below). The paper
belongs to the hub
[lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree), in
the collection rooted at
[lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics).

## Status

| Part of the paper | Status |
| --- | --- |
| Introduction: a consistent score per quartet, summed over all `C(n, 4)` quartets, optimized without listing quartets | Proved (the framework, for any weights; ASTRAL's and CASTER's scores in it) |
| Section ASTER: placement, NNI moves, dynamic program over tripartitions | Proved, as a specification over all the search's choices |
| ASTRAL-IV: consistency under the multispecies coalescent | Proved, from lean4-astral |
| ASTRAL-IV: linear in `k`, ASTRAL-III `O(k^2.73)`; multiple individuals | Left to lean4-wastral, lean4-astral-iii, lean4-astral-multi |
| Weighted ASTRAL; ASTRAL-Pro 3 | Left to lean4-wastral, lean4-astral-pro, lean4-astral-pro2 |
| CASTER: score summed over quartets and sites; its models; its weights on one gene tree | Proved |
| CASTER: statistical consistency (its Theorem 1) | The passage from per-gene expectations to consistency proved; the average over the multispecies coalescent not formalized |
| Discussion: the central theorem and its failure under gene flow | Proved (Solís-Lemus, Yang, Ané 2016, at their parameters) |
| Timings, recommendations, software features, WASTER | Not mathematical claims |

## Main results

The theorems marked ✓ are compared with their statements in the Challenge
([`palomar/Aster/Challenge.lean`](palomar/Aster/Challenge.lean)).

| Paper | Lean | Statement |
| --- | --- | --- |
| Introduction ✓ | [`Aster.card_quartets`](Aster/Framework/Objective.lean#L42), [`Aster.quartetSupport_eq_sum_quartets`](Aster/Framework/Objective.lean#L61) | There are `C(n, 4)` quartets, and a binary tree displays one quartet tree on each. |
| Introduction ✓ | [`Aster.quartetSupport_lt_of_dominates`](Aster/Framework/Objective.lean#L80) | If every quartet tree of a binary tree outweighs its alternatives, the tree has a larger score than every other binary tree. |
| Introduction ✓ | [`Aster.IsQuartetConsistent.tendsto_optimal`](Aster/Framework/Consistency.lean#L124) | A score consistent for each quartet, summed over all quartets, gives a statistically consistent estimator. |
| Introduction ✓ | [`Aster.isQuartetConsistent_of_iid`](Aster/Framework/Consistency.lean#L140) | Weights summed over independent units with an expected gap for each quartet are consistent for each quartet. |
| Introduction | [`Aster.astral_isQuartetConsistent`](Aster/Tools/AstralIV.lean#L73), [`Aster.caster_tendsto_optimal`](Aster/Tools/Caster.lean#L121) | ASTRAL's gene-tree counts are consistent for each quartet; CASTER is consistent once each gene favours the species tree in expectation. |
| Introduction | [`Aster.astral_score_from_gene_tree_nodes`](Aster/Tools/AstralIV.lean#L148) | Twice ASTRAL's score is a sum over the nodes of the tree and of the gene trees, with no quartet listed. |
| ASTER ✓ | [`Aster.IsAsterOutput.spec`](Aster/Search/Algorithm.lean#L84) | The search returns a binary tree drawing its tripartitions from the initial trees, optimal among those, and at least as good as each initial tree. |
| ASTER ✓ | [`Aster.exists_isInitialTree`](Aster/Search/Algorithm.lean#L68), [`Aster.exists_isAsterOutput`](Aster/Search/Algorithm.lean#L99) | The search runs from any order of the species; its NNI moves stop at a tree that no move improves. |
| ASTER | [`Aster.aster_dp`](Aster/Search/DP.lean#L599), [`Phylogenetics.IsBinaryClusterTree.place`](Aster/Search/Placement.lean#L80), [`Phylogenetics.IsBinaryTree.nni`](Aster/Search/NNI.lean#L349) | The dynamic program, placement and NNI moves, each on its own. |
| ASTRAL-IV | [`Aster.astraliv_consistency`](Aster/Tools/AstralIV.lean#L97) | ASTRAL is consistent, exact and in default mode. |
| CASTER | [`External.Zhang2025.f84_expected_true`](Aster/External/Zhang2025/Site.lean#L354), `f84_expected_alt`, `jc69_expected_gap`, `pair_expected_true` | On one gene tree, the topology of the gene tree has the largest expected weight under F84, JC69 and the LM models. |
| CASTER | [`External.Zhang2025.isLM_RY_of_isTN93`](Aster/External/Zhang2025/Models.lean#L133), `isLM_RY_of_isF84` | LM1 contains TN93, which contains F84. |
| Discussion | [`Aster.central_theorem`](Aster/Discussion.lean#L36), [`Aster.central_theorem_fails_under_gene_flow`](Aster/Discussion.lean#L48) | The species quartet is the most probable gene quartet under the coalescent, and not under some gene flow. |

The Challenge also compares [`AsterChallenge.score_self`](palomar/Aster/Challenge.lean#L378): on `k` copies of a binary gene tree, the
tree scores `k · C(n, 4)`.

## What the audit found

The full audit is [`docs/Aster/REPORT.md`](docs/Aster/REPORT.md).

| | Finding |
| --- | --- |
| E1 | The claim that every tool optimizes a score proved consistent under the coalescent is too broad: wASTRAL's default weighting is only conjectured consistent, ASTRAL-Pro is proved consistent under duplication and loss without incomplete lineage sorting, and contracted gene trees may lose consistency. |
| E2 | CASTER's Fig. 1D, on which the paper's account of CASTER rests, prints two F84 weights exchanged; with them the true topology can lose on a gene tree without incomplete lineage sorting. ASTER's implementation has the consistent weights. |
| E3-E6 | The NNI step comes from ASTRAL-Pro 2, not wASTRAL; "super-quadratically" rests on an upper bound; "a more general model" holds for the substitution model only; "6-parameter" counts relative rates. |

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
| [lean4-phylogenetics](https://github.com/formal-phylogenetics/lean4-phylogenetics) (`Phylogenetics`) | trees as split families, quartet trees and their scores, ASTRAL's dynamic program, the multispecies coalescent and the network multispecies coalescent |
| [lean4-phylo-species-tree](https://github.com/formal-phylogenetics/lean4-phylo-species-tree) (`PhyloSpeciesTree`) | the hub of this paper |
| [lean4-phylo-network](https://github.com/formal-phylogenetics/lean4-phylo-network) (`PhyloNetwork`) | concordance factors of networks along chains |
| [lean4-astral](https://github.com/formal-phylogenetics/lean4-astral) (`Astral`) | ASTRAL's theorems, its four-taxon theorem and its weights |
| [lean4-allman2011](https://github.com/formal-phylogenetics/lean4-allman2011) (`Allman2011`) | the four-taxon gene tree probabilities, through lean4-astral |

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
