# Audit of the paper and the formalization

Paper: Chao Zhang, Rasmus Nielsen, Siavash Mirarab, *ASTER: A Package for Large-Scale Phylogenomic
Reconstructions*, Molecular Biology and Evolution 42(8) (2025) msaf172,
[doi:10.1093/molbev/msaf172](https://doi.org/10.1093/molbev/msaf172). A Brief Communication, with
no preprint and no TeX source: the audit was made against the published version (its PDF and its
PubMed Central XML, PMC12343031). The paper has no numbered results; its claims carry the labels
of [`paper_routes.tsv`](paper_routes.tsv), named after their sections (`intro:`, `aster:`,
`astraliv:`, `caster:`, `disc:`, …).

Status of the formalization:

- The paper states its mathematics without proofs, as properties of the methods it gathers.
  Formalized and proved: the framework that connects the tools (a score consistent for each
  quartet, summed over all quartets, gives a consistent estimator), the ASTER search (greedy
  placement, NNI moves, the dynamic program over the tripartitions of the initial trees), ASTRAL's
  and CASTER's scores in the framework, ASTRAL's score computed without listing quartets, the
  four-taxon theorem of the multispecies coalescent and its failure under gene flow, CASTER's
  substitution models, and its site and pair weights on one gene tree. The claims not formalized
  are listed in Section 9.
- Cited results: ASTRAL's are proved from lean4-astral, which this repository requires; those of
  Solís-Lemus, Yang, Ané 2016 are proved in [`Aster/External/`](../../Aster/External). Of CASTER's,
  the models and the expected weights on one gene tree are proved there, and its Theorem 1, which
  averages over the multispecies coalescent with branch lengths, is not (Section 9). The results of
  wASTRAL, ASTRAL-Pro, ASTRAL-Pro 2, ASTRAL-III and ASTRAL-multi that the paper restates belong to
  the repositories of the collection that formalize those papers (Section 9).
- `lake build` succeeds with no `sorry` outside the Challenge's statements, no `admit` and no
  `axiom`; [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every declaration of the
  library, of the libraries it requires and of the Solution depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound). The Challenge,
  [`palomar/Aster/Challenge.lean`](../../palomar/Aster/Challenge.lean), states the framework and the
  search in Mathlib's vocabulary; the Solution proves it from the library.
- No statement of the paper had to change. Its informal claims are read as Section 6 says.
- The paper gives no proofs, so no proof departs from it (Section 7). The arguments are those of
  the sources where the paper cites one, and the formalization's own where it does not.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | E1: the claim that every tool optimizes a score proved consistent under the multispecies coalescent is too broad |
| Imprecisions | E2: the ASTER search is said to come from wASTRAL, whose search has no NNI step; E3: "super-quadratically" for ASTRAL-III is not established by a lower bound |
| Conventions | E4: "6-parameter" against CASTER's "seven-parameter" |
| Typos | E5 |
| Errors in the works the paper cites | C1: CASTER's Fig. 1D prints two of its F84 weights exchanged, and with them its Theorem 1 fails; C2: slips in the numbers of Solís-Lemus, Yang, Ané 2016 |
| Missing hypotheses | none in the paper's own claims; its consistency claims presuppose a binary species tree, as the cited theorems do (Section 4) |
| Use of cited results | Section 2: the claims on wASTRAL and ASTRAL-Pro go beyond what those papers prove (E1) |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| Under the multispecies coalescent each quartet tree of the species tree is strictly the most probable quartet gene tree | introduction ("theoretical advantages"), Discussion ("the central theorem") | Allman, Degnan, Rhodes 2011; Degnan 2013 | [`External.Mirarab2014.thm2_quartet`](../../Aster/External/Mirarab2014/Astral.lean#L39) | lean4-astral's [`Astral.quartet_prob_lt`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Coalescent.lean#L288), from the four-taxon probabilities of lean4-allman2011 |
| ASTRAL is statistically consistent, exact and in default mode | "ASTRAL was designed for statistical consistency under the MSC model" | Mirarab et al. 2014, Theorem 2 | [`External.Mirarab2014.thm2_exact`](../../Aster/External/Mirarab2014/Astral.lean#L60), `thm2_default`, `thm2_margin` | lean4-astral's Theorem 2 |
| The weight of a tripartition from the nodes of the gene trees | the sum is optimized "without ever listing or enumerating all quartets" | Mirarab et al. 2014, Supplement, Section 1 | [`External.Mirarab2014.supp_W`](../../Aster/External/Mirarab2014/Astral.lean#L82) | lean4-astral's `supp_W` |
| The concordance factors of the network of Fig. 1, and the anomaly at Table 1, set 1, `γ = 0.3` | "does not hold true for some gene flow scenarios" | Solís-Lemus, Yang, Ané 2016, pp. 4-5 | [`External.SolisLemus2016.cf_abcd`](../../Aster/External/SolisLemus2016/FourTaxa.lean#L56), `anomaly`, `anomaly_displayCF` | the network multispecies coalescent of lean4-phylogenetics, computed along chains (lean4-phylo-network), then the source's numbers |
| The expected site weights on one gene tree, F84 and JC69 | "defining a way to weight site patterns for each quartet to enable a statistically consistent estimator" | Zhang, Nielsen, Mirarab 2025 (CASTER), Theorem 1, Fig. 1C, 1D | [`External.Zhang2025.f84_expected_true`](../../Aster/External/Zhang2025/Site.lean#L354), `f84_expected_alt`, `f84_expected_lt`, `jc69_expected_gap` | the formalization's own computation (the source's proof is in a supplement that could not be obtained) |
| The expected pair weights on one gene tree under the LM models | CASTER-pair "assumes one of three ... 'lumpable' sub-models of GTR" | CASTER, Theorem 1 | [`External.Zhang2025.pair_expected_LM`](../../Aster/External/Zhang2025/Pair.lean#L570), from `IsLM.lumpedRates`, `lumpPattern_eq`, `isLumpedChain`, `pair_expected_true`, `pair_expected_alt` | the formalization's own: the lumped letters of an LM model follow a two-letter chain, by reversibility and uniqueness for a linear differential equation |
| TN93 inside LM1, F84 inside TN93, F81 and K81 inside every LM model | "one is a generalization of TN93", "CASTER-pair allows a more general model" | CASTER, Materials and methods | [`External.Zhang2025.isLM_RY_of_isTN93`](../../Aster/External/Zhang2025/Models.lean#L133), `isTN93_of_isF84`, `isLM_of_isF81`, `isLM_of_isK81` | from the rate matrices |

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| There are `C(n, 4)` sets of four species | introduction | `Finset.card_powersetCard`, in [`Aster.card_quartets`](../../Aster/Framework/Objective.lean#L42) |
| The strong law of large numbers | consistency of every summed score | `ProbabilityTheory.strong_law_ae`, in [`Aster.isQuartetConsistent_of_iid`](../../Aster/Framework/Consistency.lean#L140) |
| A finite intersection of events of probability tending to one has probability tending to one | from each quartet to all quartets | [`Aster.tendsto_measure_biInter_finset`](../../Aster/Framework/Consistency.lean#L52) |
| A binary tree is determined by its quartet trees | the unique optimum | lean4-astral's [`Astral.eq_of_forall_displays`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Theorem1.lean#L153) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Allman, Degnan, Rhodes 2011 | introduction, Discussion | Correct: the four-taxon theorem is what makes a quartet score consistent under the multispecies coalescent. |
| Mirarab et al. 2014; Mirarab, Warnow 2015; Zhang et al. 2018 | ASTRAL-IV | Correct for ASTRAL's consistency with binary gene trees. ASTRAL-III warns that contracting low-support branches, which the paper recommends, "may lose statistical guarantees of consistency" (E1). |
| Zhang, Mirarab 2022b (wASTRAL) | introduction, ASTER, wASTRAL | The weighted score that wASTRAL uses by default, with both supports and lengths, is only conjectured consistent there (E1). The ASTER search is introduced there without the NNI step (E2). |
| Zhang et al. 2020; Zhang, Mirarab 2022a (ASTRAL-Pro, ASTRAL-Pro 2) | introduction, ASTRAL-Pro-3 | ASTRAL-Pro is proved consistent under a model of gene duplication and loss without incomplete lineage sorting, and under the multispecies coalescent only for single-copy input (E1). |
| Rabiee, Sayyari, Mirarab 2019 | ASTRAL-IV | Correct. |
| Zhang, Nielsen, Mirarab 2025 (CASTER) | CASTER | Theorem 1 as stated names the F84 weights of its Fig. 1D, and with those it fails (C1). The paper's claim, "defining a way to weight site patterns ... to enable a statistically consistent estimator", holds for the weights of ASTER's implementation; of its proof, the step on one gene tree is proved here and the average over the coalescent is not (Section 9). |
| Zhang, Mirarab 2022b; Zhang et al. 2018 | "linearly ... compared to super-quadratically" | The bounds are those of the sources (wASTRAL, Proposition 4; ASTRAL-III, Theorem 1); "super-quadratically" is not shown by an upper bound (E3). |
| Solís-Lemus, Yang, Ané 2016 | Discussion | Correct: their Table 1 has parameters, with less than half of the genes through gene flow, under which both minor quartets are more frequent than the major one. |

The citations of Maddison 1997, Degnan and Rosenberg 2009, Blischak et al. 2023, Stiller et al.
2024, Yin et al. 2019, Mirarab 2023, Minh et al. 2020, Tabatabaee et al. 2025 and Zhang, Nielsen
2025 (WASTER) give context or describe software and are not used for a mathematical claim.

## 3. Errors and gaps in the paper

### E1. Introduction: "they all optimize a score that is proved to be statistically consistent"

The paper: "What connects these methods is that they all optimize a score that is proved to be
statistically consistent under the multi-species coalescent (MSC) model of incomplete lineage
sorting (ILS) for a quartet and is then summed over all quartets". Of the methods it lists:

- weighted ASTRAL with both supports and branch lengths, which the paper calls wASTRAL's default
  ("By default, wASTRAL utilizes both branch lengths and branch supports"), is conjectured, not
  proved, consistent: "We conjecture that wASTRAL-h can also be proved statistically consistent"
  (Zhang, Mirarab 2022b, Remark 1); its support-only and length-only scores are proved consistent
  under their models (Theorems 1 and 2 with Remark 1);
- ASTRAL-Pro's score is proved consistent under a model of gene duplication and loss without
  incomplete lineage sorting, for correctly rooted and tagged gene trees (Zhang et al. 2020,
  Theorem 2), and under the multispecies coalescent only for single-copy gene trees, where it is
  ASTRAL's score; consistency under the model with both (DLCoal) is left open there;
- ASTRAL with gene trees whose low-support branches are contracted, which the paper recommends,
  "may lose statistical guarantees of consistency" (Zhang et al. 2018, Discussion). Contraction is a
  preprocessing of the input rather than a change of the score, so this bears on the recommended
  use of ASTRAL-IV, not on its score.

The Discussion's "the central theorem underpinning all of them" overreaches in the same way:
ASTRAL-Pro's consistency for multi-copy gene trees rests on its Proposition 3 (every
speciation-driven quartet of a correctly tagged gene tree matches the species tree under duplication
and loss), not on the four-taxon theorem of the multispecies coalescent.

The framework that the claim describes is proved here ([`Aster.IsQuartetConsistent.tendsto_optimal`](../../Aster/Framework/Consistency.lean#L124)):
a score consistent for each quartet, summed over all quartets, gives a consistent estimator. The
claim holds for the scores whose per-quartet consistency is proved: ASTRAL's
([`Aster.astral_isQuartetConsistent`](../../Aster/Tools/AstralIV.lean#L73)), wASTRAL's support-only and length-only scores under their
models, and CASTER's with the weights of ASTER's implementation (C1; the average over the
coalescent in its proof is not formalized, Section 9).

### E2. Section ASTER: the origin of the NNI step

"The underlying search algorithm, called ASTER hereafter and first introduced by Zhang and Mirarab
(2022b) for weighted ASTRAL, ... is comprised of (i) ..., (ii) nearest-neighbor interchange (NNI)
moves to improve each initial tree, and (iii) ...". The search of Zhang and Mirarab 2022b is
placement and dynamic programming (their Algorithms S1-S3); the NNI step appears in ASTRAL-Pro 2
(Zhang, Mirarab 2022a: "perform up to `O(√n)` NNI moves to improve its score"). The
formalization's search includes the NNI step, as the paper describes it.

### E3. Section ASTRAL-IV: "super-quadratically"

"ASTRAL-IV scales linearly with the number of genes k compared to super-quadratically for
ASTRAL-III (`O(k^2.73)` in the worst case and around quadratically in practice)". ASTRAL-III proves
the upper bound `O(D(nk)^{1.726})` with `D = O(nk)` (Zhang et al. 2018, Theorem 1), and measures an
average growth of `O(k^{2.08})` on its data (ASTRAL-II: `O(k^{2.28})`); wASTRAL describes it as
"roughly `O(k²n²)` in practice". No lower bound shows that its running time grows faster than `k²`
in the worst case.

### E4. Section CASTER: "6-parameter"

CASTER calls the LM models "seven-parameter" special cases of the "nine-parameter" GTR model,
counting the overall rate; the paper's "6-parameter" counts relative rates only. Both describe the
same models.

### E5. Typos

- Abstract: "single-copy gene tees" for "gene trees".
- Section ASTRAL-IV: "leading to following four advantages" for "leading to the following four
  advantages".
- References: "Mol Biol Evo" for "Mol Biol Evol" (Zhang and Mirarab 2022b); "ASTRAL-pro" for
  "ASTRAL-Pro" in the title of Zhang et al. 2020; a stray "page 2025.01.20.633983" in the reference
  to WASTER.
- The tool is written "ASTRAL-Pro-3" (section title), "ASTRAL-Pro3" and "ASTRAL-Pro 3".

### Errors in the works the paper cites

#### C1. CASTER, Fig. 1D: two F84 weights exchanged

The paper's account of CASTER-site rests on CASTER's site-pattern weights (Zhang, Nielsen, Mirarab
2025, Fig. 1D, and Theorem 1, which names "the associated site pattern weights defined in Fig. 1, C
and D"). As printed there (First Release; also the authors' accepted manuscript and their 2024
slides, as reported by the agent that read them), the weight of the columns `R₁R₂Y₁Y₁` and
`Y₁Y₁R₁R₂` is `-2 π_A π_G (π_C² + π_T²)` and that of `R₁R₁Y₁Y₂` and `Y₁Y₂R₁R₁` is
`-2 π_C π_T (π_A² + π_G²)`. ASTER's implementation (`src/sequence.hpp`, `quadPos` and `scorePos`)
has them exchanged, which makes the weight the product form
`φ_R(x_a, x_b) φ_Y(x_c, x_d) + φ_Y(x_a, x_b) φ_R(x_c, x_d)`. With the printed weights the gene
tree's topology does not always have the largest expected weight: with base frequencies `(π_A, π_C,
π_G, π_T) = (2/5, 1/5, 1/10, 3/10)` under F81, on one gene tree without incomplete lineage sorting,
an alternative scores more ([`External.Zhang2025.printed_not_consistent`](../../Aster/External/Zhang2025/Site.lean#L444)), so Theorem 1 as stated
fails for F84. With the implemented weights the alternatives have expected weight `0` and the gene
tree's topology a positive one ([`External.Zhang2025.f84_expected_true`](../../Aster/External/Zhang2025/Site.lean#L354), `f84_expected_alt`). The two
tables agree for equal base frequencies. The paper itself prints no weights; its claim holds for
the implemented weights, which the formalization uses. No correction was found (Section 10).

#### C2. Solís-Lemus, Yang, Ané 2016: numbers

The caption of their Fig. 2 gives the anomaly zone as `(0.212, 0.867)` where the text has the
correct `0.876`; three entries of their Tables 1 and 2 are truncated or rounded from a rounded value
(`0.260` for `0.2609`, `0.401` for `0.4016`, `0.319` for `0.3185`); and p. 5 writes "AB|A" for
"CB|A". The numbers that the anomaly rests on (Table 1, set 1, `γ = 0.3`) are correct
([`Aster/External/SolisLemus2016/README.md`](../../Aster/External/SolisLemus2016/README.md)).

## 4. Missing hypotheses

The paper's own claims have none. Its consistency claims, like the theorems they cite, are about a
binary species tree; the formal statements say so (`IsBinaryTree S`).

## 5. Redundant hypotheses

None: the paper states no hypotheses beyond the models of the methods it describes.

## 6. How the formalization reads the paper

- **Trees and scores.** An unrooted tree is the set of the sides of its splits; a quartet tree
  `ab|cd` the pair of its cherries; the score of a tree for weights `w` is the total weight of the
  quartet trees it displays ([`Phylogenetics.quartetSupport`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/Defs.lean#L88)). "The unrooted cladogram maximizing a
  score summed over all induced quartet trees" is a binary tree of largest score
  ([`Phylogenetics.IsWQCOptimal`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/Defs.lean#L113)).
- **"A statistically consistent score per four species".** Random weights after `k` units of data
  under which, for every quartet tree of the species tree and each alternative, the probability
  that the quartet tree outweighs the alternative tends to one ([`Aster.IsQuartetConsistent`](../../Aster/Framework/Consistency.lean#L87)). The
  units are gene trees for the ASTRAL tools and, for CASTER, genes, each contributing a site or a
  pair of sites (in CASTER's model the sites of one gene share its gene tree, so they are not
  independent units).
  [`Aster.isQuartetConsistent_of_iid`](../../Aster/Framework/Consistency.lean#L140) gives the form in which the sources prove it: independent,
  identically distributed units under which each quartet tree of the species tree has a larger
  expected weight.
- **The ASTER search.** A specification over all its choices: the order of placement, the number
  of initial trees, which improving NNI moves are made and when they stop, and how the dynamic
  program breaks ties ([`Aster.IsAsterOutput`](../../Aster/Search/Algorithm.lean#L55)). Greedy placement puts each species where the score
  of the new tree, on the species placed so far, is largest; the counters with which wASTRAL
  computes that place (its Theorem 3) are not part of it.
- **"Initial trees".** The paper's steps (i) and (ii) build trees by placement and then improve them
  by NNI moves; the initial trees whose tripartitions the dynamic program uses are taken after the
  moves ([`Aster.IsInitialTree`](../../Aster/Search/Algorithm.lean#L50)). wASTRAL's Algorithm S2 also stores the tripartitions of every tree
  obtained by placing the last species on any branch, a larger table than its main text describes;
  the formalization follows the paper's description.
- **"Drawing its tripartitions from initial trees".** The tripartitions of a binary tree are its
  vertex partitions ([`Astral.vertices`](https://github.com/formal-phylogenetics/lean4-astral/blob/c11115348625d6d5ef6ddac4ccaf24526cc93424/Astral/Approach/Tripartitions.lean#L41)); the dynamic program runs over rooted binary trees whose
  nodes other than the root have their tripartition in the table, and the root is free, since it
  is not a node of the unrooted tree.
- **"Without ever listing or enumerating all quartets".** Twice the score of a binary tree is the
  sum of the weights of its tripartitions ([`Aster.two_mul_quartetSupport_eq_sum_nodes`](../../Aster/Tools/AstralIV.lean#L136)), and, for
  ASTRAL's weights, each is a sum over the nodes of the gene trees of a polynomial in the sizes of
  intersections ([`Aster.astral_score_from_gene_tree_nodes`](../../Aster/Tools/AstralIV.lean#L148)).
- **"The central theorem" and gene flow.** Both compare the probabilities `displayCF` that a gene
  tree displays each quartet tree: under the multispecies coalescent on a binary species tree, and
  under the network multispecies coalescent with independent inheritance on the network of
  Solís-Lemus, Yang, Ané 2016, Fig. 1, whose major tree keeps, at the reticulation, the parent of
  larger inheritance.
- **CASTER.** An alignment column is a base for each species; CASTER's score is [`quartetSupport`](../../palomar/Aster/Challenge.lean#L112)
  of the weights summed over columns ([`Aster.casterScore`](../../Aster/Tools/Caster.lean#L105)). The weights are those of ASTER's
  implementation (`src/sequence.hpp` and `src/sequence-pair.hpp`, function `quadPos`), since the
  F84 weights printed in CASTER are not consistent (C1). "Allows any form of mutation rate
  heterogeneity" is read as CASTER's model has it: rates that vary across branches, genes and
  sites. Branch lengths count the expected redraws of a base from the equilibrium
  frequencies, so that every rate heterogeneity across branches or sites changes only the lengths.

## 7. Departures from the paper's proofs

The paper proves nothing itself, so no formal proof departs from one of its proofs. Where a claim is
attributed to a source, the formal proof follows the source when the source's argument is
available: ASTRAL's results are lean4-astral's proofs of Mirarab et al. 2014; the anomaly of
Solís-Lemus, Yang, Ané 2016 is their concordance factor followed by their numbers. CASTER's proofs
are in its supplement, which could not be obtained: the expected weights on one gene tree are
computed directly, an argument of this formalization.

## 8. What each result depends on

Generated from [`scripts/Audit.lean`](../../scripts/Audit.lean).

| Claim | Lean | Results from prior work used |
| --- | --- | --- |
| intro:quartets | [`Aster.card_quartets`](../../Aster/Framework/Objective.lean#L42) | none |
| intro:quartets, sum | [`Aster.quartetSupport_eq_sum_quartets`](../../Aster/Framework/Objective.lean#L61) | none |
| intro:consistent-sum, max | [`Aster.quartetSupport_lt_of_dominates`](../../Aster/Framework/Objective.lean#L80) | none |
| intro:consistent-sum | [`Aster.IsQuartetConsistent.tendsto_optimal`](../../Aster/Framework/Consistency.lean#L124) | none |
| intro:consistent-sum, iid | [`Aster.isQuartetConsistent_of_iid`](../../Aster/Framework/Consistency.lean#L140) | none |
| intro:consistent-sum, ASTRAL | [`Aster.astral_isQuartetConsistent`](../../Aster/Tools/AstralIV.lean#L73) | [`External.Mirarab2014.thm2_margin`](../../Aster/External/Mirarab2014/Astral.lean#L48) |
| intro:consistent-sum, CASTER | [`Aster.caster_tendsto_optimal`](../../Aster/Tools/Caster.lean#L121) | none |
| intro:no-enumeration | [`Aster.two_mul_quartetSupport_eq_sum_nodes`](../../Aster/Tools/AstralIV.lean#L136) | none |
| intro:no-enumeration, ASTRAL | [`Aster.astral_score_from_gene_tree_nodes`](../../Aster/Tools/AstralIV.lean#L148) | [`External.Mirarab2014.supp_W`](../../Aster/External/Mirarab2014/Astral.lean#L82) |
| aster:same-strategy | [`Aster.astral_score_eq`](../../Aster/Tools/AstralIV.lean#L42) | none |
| aster:placement | [`Phylogenetics.IsBinaryClusterTree.place`](../../Aster/Search/Placement.lean#L80) | none |
| aster:placement, any order | [`Aster.exists_isGreedyTree`](../../Aster/Search/Placement.lean#L189) | none |
| aster:nni | [`Phylogenetics.IsBinaryTree.nni`](../../Aster/Search/NNI.lean#L349) | none |
| aster:nni, stops | [`Aster.exists_isNNIImprovement_isNNILocalOptimum`](../../Aster/Search/NNI.lean#L527) | none |
| aster:dp | [`Aster.aster_dp`](../../Aster/Search/DP.lean#L599) | none |
| aster:dp, search | [`Aster.aster_search`](../../Aster/Search/Algorithm.lean#L88) | none |
| aster:dp, runs | [`Aster.exists_aster_run`](../../Aster/Search/Algorithm.lean#L113) | none |
| astraliv:consistency | [`Aster.astraliv_consistency`](../../Aster/Tools/AstralIV.lean#L97) | [`External.Mirarab2014.thm2_exact`](../../Aster/External/Mirarab2014/Astral.lean#L60), [`External.Mirarab2014.thm2_default`](../../Aster/External/Mirarab2014/Astral.lean#L70) |
| caster:quartet-sum | [`Aster.casterScore_eq_sum_quartets`](../../Aster/Tools/Caster.lean#L110) | none |
| caster:pair | [`External.Zhang2025.exists_isLM_RY_not_isTN93`](../../Aster/External/Zhang2025/Models.lean#L144) | none |
| caster:general | [`External.Zhang2025.isLM_RY_of_isF84`](../../Aster/External/Zhang2025/Models.lean#L167) | [`External.Zhang2025.isLM_RY_of_isTN93`](../../Aster/External/Zhang2025/Models.lean#L133), [`External.Zhang2025.isTN93_of_isF84`](../../Aster/External/Zhang2025/Models.lean#L155) |
| disc:central | [`Aster.central_theorem`](../../Aster/Discussion.lean#L36) | [`External.Mirarab2014.thm2_quartet`](../../Aster/External/Mirarab2014/Astral.lean#L39) |
| disc:gene-flow | [`Aster.central_theorem_fails_under_gene_flow`](../../Aster/Discussion.lean#L48) | [`External.SolisLemus2016.anomaly_displayCF`](../../Aster/External/SolisLemus2016/FourTaxa.lean#L256) |

Every declaration listed depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound). Every
claim is stated in the paper without proof, so the route check compares no route.

## 9. Not formalized

Not mathematical claims:

- the performance and empirical statements (the bird phylogeny in 2 hours, the better handling of
  missing data and of several individuals, CASTER's speed and its mammalian analysis, WASTER's
  accuracy at low coverage) and the recommendations to users (support thresholds, which tool to
  use);
- the software's capabilities: branch lengths in substitution units through CASTLES-Pro, coalescent
  unit lengths, quartet support annotations, local posterior probabilities, super-trees, sliding
  windows, guide trees, the unpublished SISTER;
- WASTER, described only by its input ("a k-mer-based approach to identify variable sites") with no
  property of its score claimed;
- the remark that no scalable algorithm allows quartet weighting for multi-copy genes, a statement
  about the literature.

Claims whose formalization is not done:

| Claim | Why |
| --- | --- |
| wASTRAL's weights and the consistency of its scores; the search's optimal placement, its output under dominance, its running time `O(kHn² log n)` (linear in `k`), and the divide-and-conquer (`wastral:weights`, `astraliv:linear`, `aster:dac`) | results of Zhang, Mirarab 2022b, which lean4-wastral formalizes; stated here once that repository exists |
| ASTRAL-Pro's tagged score, its consistency, its value on single-copy binary gene trees (`astralpro:score`, `astralpro:aster`, `astralpro:single-copy`) | results of Zhang et al. 2020 and Zhang, Mirarab 2022a, which lean4-astral-pro and lean4-astral-pro2 formalize |
| ASTRAL-III's running time and its score with polytomies (`astraliv:linear`, `astralpro:polytomies`) | results of Zhang et al. 2018, which lean4-astral-iii formalizes |
| ASTRAL-multi's consistency (`astraliv:multi`) | a result of Rabiee, Sayyari, Mirarab 2019, which lean4-astral-multi formalizes |
| The sum optimized "without ever listing or enumerating all quartets", for the tools other than ASTRAL (`intro:no-enumeration`): CASTER's count formulas, wASTRAL's counters, ASTRAL-Pro's weights | ASTRAL's formula is proved; wASTRAL's and ASTRAL-Pro's belong to their papers (above); CASTER's count formula for a tripartition is not formalized |
| The parameter counts of the models (GTR nine or eight, LM seven or six, TN93 six or five, `caster:pair`) | a convention (E4); the models and their inclusions are formalized, not the dimensions of their parameter spaces |
| CASTER's Theorem 1 beyond one gene tree (`caster:consistent`, `caster:site`) | the step "With deep coalescence, the expected scores of all three topologies are the same" needs the multispecies coalescent with branch lengths and its restriction to four species, which the collection lacks; the passage from that step to consistency is proved ([`Aster.caster_tendsto_optimal`](../../Aster/Tools/Caster.lean#L121)) |

## 10. The paper in the literature

Searched on 2026-12-05: the citations of the paper in Semantic Scholar (75 records) and OpenAlex
(127), Crossref (for corrections to ASTER and to CASTER: none recorded), PubMed (CASTER, PMID
39847611: no erratum linked), bioRxiv, GitHub (the ASTER repository's releases, commits and issues;
Lean repositories), the Palomar registry, and the web. Google Scholar and Science's article page
could not be queried by an automated client. Works are kept when they prove or claim something
about the paper's framework, its search, its tools' consistency, or its stated limitation.

### Before the paper

- The ASTRAL line, as the paper tells it: ASTRAL (Mirarab et al. 2014, Bioinformatics 30(17)
  i541-i548, [doi:10.1093/bioinformatics/btu462](https://doi.org/10.1093/bioinformatics/btu462)),
  ASTRAL-II (Mirarab, Warnow 2015, Bioinformatics 31(12) i44-i52), ASTRAL-III (Zhang et al. 2018,
  BMC Bioinformatics 19:153), ASTRAL-multi (Rabiee et al. 2019, Mol. Phylogenet. Evol. 130),
  ASTRAL-MP (Yin et al. 2019, Bioinformatics 35(20)), ASTRAL-Pro (Zhang et al. 2020, MBE 37(11)),
  ASTRAL-Pro 2 (Zhang, Mirarab 2022, Bioinformatics 38(21)), wASTRAL (Zhang, Mirarab 2022, MBE
  39(12)) and CASTER (Zhang, Nielsen, Mirarab 2025, Science 387 eadk9688). Section 2 says what the
  formalization uses from each. WASTER (Zhang, Nielsen) was a preprint when the paper appeared and
  is published in MBE 43(4) msag073 (2026); CASTLES-Pro (Tabatabaee et al.), which gives ASTRAL-IV
  its branch lengths, is published in GBE 17(11) evaf200 (2025).
- The theory of quartet scores: the four-taxon theorem of Allman, Degnan, Rhodes 2011 (J. Math.
  Biol. 62), the absence of anomalous unrooted quartet gene trees (Degnan 2013, Syst. Biol. 62),
  the sample complexity of ASTRAL (Shekhar, Roch, Mirarab 2018, IEEE/ACM TCBB 15(5)), and the
  NP-hardness of the objective (Lafond, Scornavacca 2019, Theor. Comput. Sci. 769), which makes the
  ASTER search a heuristic.
- Methods for the same objective that the paper does not mention: TREE-QMC (Han, Molloy 2023,
  Genome Res. 33(7)) and weighted TREE-QMC (Han, Molloy 2025, Syst. Biol. 74(5)), which maximize the
  summed quartet score by divide-and-conquer on a quartet graph; wQFM (Mahbub et al. 2021,
  Bioinformatics 37(21)) and wQFM-TREE (Rafi et al. 2025, Bioinf. Adv. 5(1)); and, for alignments,
  SVDquartets (Chifman, Kubatko 2014, Bioinformatics 30(23)).
- Gene flow: besides Solís-Lemus, Yang, Ané 2016, which the paper cites, Long and Kubatko (2018,
  Syst. Biol. 67(5), [doi:10.1093/sysbio/syy020](https://doi.org/10.1093/sysbio/syy020)) show that
  ASTRAL is inconsistent under some gene flow.

### Concurrent work

- Dinh, Baños (2025), *Misspecification strikes: ASTRAL can mislead in the presence of
  hybridization, even for nonanomalous scenarios*, MBE 42(3) msaf049,
  [doi:10.1093/molbev/msaf049](https://doi.org/10.1093/molbev/msaf049): under the network
  multispecies coalescent, ASTRAL's optimum can be a tree that the network does not display, even
  without anomalous quartets. It sharpens the limitation the paper states.
- Network methods built on quartets address the same limitation by another model: NANUQ and
  NANUQ+ (Allman, Baños, Rhodes 2019 and 2025, Algorithms Mol. Biol.), TINNiK (Allman et al. 2024,
  Algorithms Mol. Biol. 19:23), SNaQ (Solís-Lemus, Ané 2016) and PhyNEST (Kong et al. 2025, Syst.
  Biol. 74(1)). None gives a summed quartet score whose optimum is the true tree under gene flow.

### Since the paper

- No correction to ASTER or to CASTER is recorded by Crossref or PubMed, and no later version of
  CASTER's Fig. 1D with the weights of E2 was found; the issue version of CASTER (387(6737)) was not
  seen.
- The ASTER package: releases 1.23 (July 2025) and 1.25 (April 2026) add a generalized ABBA-BABA
  statistic for gene flow (Zhang, Nielsen 2026, preprint,
  [doi:10.64898/2026.07.06.736715](https://doi.org/10.64898/2026.07.06.736715)) and a tool named
  SISTER that reads distance or shape matrices; no paper on SISTER was found.
- Gene flow: Dai, Han, Molloy (2026, TOB-QMC, Genome Res.,
  [doi:10.1101/gr.282203.126](https://doi.org/10.1101/gr.282203.126)) and Rhodes, Allman, Ané,
  Baños (2026, ECToBlob, preprint,
  [doi:10.64898/2026.05.28.728501](https://doi.org/10.64898/2026.05.28.728501)) show that, under the
  network multispecies coalescent, an optimum of the summed quartet score refines the tree of blobs
  with probability tending to one; BROOQS (Arasti, Mirarab 2026, preprint,
  [doi:10.64898/2026.08.31.748319](https://doi.org/10.64898/2026.08.31.748319)) resolves level-1
  cycles from quartet statistics computed without listing quartets.
- Consistency of the tools: Parsons, Liu, Dua, Markin, Molloy (2026, preprint,
  [doi:10.64898/2026.01.20.700722](https://doi.org/10.64898/2026.01.20.700722)) prove parts of
  ASTRAL-Pro's consistency under the DLCoal model (E1). He, Scornavacca, Chan (2026, Peer Community
  J. 6:e25, [doi:10.24072/pcjournal.694](https://doi.org/10.24072/pcjournal.694)) show that
  dependence between gene trees lowers ASTRAL's effective sample size, which bears on the
  independence that every consistency claim of the paper assumes.
- Running time: in a comparison by Saha and Bayzid (2026, ASTRAL-X, preprint,
  [doi:10.64898/2026.07.31.742122](https://doi.org/10.64898/2026.07.31.742122)) the ASTER search was
  the slowest method tested at the largest sizes. No work bounds the running time of the ASTER
  search with NNI moves or proves that search consistent.

### Formalizations

No formalization of ASTER or of its tools was found. In the collection of this repository,
lean4-astral formalizes ASTRAL (2014) and lean4-allman2011 the four-taxon probabilities of the
multispecies coalescent; this repository requires both. Outside it, the search found no
formalization of quartet-score methods or of the multispecies coalescent in Lean, Coq or Isabelle;
the nearest are two Lean 4 repositories on the Bandelt-Dress maximum quartet distance
(rvazdev-ex/quartet_distance_bandelt_dress, huanglibo389/bandelt-dress-quartet-lean), which concern
distances between trees, and Palomar entries on the population-genetic Kingman coalescent. None was
used here.

## 11. What's next

### Open directions

- **Weighting for multi-copy gene trees** (the paper: "no scalable algorithm has been devised to
  allow quartet weighting ... for multi-copy genes"). The framework here applies to any weights; what
  is missing is a scalable computation of ASTRAL-Pro's speciation-driven quartets weighted by support
  and length, and a model in which such weights are consistent for each quartet.
- **Gene flow** (the paper: "It remains to be seen if this limitation can be resolved ... by
  optimizing other scores"). The anomaly of Solís-Lemus, Yang, Ané 2016 shows that the counts of
  gene trees are not consistent for each quartet when the target is the major tree; a score that is
  would need more of the data than the topologies of the gene trees. The later results on trees of
  blobs (Section 10) give a weaker target that the same objective reaches.
- **CASTER's weights.** Under the weights of ASTER's implementation the alternatives of a gene tree
  have expected weight zero under F84. Numerical checks made during this work find the same under
  TN93 on one gene tree, which CASTER does not claim; but under TN93 the excess of the gene tree's
  topology over its alternatives depends on how the pendant lengths split between the two cherries,
  not only on their total, so the average over the coalescent in CASTER's proof does not carry over.
  Under F84, JC69 and the LM models that excess depends on the total only (the closed forms of
  Section 2), which is what that average uses. Whether weights of single sites
  or of pairs can be consistent under GTR is open (CASTER: "We were unable to find a single-site
  weighting scheme with provable guarantees under ... (GTR)").
- **The search.** wASTRAL proves that its placement-and-DP search returns the species tree when
  each quartet tree of the species tree outweighs its alternatives (its Theorem 4); with the NNI
  moves, an optimal tree admits no improving move ([`Aster.IsNNIImprovement.eq_of_isWQCOptimal`](../../Aster/Search/NNI.lean#L540)) and
  the dynamic program returns a dominant tree that it meets
  ([`Aster.IsAsterOutput.eq_of_dominates_of_initial`](../../Aster/Search/Algorithm.lean#L140)), so the same holds for the search the paper
  describes once the placement step is shown to build the dominant tree.

### Simpler proofs

The paper gives no proofs. For the cited results proved here: CASTER's gene-tree step under F84 has
a short argument by the decomposition of each branch into keeping the base, redrawing it within its
class, or redrawing it from the equilibrium frequencies, under which the weights of ASTER's
implementation average to zero over two independent draws; the formal proof computes the
expectations instead. The pair weights reduce to the two-letter chain of the lumped bases, which
makes the gap a product of path factors.

### The formalization

- Section 9's results of wASTRAL, ASTRAL-Pro, ASTRAL-Pro 2, ASTRAL-III and ASTRAL-multi, from the
  repositories that formalize them.
- The multispecies coalescent with branch lengths and its restriction to four species, for
  CASTER's Theorem 1; it belongs in lean4-phylogenetics, next to the coalescent of gene tree
  topologies.
- [`Aster/External/SolisLemus2016/`](../../Aster/External/SolisLemus2016) holds a computation of the concordance factors of a network with
  a 3-cycle that lean4-ectoblob also holds; [`Aster/External/Zhang2025/`](../../Aster/External/Zhang2025) holds substitution models
  (F84, TN93, GTR, the LM models) that the collection's foundation on sequence models lists as
  missing in lean4-phylogenetics. Both are candidates to move up the tree.
- The framework ([`Aster/Framework/`](../../Aster/Framework)) and the search ([`Aster/Search/`](../../Aster/Search)) concern every method that
  maximizes a summed quartet score, and belong in the hub lean4-phylo-species-tree once a second
  repository uses them.
