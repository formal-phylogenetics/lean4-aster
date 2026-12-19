# Audit of the paper and the formalization

Paper: Chao Zhang, Rasmus Nielsen, Siavash Mirarab, *ASTER: A Package for Large-Scale Phylogenomic
Reconstructions*, Molecular Biology and Evolution 42(8) (2025) msaf172,
[doi:10.1093/molbev/msaf172](https://doi.org/10.1093/molbev/msaf172). A Brief Communication, with
no preprint and no TeX source: the audit was made against the published version (its PDF and its
PubMed Central XML, PMC12343031). The paper has no numbered results; its claims carry the labels
of [`paper_routes.tsv`](paper_routes.tsv), named after their sections (`intro:`, `aster:`,
`astraliv:`, `sec-caster:`, `disc:`, …); the results of other works carry the labels of their
sources, prefixed with the source's id in the catalogs (`wastral:thm:3`, `caster:thm1`).

Status of the formalization:

- The paper states its mathematics without proofs, as properties of the methods it gathers.
  Formalized and proved: the framework that connects the tools (a score consistent for each
  quartet, summed over all quartets, gives a consistent estimator), the ASTER search (greedy
  placement, NNI moves, the dynamic program over the tripartitions of the initial trees), which
  returns the dominant tree whatever its choices and so is consistent for every score consistent
  for each quartet; the scores of ASTRAL, of wASTRAL's support and length weightings, of ASTRAL-Pro
  and of CASTER in the framework; ASTRAL's and ASTRAL-Pro's scores computed without listing
  quartets, and CASTER's from counters; the four-taxon theorem of the multispecies coalescent and
  its failure under gene flow; CASTER's substitution models, its site and pair weights on one gene
  tree, and its consistency under the multispecies coalescent (its Theorem 1). The claims not
  formalized are listed in Section 9.
- Cited results: those of ASTRAL, wASTRAL, ASTRAL-II, ASTRAL-III, ASTRAL-Pro, ASTRAL-multi and
  CASTER are stated in [`Aster/External/`](../../Aster/External) and proved from the repositories of the
  collection that formalize those papers, which this repository requires; those of Solís-Lemus,
  Yang, Ané 2016 are proved in [`Aster/External/`](../../Aster/External), on the network of their Fig. 1 and its concordance
  factors in lean4-phylo-network. CASTER's models and weights are defined in
  [`Aster/External/`](../../Aster/External) as well, and bridged to lean4-caster's; its step on one gene tree for single
  sites and the inclusions between its models are proved from lean4-caster's through these
  bridges. Two parts of the step on one gene tree are proved by arguments of this repository
  (Section 7): under F84 the expected weights themselves, which CASTER does not state, and the step
  for pairs of sites with the weights of ASTER's implementation.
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
| Errors in the works the paper cites | C1: CASTER's Fig. 1D and its supplementary table print two of its F84 weights exchanged, and with them the step of its Theorem 1 on one gene tree fails (its proof computes with the consistent weights); C2: slips in the numbers of Solís-Lemus, Yang, Ané 2016 |
| Missing hypotheses | none in the paper's own claims; its consistency claims presuppose a binary species tree, as the cited theorems do (Section 4) |
| Use of cited results | Section 2: the claims on wASTRAL and ASTRAL-Pro go beyond what those papers prove (E1) |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| Under the multispecies coalescent each quartet tree of the species tree is strictly the most probable quartet gene tree | introduction ("theoretical advantages"), Discussion ("the central theorem") | Allman, Degnan, Rhodes 2011; Degnan 2013 | [`External.Mirarab2014.thm2_quartet`](../../Aster/External/Mirarab2014/Astral.lean#L43) | lean4-astral's [`Astral.quartet_prob_lt`](https://github.com/formal-phylogenetics/lean4-astral/blob/318df7cf88593066f667bf8f1f00092baa461201/Astral/Approach/Coalescent.lean#L288), from the four-taxon probabilities of lean4-allman2011 |
| ASTRAL is statistically consistent, exact and in default mode | "ASTRAL was designed for statistical consistency under the MSC model" | Mirarab et al. 2014, Theorem 2 | [`External.Mirarab2014.thm2_exact`](../../Aster/External/Mirarab2014/Astral.lean#L64), `thm2_default`, `thm2_margin` | lean4-astral's Theorem 2 |
| The weight of a tripartition from the nodes of the gene trees | the sum is optimized "without ever listing or enumerating all quartets" | Mirarab et al. 2014, Supplement, Section 1 | [`External.Mirarab2014.supp_W`](https://github.com/formal-phylogenetics/lean4-astral-ii/blob/7862af86188b7bb9f061f5ed0caae790e7c87aed/AstralII/External/Mirarab2014/Tripartitions.lean#L82) | lean4-astral's `supp_W`, in the statement of lean4-astral-ii, which declares it under this name |
| The concordance factors of the network of Fig. 1, and the anomaly at Table 1, set 1, `γ = 0.3` | "does not hold true for some gene flow scenarios" | Solís-Lemus, Yang, Ané 2016, pp. 4-5 | [`External.SolisLemus2016.cf_abcd`](../../Aster/External/SolisLemus2016/FourTaxa.lean#L56), `anomaly`, `anomaly_displayCF` | the network multispecies coalescent of lean4-phylogenetics, computed along chains (lean4-phylo-network), then the source's numbers |
| The expected site weights on one gene tree, F84 and JC69 | "defining a way to weight site patterns for each quartet to enable a statistically consistent estimator" | Zhang, Nielsen, Mirarab 2025 (CASTER), Theorem 1, Fig. 1C, 1D; supplementary material, Proposition 2 (Eqs. S21, S30, S33) | [`External.Zhang2025.f84_expected_gap`](../../Aster/External/Zhang2025/Prop2.lean#L63), `jc69_expected_gap`, `f84_expected_true`, `f84_expected_alt`, `f84_expected_lt` | lean4-caster's [`Caster.prop2_f84`](https://github.com/formal-phylogenetics/lean4-caster/blob/304580bf8d1e49bf4ca681c05ba86ea820e3cdd1/Caster/Prop2.lean#L1328) and [`Caster.prop2_jc69`](https://github.com/formal-phylogenetics/lean4-caster/blob/304580bf8d1e49bf4ca681c05ba86ea820e3cdd1/Caster/Prop2.lean#L919) (the gaps, `f84_expected_gap`, `jc69_expected_gap`), through the bridges of the bases, of the lengths and of the weights. The expected F84 weights themselves (`f84_expected_true`, `f84_expected_alt`), which the source does not state, are the formalization's own: the expectation factors through the two internal nodes of the gene tree, where `φ_R` and `φ_Y` have mean zero. The source verifies the gaps by computer algebra on representative patterns ("It can be mechanically verified that (Mathematica script provided)") |
| The expected pair weights on one gene tree under the LM models | CASTER-pair "assumes one of three ... 'lumpable' sub-models of GTR" | CASTER, Theorem 1; supplementary material, Proposition 2 and Lemma 1 (Eqs. S36 to S46) | [`External.Zhang2025.pair_expected_LM`](../../Aster/External/Zhang2025/Pair.lean#L583), from `IsLM.lumpedRates`, `lumpPattern_eq`, `isLumpedChain`, `pair_expected_true`, `pair_expected_alt` | the source's: the lumped letters of an LM model follow a two-letter chain, and the two sites are independent. The source takes the lumping from Kemeny and Snell (Theorem 6.3.2, under a wrong reference number, C1); here it is proved, by reversibility and uniqueness for a linear differential equation. The pair weights are those of ASTER's implementation, which differ from the supplement's Fig. S2A by terms whose expectation does not depend on the topology, so the expected weights differ from its Eqs. S44 and S45 by a constant and the gap is its Eq. S46 |
| TN93 inside LM1, F84 inside TN93, F81 and K81 inside every LM model | "one is a generalization of TN93", "CASTER-pair allows a more general model" | CASTER, Materials and methods; supplementary material, Eqs. S1, S2 and Remark 1 | [`External.Zhang2025.isLM_RY_of_isTN93`](../../Aster/External/Zhang2025/Inclusions.lean#L44), `isTN93_of_isF84`, `isLM_of_isF81`, `isLM_of_isK81` | lean4-caster's theorems, on its rate matrices, through the bridges of the models (a predicate on the rates here, a matrix there) |
| CASTER's Theorem 1: maximizing its score is a consistent estimator, for single sites under JC69 and F84 and for pairs under the LM models, with the multispecies coalescent and rates as its Remark 2 allows; its Proposition 1, the average over the coalescent; several sites per gene | "defining a way to weight site patterns ... to enable a statistically consistent estimator"; "allows any form of mutation rate heterogeneity" | CASTER, Theorem 1; supplementary material, Proposition 1 (Eqs. S16 to S20), Remark 2, "Sampling multiple sites" | [`External.Zhang2025.caster_theorem1_site`](../../Aster/External/Zhang2025/Theorem1.lean#L111), `caster_theorem1_pair`, `caster_prop1_site`, `caster_prop1_pair`, `caster_multiSite_consistent` | lean4-caster's theorems |
| CASTER's score from the counters of each node | the sum is optimized "without ever listing or enumerating all quartets" | CASTER, supplementary material, Eqs. S7 to S10 | [`External.Zhang2025.caster_eq_S7`](../../Aster/External/Zhang2025/Scoring.lean#L46), `caster_eq_S8`, `caster_eq_S9`, `caster_eq_S10`, `caster_eq_S10_lm23` | lean4-caster's theorems |
| The LM models have seven parameters | "6-parameter 'lumpable' sub-models of GTR" (E4) | CASTER, supplementary material, p. S3 | [`External.Zhang2025.caster_lm1_params`](../../Aster/External/Zhang2025/Parameters.lean#L43), `caster_lm23_params` | lean4-caster's theorems |
| The weights of gene trees by support and branch length, and their special cases | "weighting gene trees based on their branch lengths and/or support values" | Zhang, Mirarab 2022b (wASTRAL), Eqs. (2) to (5) | [`External.ZhangMirarab2022b.hybrid_special`](../../Aster/External/ZhangMirarab2022b/Weights.lean#L44), `score_unweighted` | lean4-wastral's theorems |
| wASTRAL's support and length weightings are consistent, and its search returns the species tree | the introduction's "proved to be statistically consistent" | wASTRAL, Theorem 1, Remarks 1 and 2 | [`External.ZhangMirarab2022b.thm1_consistency`](../../Aster/External/ZhangMirarab2022b/Consistency.lean#L57), `consistent_DStrict`, `rem1_support`, `rem2_support`, `rem1_mscNaive`, `rem2_mscNaive`, `rem1_mscVariable`, `rem2_mscVariable` | lean4-wastral's theorems |
| The optimal placement, the output under dominance, the cost of the search, the divide-and-conquer | the ASTER search, "first introduced by Zhang and Mirarab (2022b)"; "a divide-and-conquer strategy"; "scales linearly with the number of genes" | wASTRAL, Theorems 3 to 6, Proposition 4 | [`External.ZhangMirarab2022b.thm3`](../../Aster/External/ZhangMirarab2022b/Search.lean#L51), `thm4`, `thm4_weighting`, `prop4`, `thm5`, `thm6` | lean4-wastral's theorems |
| ASTRAL-Pro's per-locus quartet score, from the nodes of the gene trees | "tags internal nodes ... discount quartets ... avoids double-counting" | Zhang et al. 2020 (ASTRAL-Pro), Proposition 1, Lemmas 2 and 4, Theorem 1 | [`External.ZhangEtAl2020.prop1`](../../Aster/External/ZhangEtAl2020/Score.lean#L51), `prop1_unrooted`, `lemma2`, `lemma4`, `wProNode_eq`, `thm1` | lean4-astral-pro's theorems |
| On single-copy gene trees with only speciations, ASTRAL-Pro is ASTRAL | "for single-copy inputs ... ASTRAL-Pro can be run if the input trees are fully resolved" | ASTRAL-Pro, Claim 2 and the reduction before it | [`External.ZhangEtAl2020.plScore_eq_score`](../../Aster/External/ZhangEtAl2020/Score.lean#L110), `claim2` | lean4-astral-pro's theorems |
| ASTRAL-Pro's consistency: under gene duplication and loss, and under the multispecies coalescent for single-copy gene trees | the introduction's "proved to be statistically consistent" (E1) | ASTRAL-Pro, Proposition 3, Theorem 2 | [`External.ZhangEtAl2020.prop3`](../../Aster/External/ZhangEtAl2020/Consistency.lean#L45), `thm2`, `thm2_returns`, `consistent_msc` | lean4-astral-pro's theorems |
| ASTRAL-III's running time | "`O(k^2.73)` in the worst case" | Zhang et al. 2018 (ASTRAL-III), Theorem 1 | [`External.ZhangEtAl2018.X_linear`](../../Aster/External/ZhangEtAl2018/RunningTime.lean#L50), `D_linear`, `thm1`, `thm1_default`, `thm1_nk`, `thm1_enumeration` | lean4-astral-iii's theorems |
| The weight of a tripartition from gene trees with polytomies | "ASTRAL-IV, which can handle polytomies" | Mirarab, Warnow 2015 (ASTRAL-II), Section 3.3, Eq. (3) | [`External.MirarabWarnow2015.poly_weight`](../../Aster/External/MirarabWarnow2015/Polytomies.lean#L42) | lean4-astral-ii's theorem |
| ASTRAL-multi is consistent | "extended later by Rabiee et al. 2019 to handle multiple individuals per species" | Rabiee, Sayyari, Mirarab 2019, Sections 2.2 and 2.4 | [`External.RabieeEtAl2019.multi_consistent`](../../Aster/External/RabieeEtAl2019/Consistency.lean#L48), `multi_consistent_default` | lean4-astral-multi's theorems |

### Standard facts used without citation

| Fact | Where | In the formalization |
| --- | --- | --- |
| There are `C(n, 4)` sets of four species | introduction | `Finset.card_powersetCard`, in [`Aster.card_quartets`](../../Aster/Framework/Objective.lean#L47) |
| The strong law of large numbers | consistency of every summed score | `ProbabilityTheory.strong_law_ae`, in [`Aster.isQuartetConsistent_of_iid`](../../Aster/Framework/Consistency.lean#L140) |
| A finite intersection of events of probability tending to one has probability tending to one | from each quartet to all quartets | [`Aster.tendsto_measure_biInter_finset`](../../Aster/Framework/Consistency.lean#L52) |
| A binary tree is determined by its quartet trees | the unique optimum | lean4-phylogenetics' [`Phylogenetics.IsBinaryTree.eq_of_forall_displays`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Splits.lean#L1094), in lean4-phylo-astral's [`PhyloAstral.quartetSupport_lt_of_dominates`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/Dominance.lean#L56) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Allman, Degnan, Rhodes 2011 | introduction, Discussion | Correct: the four-taxon theorem is what makes a quartet score consistent under the multispecies coalescent. |
| Mirarab et al. 2014; Mirarab, Warnow 2015; Zhang et al. 2018 | ASTRAL-IV | Correct for ASTRAL's consistency with binary gene trees. ASTRAL-III warns that contracting low-support branches, which the paper recommends, "may lose statistical guarantees of consistency" (E1). |
| Zhang, Mirarab 2022b (wASTRAL) | introduction, ASTER, wASTRAL | The weighted score that wASTRAL uses by default, with both supports and lengths, is only conjectured consistent there (E1). The ASTER search is introduced there without the NNI step (E2). |
| Zhang et al. 2020; Zhang, Mirarab 2022a (ASTRAL-Pro, ASTRAL-Pro 2) | introduction, ASTRAL-Pro-3 | ASTRAL-Pro is proved consistent under a model of gene duplication and loss without incomplete lineage sorting, and under the multispecies coalescent only for single-copy input (E1). |
| Rabiee, Sayyari, Mirarab 2019 | ASTRAL-IV | Correct. |
| Zhang, Nielsen, Mirarab 2025 (CASTER) | CASTER | Theorem 1 as stated names the F84 weights of its Fig. 1D, which its supplementary table repeats, and with those its step on one gene tree fails, and so does the theorem for species trees with little incomplete lineage sorting (C1); its proof computes with the weights of ASTER's implementation. The paper's claim, "defining a way to weight site patterns ... to enable a statistically consistent estimator", holds for the weights of ASTER's implementation; of its proof, the step on one gene tree (the supplement's Proposition 2) is proved here, and the theorem, with the average over the coalescent (Proposition 1), is lean4-caster's ([`External.Zhang2025.caster_theorem1_site`](../../Aster/External/Zhang2025/Theorem1.lean#L111), `caster_theorem1_pair`). |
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
models ([`Aster.wastral_support_isQuartetConsistent`](../../Aster/Tools/Wastral.lean#L133), [`Aster.wastral_length_isQuartetConsistent`](../../Aster/Tools/Wastral.lean#L193),
[`Aster.wastral_length_variable_isQuartetConsistent`](../../Aster/Tools/Wastral.lean#L248), from wASTRAL's Theorem 1 and Remark 1), and
CASTER's with the weights of ASTER's implementation (C1), whose consistency is formalized as CASTER
states it, for the whole tree ([`Aster.caster_site_consistent`](../../Aster/Tools/Caster.lean#L190), [`Aster.caster_pair_consistent`](../../Aster/Tools/Caster.lean#L234), from
lean4-caster's Theorem 1). ASTRAL-Pro's consistency is formalized as its sources state it:
under duplication and loss ([`Aster.astralpro_consistency_gdl`](../../Aster/Tools/AstralPro.lean#L378)), and under the multispecies
coalescent for single-copy gene trees ([`Aster.astralpro_consistency_msc`](../../Aster/Tools/AstralPro.lean#L395)).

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
in the worst case. The upper bounds are formalized: ASTRAL-III's, with the search for the
tripartitions counted, is at most `c k^2.73` operations for a fixed set of species
([`Aster.astral3_running_time_k`](../../Aster/Tools/AstralIVFamily.lean#L125)), and the cost of wASTRAL's placement and dynamic program is at most
a constant times `k` ([`Aster.astraliv_linear_in_genes`](../../Aster/Tools/Wastral.lean#L474), from wASTRAL's Proposition 4, whose bound
is affine in `k`, so linear for `k ≥ 1`). Both are upper bounds on operations; the second does not
count the NNI step.

### E4. Section CASTER: "6-parameter"

CASTER calls the LM models "seven-parameter" special cases of the "nine-parameter" GTR model,
counting the overall rate ("the LM1 model has 7 free parameters ..., which would reduce by one if we
force the expected number of substitutions per site per unit branch length to 1", supplementary
material, p. S3); the paper's "6-parameter" counts relative rates only. Both describe the same
models: the seven parameters determine an LM model and scale its exchangeabilities together
([`External.Zhang2025.caster_lm1_params`](../../Aster/External/Zhang2025/Parameters.lean#L43), `caster_lm23_params`, from lean4-caster), so fixing the
overall rate leaves six.

### E5. Typos

- Abstract: "single-copy gene tees" for "gene trees".
- Section ASTRAL-IV: "leading to following four advantages" for "leading to the following four
  advantages".
- References: "Mol Biol Evo" for "Mol Biol Evol" (Zhang and Mirarab 2022b); "ASTRAL-pro" for
  "ASTRAL-Pro" in the title of Zhang et al. 2020; a stray "page 2025.01.20.633983" in the reference
  to WASTER.
- The tool is written "ASTRAL-Pro-3" (section title), "ASTRAL-Pro3" and "ASTRAL-Pro 3".

### Errors in the works the paper cites

#### C1. CASTER, Fig. 1D and its supplementary table: two F84 weights exchanged

The paper's account of CASTER-site rests on CASTER's site-pattern weights. CASTER's Theorem 1 names
"the associated site pattern weights defined in Fig. 1, C and D", and its supplementary material
says "Weights for JC69 and F84 models are defined in Fig. 1CD ... and they are all summarized in
the table below" (Materials and Methods, Optimization problem, p. S4). Fig. 1D (First Release) and
that table (p. S5) give the columns `R₁R₂Y₁Y₁` and `Y₁Y₁R₁R₂` (`AG|CC`, `AG|TT`) the weight
`-2 π_A π_G (π_C² + π_T²)`, and the columns `R₁R₁Y₁Y₂` and `Y₁Y₂R₁R₁` (`AA|CT`, `GG|CT`) the
weight `-2 π_C π_T (π_A² + π_G²)`. The supplement's own counting formula (Eq. S9, p. S10) and its
proof of the step of Theorem 1 on one gene tree (Proposition 2, Eq. S31, p. S37, introduced by
"according to Fig. 1D") use the product form `φ_R(x_a, x_b) φ_Y(x_c, x_d) + φ_Y(x_a, x_b) φ_R(x_c,
x_d)`, where `φ_R(x, y)` is `2 π_A π_G` for two equal purines, `-(π_A² + π_G²)` for two distinct
purines and `0` otherwise, and `φ_Y` is the same for pyrimidines. It gives these two columns each
other's weights; so does ASTER's implementation
(`src/sequence.hpp`, `quadPos` and `scorePos`). With the tabulated weights the step on one gene tree fails: with base frequencies `(π_A, π_C, π_G,
π_T) = (2/5, 1/5, 1/10, 3/10)` under F81 (F84 with `κ = 0`), on one gene tree, an alternative has
the larger expected weight ([`External.Zhang2025.printed_not_consistent`](../../Aster/External/Zhang2025/Prop2.lean#L97), from lean4-caster's
[`Caster.printed_not_prop2`](https://github.com/formal-phylogenetics/lean4-caster/blob/304580bf8d1e49bf4ca681c05ba86ea820e3cdd1/Caster/Prop2.lean#L1416)). Theorem 1 as stated then
fails for species trees with little incomplete lineage sorting, whose gene trees are close to that
gene tree with probability close to one (an argument by continuity, not formalized). With the
product form the alternatives have expected weight `0` and the gene tree's topology a positive one
([`External.Zhang2025.f84_expected_true`](../../Aster/External/Zhang2025/Site.lean#L362), `f84_expected_alt`), which agrees with Eqs. S31 to S33: Eq. S33
gives the gap of one representative term, a quarter of the full gap, and the supplement does not
compute the alternatives' expected weights. The proof holds for the weights it computes with; the
figure and the table misstate them. The printed weights and the product form agree when
`π_A π_G (π_C² + π_T²) = π_C π_T (π_A² + π_G²)`, in particular for equal base frequencies. The paper
itself prints no weights; its claim holds for the implemented weights, which the formalization
uses. No correction was found (Section 10).

The supplement also proves its Lemma 1 (the lumping of an LM model into two letters) "using Theorem
6.3.2 in (43)": its reference 43 is Burke and Rosenblatt (1958), and the theorem is in Kemeny and
Snell, *Finite Markov Chains*, its reference 44.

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
  quartet trees it displays ([`Phylogenetics.quartetSupport`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Defs.lean#L100)). "The unrooted cladogram maximizing a
  score summed over all induced quartet trees" is a binary tree of largest score
  ([`Phylogenetics.IsWQCOptimal`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/Defs.lean#L125)).
- **"A statistically consistent score per four species".** Random weights after `k` units of data
  under which, for every quartet tree of the species tree and each alternative, the probability
  that the quartet tree outweighs the alternative tends to one ([`Aster.IsQuartetConsistent`](../../Aster/Framework/Consistency.lean#L87)). The
  units are gene trees for the ASTRAL tools and, for CASTER, sites or pairs of sites, each with a
  gene tree of its own: CASTER's model has "independent evolution of one site (or pair) per gene"
  (supplementary material, p. S5), and its use of every site of a genome is argued there without a
  formal proof.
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
  vertex partitions ([`Astral.vertices`](https://github.com/formal-phylogenetics/lean4-astral/blob/318df7cf88593066f667bf8f1f00092baa461201/Astral/Approach/Tripartitions.lean#L42)); the dynamic program runs over rooted binary trees whose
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
  of the weights summed over columns ([`Aster.casterScore`](../../Aster/Tools/Caster.lean#L125)). The weights are those of ASTER's
  implementation (`src/sequence.hpp` and `src/sequence-pair.hpp`, function `quadPos`), which are
  also those of the supplement's counting formula and proof (Eqs. S9 and S31), since the F84 weights
  that CASTER prints in Fig. 1D and in its supplementary table are not consistent (C1). "Allows any
  form of mutation rate heterogeneity" is read as CASTER's model has it: rates that vary across
  genes, and along each branch of the species tree in time, shared by the gene lineages in that
  branch at that time (supplementary material, p. S2). Branch lengths count the expected redraws of
  a base from the equilibrium frequencies, so that on one gene tree every rate heterogeneity changes
  only the lengths; the average over the coalescent needs the rates tied to the species tree. That
  is lean4-caster's model, from which CASTER's Theorem 1 is taken: a rate for each branch of the
  species tree and each height, drawn for each gene from any law of positive, locally integrable
  rates, with base frequencies and `κ` that may also vary across genes (CASTER's Remark 2).
  [`Aster.caster_tendsto_optimal`](../../Aster/Tools/Caster.lean#L141) takes one weighting `π` for all units, a special case. The two
  representations of the bases, the weights and the transition probabilities (this repository's
  and lean4-caster's) are identified in [`Aster/External/Zhang2025/Bridge.lean`](../../Aster/External/Zhang2025/Bridge.lean)
  ([`External.Zhang2025.siteWeight_eq_f84Weight`](../../Aster/External/Zhang2025/Bridge.lean#L112), `f84_eq_transition`): lengths here are lean4-caster's
  multiplied by its normalizing rate `λ` (`4/3` for JC69). A model here is a predicate on the rates
  of substitution, a model of lean4-caster a rate matrix with its frequencies; the bridge relates
  the two ([`External.Zhang2025.isTN93_iff`](../../Aster/External/Zhang2025/Bridge.lean#L395), [`External.Zhang2025.isLM_RY_of_isLM1`](../../Aster/External/Zhang2025/Bridge.lean#L520)), LM2 and LM3
  being the lumpable models of `W/S` and `M/K`.

## 7. Departures from the paper's proofs

The paper proves nothing itself, so no formal proof departs from one of its proofs. Where a claim is
attributed to a source, the formal proof follows the source when the source's argument is
available: ASTRAL's results are lean4-astral's proofs of Mirarab et al. 2014, and the results of
wASTRAL, ASTRAL-II, ASTRAL-III, ASTRAL-Pro, ASTRAL-multi and CASTER (its Theorem 1 with the average
over the coalescent, its counting formulas) are those of the repositories that formalize them; the
anomaly of Solís-Lemus, Yang, Ané 2016 is their concordance factor followed by their numbers.
CASTER's step on one gene tree (its supplementary Proposition 2) is lean4-caster's for single sites
under F84 and JC69. The formalization proves two parts of that step by its own arguments: under F84
the expected weights themselves, which the supplement does not compute, and the step for pairs of
sites, whose weights are those of ASTER's implementation, which lean4-caster does not use:

| Model | CASTER's supplement | The formalization |
| --- | --- | --- |
| F84 | computer algebra on representative patterns, Eqs. S31 to S33 ("It can be mechanically verified that (Mathematica script provided)") | the gap: lean4-caster's ([`Caster.prop2_f84`](https://github.com/formal-phylogenetics/lean4-caster/blob/304580bf8d1e49bf4ca681c05ba86ea820e3cdd1/Caster/Prop2.lean#L1328)). The expected weights: the expectation factors through the two internal nodes of the gene tree, where `φ_R` and `φ_Y` have mean zero |
| JC69 | computer algebra on representative patterns, Eqs. S22 to S30 | lean4-caster's ([`Caster.prop2_jc69`](https://github.com/formal-phylogenetics/lean4-caster/blob/304580bf8d1e49bf4ca681c05ba86ea820e3cdd1/Caster/Prop2.lean#L919)) |
| LM pairs | the two-letter chain of the lumped bases (Lemma 1, from Kemeny and Snell) and the independence of the two sites, Eqs. S36 to S46 | the same route, with the lumping proved for every strongly two-lumpable rate function, by reversibility and uniqueness for a linear differential equation |

The supplement's constants in Eqs. S30 and S33 are those of its representative patterns, a sixth
and a quarter of the full gaps; its lengths are in substitution units, `ℓ = λ l` for F84 and
`ℓ = 4 l / 3` for JC69 in the formalization's units.

## 8. What each result depends on

Generated from [`scripts/Audit.lean`](../../scripts/Audit.lean).

| Claim | Lean | Results from prior work used |
| --- | --- | --- |
| intro:quartets | [`Aster.card_quartets`](../../Aster/Framework/Objective.lean#L47) | none |
| intro:quartets, sum | [`Aster.quartetSupport_eq_sum_quartets`](../../Aster/Framework/Objective.lean#L57) | none |
| intro:consistent-sum, max | [`Aster.quartetSupport_lt_of_dominates`](../../Aster/Framework/Objective.lean#L77) | none |
| intro:consistent-sum | [`Aster.IsQuartetConsistent.tendsto_optimal`](../../Aster/Framework/Consistency.lean#L124) | none |
| intro:consistent-sum, iid | [`Aster.isQuartetConsistent_of_iid`](../../Aster/Framework/Consistency.lean#L140) | none |
| intro:consistent-sum, ASTRAL | [`Aster.astral_isQuartetConsistent`](../../Aster/Tools/AstralIV.lean#L73) | [`External.Mirarab2014.thm2_margin`](../../Aster/External/Mirarab2014/Astral.lean#L52) |
| intro:consistent-sum, CASTER | [`Aster.caster_tendsto_optimal`](../../Aster/Tools/Caster.lean#L141) | none |
| intro:consistent-sum, wASTRAL-s | [`Aster.wastral_support_isQuartetConsistent`](../../Aster/Tools/Wastral.lean#L133) | [`External.ZhangMirarab2022b.consistent_DStrict`](../../Aster/External/ZhangMirarab2022b/Consistency.lean#L76) |
| intro:consistent-sum, wASTRAL-s, search | [`Aster.wastral_consistent_support`](../../Aster/Tools/Wastral.lean#L161) | [`External.ZhangMirarab2022b.consistent_DStrict`](../../Aster/External/ZhangMirarab2022b/Consistency.lean#L76), [`External.ZhangMirarab2022b.rem1_support`](../../Aster/External/ZhangMirarab2022b/Consistency.lean#L94), [`External.ZhangMirarab2022b.rem2_support`](../../Aster/External/ZhangMirarab2022b/Consistency.lean#L114) |
| intro:consistent-sum, wASTRAL-bl | [`Aster.wastral_length_isQuartetConsistent`](../../Aster/Tools/Wastral.lean#L193) | [`External.ZhangMirarab2022b.rem1_mscNaive`](../../Aster/External/ZhangMirarab2022b/Consistency.lean#L138) |
| intro:consistent-sum, wASTRAL-bl, search | [`Aster.wastral_consistent_length`](../../Aster/Tools/Wastral.lean#L215) | [`External.ZhangMirarab2022b.rem1_mscNaive`](../../Aster/External/ZhangMirarab2022b/Consistency.lean#L138), [`External.ZhangMirarab2022b.rem2_mscNaive`](../../Aster/External/ZhangMirarab2022b/Consistency.lean#L157) |
| intro:consistent-sum, wASTRAL-bl, rates | [`Aster.wastral_length_variable_isQuartetConsistent`](../../Aster/Tools/Wastral.lean#L248) | [`External.ZhangMirarab2022b.rem1_mscVariable`](../../Aster/External/ZhangMirarab2022b/Consistency.lean#L178) |
| intro:consistent-sum, wASTRAL-bl, rates, search | [`Aster.wastral_consistent_length_variable`](../../Aster/Tools/Wastral.lean#L269) | [`External.ZhangMirarab2022b.rem1_mscVariable`](../../Aster/External/ZhangMirarab2022b/Consistency.lean#L178), [`External.ZhangMirarab2022b.rem2_mscVariable`](../../Aster/External/ZhangMirarab2022b/Consistency.lean#L197) |
| intro:consistent-sum, ASTRAL-Pro, GDL | [`Aster.astralpro_consistency_gdl`](../../Aster/Tools/AstralPro.lean#L378) | [`External.ZhangEtAl2020.thm2`](../../Aster/External/ZhangEtAl2020/Consistency.lean#L54), [`External.ZhangEtAl2020.thm2_returns`](../../Aster/External/ZhangEtAl2020/Consistency.lean#L64) |
| intro:consistent-sum, ASTRAL-Pro, MSC | [`Aster.astralpro_consistency_msc`](../../Aster/Tools/AstralPro.lean#L395) | [`External.ZhangEtAl2020.consistent_msc`](../../Aster/External/ZhangEtAl2020/Consistency.lean#L76) |
| intro:no-enumeration | [`Aster.two_mul_quartetSupport_eq_sum_nodes`](../../Aster/Tools/AstralIV.lean#L136) | none |
| intro:no-enumeration, ASTRAL | [`Aster.astral_score_from_gene_tree_nodes`](../../Aster/Tools/AstralIV.lean#L148) | [`External.Mirarab2014.supp_W`](https://github.com/formal-phylogenetics/lean4-astral-ii/blob/7862af86188b7bb9f061f5ed0caae790e7c87aed/AstralII/External/Mirarab2014/Tripartitions.lean#L82) |
| intro:no-enumeration, ASTRAL-Pro | [`Aster.astralpro_score_from_nodes`](../../Aster/Tools/AstralPro.lean#L313) | [`External.ZhangEtAl2020.lemma4`](../../Aster/External/ZhangEtAl2020/Score.lean#L82), [`External.ZhangEtAl2020.wProNode_eq`](../../Aster/External/ZhangEtAl2020/Score.lean#L91) |
| intro:no-enumeration, CASTER | [`Aster.caster_score_from_counters`](../../Aster/Tools/Caster.lean#L290) | [`External.Zhang2025.caster_eq_S7`](../../Aster/External/Zhang2025/Scoring.lean#L46), [`External.Zhang2025.caster_eq_S9`](../../Aster/External/Zhang2025/Scoring.lean#L75) |
| aster:same-strategy | [`Aster.astral_score_eq`](../../Aster/Tools/AstralIV.lean#L42) | none |
| aster:same-strategy, wASTRAL | [`Aster.wastral_score_eq`](../../Aster/Tools/Wastral.lean#L75) | none |
| aster:same-strategy, ASTRAL-IV | [`Aster.astraliv_score_eq`](../../Aster/Tools/Wastral.lean#L108) | [`External.ZhangMirarab2022b.hybrid_special`](../../Aster/External/ZhangMirarab2022b/Weights.lean#L44), [`External.ZhangMirarab2022b.score_unweighted`](../../Aster/External/ZhangMirarab2022b/Weights.lean#L57) |
| aster:same-strategy, wASTRAL's search | [`Aster.aster_search_eq`](../../Aster/Tools/Wastral.lean#L444) | [`External.ZhangMirarab2022b.hybrid_special`](../../Aster/External/ZhangMirarab2022b/Weights.lean#L44), [`External.ZhangMirarab2022b.thm4`](../../Aster/External/ZhangMirarab2022b/Search.lean#L65), [`External.ZhangMirarab2022b.thm4_weighting`](../../Aster/External/ZhangMirarab2022b/Search.lean#L79) |
| aster:placement | [`Phylogenetics.IsBinaryClusterTree.place`](https://github.com/formal-phylogenetics/lean4-phylo-astral/blob/9f4fce8967142ce568d8c8abc0f677708145a2fe/PhyloAstral/Placement.lean#L155) | none |
| aster:placement, any order | [`Aster.exists_isGreedyTree`](../../Aster/Search/Placement.lean#L112) | none |
| aster:placement, optimal | [`Aster.aster_placement_optimal`](../../Aster/Tools/Wastral.lean#L314) | [`External.ZhangMirarab2022b.thm3`](../../Aster/External/ZhangMirarab2022b/Search.lean#L51) |
| aster:placement, wASTRAL's rounds | [`Aster.aster_placement_round`](../../Aster/Tools/Wastral.lean#L404) | [`External.ZhangMirarab2022b.thm3`](../../Aster/External/ZhangMirarab2022b/Search.lean#L51) |
| aster:nni | [`Phylogenetics.IsBinaryTree.nni`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Tree/NNI.lean#L291) | none |
| aster:nni, stops | [`Aster.exists_isNNIImprovement_isNNILocalOptimum`](../../Aster/Search/NNI.lean#L77) | none |
| aster:dp | [`Aster.aster_dp`](../../Aster/Search/DP.lean#L599) | none |
| aster:dp, search | [`Aster.aster_search`](../../Aster/Search/Algorithm.lean#L88) | none |
| aster:dp, runs | [`Aster.exists_aster_run`](../../Aster/Search/Algorithm.lean#L113) | none |
| aster:dp, dominance | [`Aster.isAsterOutput_eq_of_dominates`](../../Aster/Search/Dominance.lean#L147) | none |
| aster:dp, consistent | [`Aster.IsQuartetConsistent.tendsto_aster_output`](../../Aster/Search/Dominance.lean#L179) | none |
| aster:dp, ASTRAL | [`Aster.astral_tendsto_aster_output`](../../Aster/Search/Dominance.lean#L192) | [`External.Mirarab2014.thm2_margin`](../../Aster/External/Mirarab2014/Astral.lean#L52) |
| aster:dac | [`Aster.aster_dac`](../../Aster/Tools/Wastral.lean#L513) | [`External.ZhangMirarab2022b.thm5`](../../Aster/External/ZhangMirarab2022b/Search.lean#L108), [`External.ZhangMirarab2022b.thm6`](../../Aster/External/ZhangMirarab2022b/Search.lean#L123) |
| astraliv:consistency | [`Aster.astraliv_consistency`](../../Aster/Tools/AstralIV.lean#L97) | [`External.Mirarab2014.thm2_exact`](../../Aster/External/Mirarab2014/Astral.lean#L64), [`External.Mirarab2014.thm2_default`](../../Aster/External/Mirarab2014/Astral.lean#L74) |
| astraliv:multi | [`Aster.astraliv_multi`](../../Aster/Tools/AstralIVFamily.lean#L55) | [`External.RabieeEtAl2019.multi_consistent`](../../Aster/External/RabieeEtAl2019/Consistency.lean#L48), [`External.RabieeEtAl2019.multi_consistent_default`](../../Aster/External/RabieeEtAl2019/Consistency.lean#L72) |
| astraliv:linear | [`Aster.astraliv_linear_in_genes`](../../Aster/Tools/Wastral.lean#L474) | [`External.ZhangMirarab2022b.prop4`](../../Aster/External/ZhangMirarab2022b/Search.lean#L94) |
| astraliv:linear, ASTRAL-III | [`Aster.astral3_running_time`](../../Aster/Tools/AstralIVFamily.lean#L99) | [`External.ZhangEtAl2018.X_linear`](../../Aster/External/ZhangEtAl2018/RunningTime.lean#L50), [`External.ZhangEtAl2018.D_linear`](../../Aster/External/ZhangEtAl2018/RunningTime.lean#L59), [`External.ZhangEtAl2018.thm1_default`](../../Aster/External/ZhangEtAl2018/RunningTime.lean#L85), [`External.ZhangEtAl2018.thm1_nk`](../../Aster/External/ZhangEtAl2018/RunningTime.lean#L100) |
| astraliv:linear, ASTRAL-III in k | [`Aster.astral3_running_time_k`](../../Aster/Tools/AstralIVFamily.lean#L125) | [`External.ZhangEtAl2018.X_linear`](../../Aster/External/ZhangEtAl2018/RunningTime.lean#L50), [`External.ZhangEtAl2018.D_linear`](../../Aster/External/ZhangEtAl2018/RunningTime.lean#L59), [`External.ZhangEtAl2018.thm1_enumeration`](../../Aster/External/ZhangEtAl2018/RunningTime.lean#L114) |
| sec-wastral:weights | [`Aster.wastral_weights`](../../Aster/Tools/Wastral.lean#L87) | [`External.ZhangMirarab2022b.hybrid_special`](../../Aster/External/ZhangMirarab2022b/Weights.lean#L44) |
| astralpro:score | [`Aster.sqClassesOn_disjoint`](../../Aster/Tools/AstralPro.lean#L292) | [`External.ZhangEtAl2020.prop1_unrooted`](../../Aster/External/ZhangEtAl2020/Score.lean#L61) |
| astralpro:aster | [`Aster.plScore_eq_quartetSupport`](../../Aster/Tools/AstralPro.lean#L233) | none |
| astralpro:aster, optimum | [`Aster.isMLQSTOptimal_iff_isWQCOptimal`](../../Aster/Tools/AstralPro.lean#L244) | none |
| astralpro:aster, search | [`Aster.astralpro_aster_search`](../../Aster/Tools/AstralPro.lean#L264) | none |
| astralpro:single-copy | [`Aster.astralpro_single_copy`](../../Aster/Tools/AstralPro.lean#L346) | [`External.ZhangEtAl2020.plScore_eq_score`](../../Aster/External/ZhangEtAl2020/Score.lean#L110), [`External.ZhangEtAl2020.claim2`](../../Aster/External/ZhangEtAl2020/Score.lean#L120) |
| astralpro:polytomies | [`Aster.astraliv_polytomies`](../../Aster/Tools/AstralIVFamily.lean#L188) | [`External.MirarabWarnow2015.poly_weight`](../../Aster/External/MirarabWarnow2015/Polytomies.lean#L42) |
| sec-caster:quartet-sum | [`Aster.casterScore_eq_sum_quartets`](../../Aster/Tools/Caster.lean#L130) | none |
| sec-caster:consistent, sec-caster:site | [`Aster.caster_site_consistent`](../../Aster/Tools/Caster.lean#L190) | [`External.Zhang2025.caster_theorem1_site`](../../Aster/External/Zhang2025/Theorem1.lean#L111) |
| sec-caster:pair | [`Aster.caster_pair_consistent`](../../Aster/Tools/Caster.lean#L234) | [`External.Zhang2025.caster_theorem1_pair`](../../Aster/External/Zhang2025/Theorem1.lean#L127) |
| sec-caster:pair, LM1 and TN93 | [`External.Zhang2025.exists_isLM_RY_not_isTN93`](../../Aster/External/Zhang2025/Inclusions.lean#L51) | none |
| sec-caster:general | [`External.Zhang2025.isLM_RY_of_isF84`](../../Aster/External/Zhang2025/Inclusions.lean#L76) | [`External.Zhang2025.isLM_RY_of_isTN93`](../../Aster/External/Zhang2025/Inclusions.lean#L44), [`External.Zhang2025.isTN93_of_isF84`](../../Aster/External/Zhang2025/Inclusions.lean#L70) |
| disc:central | [`Aster.central_theorem`](../../Aster/Discussion.lean#L36) | [`External.Mirarab2014.thm2_quartet`](../../Aster/External/Mirarab2014/Astral.lean#L43) |
| disc:gene-flow | [`Aster.central_theorem_fails_under_gene_flow`](../../Aster/Discussion.lean#L48) | [`External.SolisLemus2016.anomaly_displayCF`](../../Aster/External/SolisLemus2016/FourTaxa.lean#L257) |

Every declaration listed depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound). Every
claim is stated in the paper without proof, so the route check compares no route.

## 9. Not formalized

Not mathematical claims:

- the performance and empirical statements (the bird phylogeny in 2 hours, ASTRAL-III's growth
  "around quadratically in practice", the better handling of missing data and of several individuals, CASTER's speed and its mammalian analysis, WASTER's
  accuracy at low coverage) and the recommendations to users (support thresholds, which tool to
  use);
- the software's capabilities: branch lengths in substitution units through CASTLES-Pro, coalescent
  unit lengths, quartet support annotations, local posterior probabilities, super-trees, sliding
  windows, guide trees, the unpublished SISTER;
- WASTER, described only by its input ("a k-mer-based approach to identify variable sites") with no
  property of its score claimed;
- the remark that no scalable algorithm allows quartet weighting for multi-copy genes, a statement
  about the literature.

Claims that are not formalized, and why:

| Claim | Why |
| --- | --- |
| The consistency of wASTRAL's default weighting, by supports and lengths together (`sec-wastral:weights`) | a conjecture of wASTRAL (its Remark 1), with no proof to formalize (E1); the support-only and length-only weightings are proved |
| ASTRAL-Pro's consistency under a model with both duplication and loss and incomplete lineage sorting | open in ASTRAL-Pro (E1); consistency under duplication and loss, and under the multispecies coalescent for single-copy gene trees, is formalized |
| ASTRAL-Pro's score as consistent for each quartet, in the framework's sense | its consistency is formalized as ASTRAL-Pro states it, for the whole tree ([`Aster.astralpro_consistency_gdl`](../../Aster/Tools/AstralPro.lean#L378)); the form for each quartet would need lemmas that lean4-astral-pro keeps private |
| CASTER's score as consistent for each quartet, in the framework's sense | its consistency is formalized as CASTER states it, for the whole tree ([`Aster.caster_site_consistent`](../../Aster/Tools/Caster.lean#L190), [`Aster.caster_pair_consistent`](../../Aster/Tools/Caster.lean#L234)); the per-gene gap of its Proposition 1 is the framework's hypothesis ([`Aster.caster_tendsto_optimal`](../../Aster/Tools/Caster.lean#L141)), stated there for one weighting `π` |
| What ASTRAL-Pro 2 and ASTRAL-Pro 3 add beyond the claims above: the number of NNI moves, the treatment of polytomies, the reduced memory and running time (`astralpro:aster`) | not claims of ASTER: it says only that ASTRAL-Pro "has been re-implemented using the ASTER algorithm", which the bridge of its score to the quartet score covers ([`Aster.plScore_eq_quartetSupport`](../../Aster/Tools/AstralPro.lean#L233), [`Aster.astralpro_aster_search`](../../Aster/Tools/AstralPro.lean#L264)), and the gains are empirical |
| The cost of the NNI step (`astraliv:linear`) | wASTRAL's bound covers placement and the dynamic program; the NNI step comes from ASTRAL-Pro 2 (E2) |
| The parameter counts of GTR and TN93 (nine or eight, six or five, `sec-caster:pair`) | a convention (E4); the models and their inclusions are formalized, and the seven parameters of the LM models (lean4-caster), not the dimensions of the other parameter spaces |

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
  CASTER's Fig. 1D, or of its supplementary table, with the weights of ASTER's implementation (C1)
  was found; the issue version of CASTER (387(6737)) was not seen. The supplementary material read
  here is headed "Science 387, eadk9688 (2025)".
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

No formalization of ASTER or of its tools was found outside the collection of this repository. In
it, lean4-astral formalizes ASTRAL (2014), lean4-allman2011 the four-taxon probabilities of the
multispecies coalescent, and lean4-astral-ii, lean4-astral-iii, lean4-astral-multi, lean4-astral-pro,
lean4-wastral and lean4-caster the papers of ASTRAL-II, ASTRAL-III, ASTRAL-multi, ASTRAL-Pro,
wASTRAL and CASTER; this repository requires them all. Outside it, the search found no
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
  have expected weight zero under F84. Numerically the same holds under TN93 on one gene tree, which
  CASTER does not claim; but under TN93 the excess of the gene tree's
  topology over its alternatives depends on how the pendant lengths split between the two cherries,
  not only on their total, so the average over the coalescent in CASTER's proof does not carry over.
  Under F84, JC69 and the LM models that excess depends on the total only (the closed forms of
  Section 2), which is what that average uses: "the difference between expected scores of
  alternative topologies and the main topology *only* depends on the total terminal branch length
  (in substitution units) and the internal branch length" (supplementary material, proof of
  Proposition 1, p. S28). The catalogue of open questions records the question for TN93 as
  `lean4-aster.1`, and the number of sites that a consistent weighting must read under GTR as
  `lean4-aster.2`. Whether weights of single sites
  or of pairs can be consistent under GTR is open (CASTER: "We were unable to find a single-site
  weighting scheme with provable guarantees under ... (GTR)").
- **The search, quantitatively.** Under dominance every output of the ASTER search is the dominant
  tree, whatever its choices ([`Aster.isAsterOutput_eq_of_dominates`](../../Aster/Search/Dominance.lean), by the argument of wASTRAL's
  Theorem 4 for the placement step), so the search is consistent for every score consistent for
  each quartet. How many genes it needs, and what it returns when no tree dominates (an
  approximation ratio), are open.

### Simpler proofs

The paper gives no proofs. For the cited results proved here: CASTER's gene-tree step under F84 has
a short argument by the decomposition of each branch into keeping the base, redrawing it within its
class, or redrawing it from the equilibrium frequencies, under which the weights of ASTER's
implementation average to zero over two independent draws; the formal proof computes the
expectations instead. The pair weights reduce to the two-letter chain of the lumped bases, which
makes the gap a product of path factors.

### The formalization

- [`Aster/External/Zhang2025/`](../../Aster/External/Zhang2025) holds substitution models (F84, TN93, GTR, the LM models) in
  another representation than the models of lean4-phylogenetics (`Phylogenetics/Models/`), which
  lean4-caster uses; the two are bridged in [`Aster/External/Zhang2025/Bridge.lean`](../../Aster/External/Zhang2025/Bridge.lean). The bridge of
  the LM models goes one way, from lean4-caster's matrices to the predicate here; with its
  converse (every GTR model strongly lumpable for a lumping is a matrix of Eq. S1 or one of its
  exchanges) and a bridge between the pair weights of ASTER's implementation and those of fig. S2,
  the step for pairs of sites could be proved from lean4-caster's [`Caster.prop2_pair`](https://github.com/formal-phylogenetics/lean4-caster/blob/304580bf8d1e49bf4ca681c05ba86ea820e3cdd1/Caster/Prop2.lean#L2124),
  [`Caster.lemma1`](https://github.com/formal-phylogenetics/lean4-caster/blob/304580bf8d1e49bf4ca681c05ba86ea820e3cdd1/Caster/Models.lean#L284) and [`Caster.lm23_lumpable`](https://github.com/formal-phylogenetics/lean4-caster/blob/304580bf8d1e49bf4ca681c05ba86ea820e3cdd1/Caster/Models.lean#L317) for the LM models, though not for every strongly
  two-lumpable rate function, as [`Aster/External/Zhang2025/Pair.lean`](../../Aster/External/Zhang2025/Pair.lean) states it.
- The framework ([`Aster/Framework/`](../../Aster/Framework)) and the search ([`Aster/Search/`](../../Aster/Search)) concern every method that
  maximizes a summed quartet score, and belong in the hub lean4-phylo-species-tree once a second
  repository uses them.
