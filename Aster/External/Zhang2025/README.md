# Zhang, Nielsen, Mirarab 2025 (CASTER)

C. Zhang, R. Nielsen, S. Mirarab, *CASTER: Direct species tree inference from whole-genome
alignments*, Science 387 (2025) eadk9688,
[doi:10.1126/science.adk9688](https://doi.org/10.1126/science.adk9688), read in its First Release
version (23 January 2025), with its supplementary material (headed "Science 387, eadk9688 (2025)"):
the LM models (Eqs. S1, S2), the weight table (p. S5), the counting formulas (Eqs. S9, S10), and the
proof of Theorem 1, by Proposition 1 (the average over the coalescent) and Proposition 2 (one gene
tree). The weights are also those of the authors' implementation in ASTER
(<https://github.com/chaoszhang/ASTER>, `src/sequence.hpp`, `src/sequence-pair.hpp`).

CASTER is formalized in lean4-caster (namespace `Caster`), which this repository requires. The step
on one gene tree (Proposition 2) and the inclusions between the models are proved here, in
[`Site.lean`](Site.lean), [`Pair.lean`](Pair.lean) and [`Models.lean`](Models.lean); lean4-caster
proves the same claims in its own terms, and [`Bridge.lean`](Bridge.lean) relates the two
formalizations of CASTER-site. Theorem 1, Proposition 1, the counting formulas and the parameters
of the LM models are restated from lean4-caster, in its definitions, and proved from its theorems.

## What ASTER says of CASTER

ASTER, Section "CASTER": "Like ASTRAL, CASTER is a score summed over all quartets; however, the
score for each quartet is a sum over all sites instead of a sum over all input gene trees. Its main
innovation is defining a way to weight site patterns for each quartet to enable a statistically
consistent estimator. ... The CASTER-site method uses site patterns, assumes the F84 model, and
allows any form of mutation rate heterogeneity across the alignment. CASTER-pair models patterns
across pairs of sites but assumes one of three 6-parameter 'lumpable' sub-models of GTR (one is a
generalization of TN93). While CASTER-pair allows a more general model ...".

CASTER, Theorem 1: "Maximizing W(S, M) given in Eq. 1 creates a statistically consistent
estimator for the topology of the true species tree under JC69, F84, LM models using the associated
site pattern weights defined in Fig. 1, C and D, and fig. S2A." Its proof, as the main text sums it
up: "for a quartet, the expected weight of the topology matching S is greater than the alternatives
in expectation for every gene. Without deep coalescence, the gene tree topology matches S and site
patterns have a higher expected weight for S than the alternatives. With deep coalescence, the
expected scores of all three topologies are the same."

## The statements

| Lean | Statement | Argument |
| --- | --- | --- |
| [`Site.lean`](Site.lean): `f84_expected_true`, `f84_expected_alt`, `f84_expected_lt` | on one gene tree `ab\|cd` under F84, the expected weight of `ab\|cd` is `8 π_A π_G π_C π_T Π_R Π_Y e^{-(1+κ)(ℓ_a+ℓ_b+ℓ_c+ℓ_d)}(1 - e^{-ℓ_e})` and those of the alternatives are `0` | direct computation, factoring the expectation through the two cherries; the supplement's Proposition 2 verifies the gap by computer algebra (Eqs. S31 to S33); lean4-caster proves the gap as [`Caster.prop2_f84`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Prop2.lean#L1330) |
| `jc69_expected_gap` | under JC69 (Fig. 1C) the alternatives have equal expected weights, exceeded by that of `ab\|cd` by `(3/4) e^{-(ℓ_a+ℓ_b+ℓ_c+ℓ_d)}(1 - e^{-ℓ_e})` | from F84, through the three lumpings of the bases; the supplement verifies it by computer algebra (Eqs. S22 to S30); lean4-caster: [`Caster.prop2_jc69`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Prop2.lean#L921) |
| `printed_not_consistent` | with the weights of Fig. 1D and of the supplementary table as printed, an alternative can have the larger expected weight, under F81 and without incomplete lineage sorting | explicit parameters, exact arithmetic; lean4-caster: [`Caster.printed_not_prop2`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Prop2.lean#L1418) |
| [`Pair.lean`](Pair.lean): `pair_expected_true`, `pair_expected_alt`, `pair_expected_lt`, `isLumpedChain`, `IsLM.lumpedRates`, `lumpPattern_eq`, `pair_expected_LM` | for two independent sites under an LM model, the lumped letters at the leaves follow a two-letter chain on the gene tree, and the expected weight of `ab\|cd` is `8p²q² e^{-r(ℓ_a+ℓ_b+ℓ_c+ℓ_d)}`, of the alternatives `8p²q² e^{-r(ℓ_a+ℓ_b+ℓ_c+ℓ_d+2ℓ_e)}` | the supplement's route (Eqs. S36 to S46): the independence of the two sites and the two-state chain, whose lumping the supplement takes from Kemeny and Snell and which is proved here by uniqueness for a linear differential equation; lean4-caster proves the lumping from Kemeny and Snell ([`Caster.lemma1`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Models.lean#L284), [`Caster.lm23_lumpable`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Models.lean#L317)) and the gap for the weights of fig. S2 ([`Caster.prop2_pair`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Prop2.lean#L2125)) |
| [`Models.lean`](Models.lean): `isLM_RY_of_isTN93`, `exists_isLM_RY_not_isTN93`, `isTN93_of_isF84`, `isLM_RY_of_isF84`, `isLM_of_isF81`, `isLM_of_isK81`, `isF84_of_isJC69` | TN93 is strictly inside LM1, F84 inside TN93, F81 and K81 inside the three LM models, JC69 inside F84 | from the rate matrices; lean4-caster: [`Caster.isLM1_of_isTN93`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Models.lean#L511), [`Caster.exists_isLM1_not_isTN93`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Models.lean#L519), [`Caster.isTN93_of_isF84`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Models.lean#L562), [`Caster.isLMi_of_isF81`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Models.lean#L583), [`Caster.isLMi_of_isK81`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Models.lean#L604), [`Caster.isF84_of_isJC69`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Models.lean#L577) |
| `hasDerivAt_f84` | the F84 transition probabilities of [`Site.lean`](Site.lean) solve the forward equation of the F84 rates | differentiation |
| [`Theorem1.lean`](Theorem1.lean): `caster_prop1_site`, `caster_prop1_pair` | on a four-taxon species tree `ab\|cd` with a positive internal branch, for one gene with a CASTER-site scheme (JC69 or F84) or an LM scheme and positive, locally integrable rates on each branch, the expected weight of `ab\|cd`, averaged over the multispecies coalescent, exceeds those of `ac\|bd` and `ad\|bc`, which are equal (the supplement's Proposition 1) | lean4-caster: [`Caster.prop1_site`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Consistency.lean#L1559), [`Caster.prop1_pair`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Consistency.lean#L1576) |
| `caster_theorem1_site`, `caster_theorem1_pair` | with independent, identically distributed genes, their parameters drawn from a law that satisfies Remark 2, the probability that the unrooted species tree is the only binary tree of largest score tends to one (Theorem 1) | lean4-caster: [`Caster.theorem1_site`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Consistency.lean#L2506), [`Caster.theorem1_pair`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Consistency.lean#L2518) |
| `caster_multiSite_consistent` | the same for CASTER-site with a random number of sites per gene, independent of the gene tree and of finite mean | lean4-caster: [`Caster.theorem_multiSite`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/MultiSite.lean#L789) |
| [`Scoring.lean`](Scoring.lean): `caster_eq_S7`, `caster_eq_S8`, `caster_eq_S9`, `caster_eq_S10`, `caster_eq_S10_lm23` | twice the score of a tree is the sum of the weights of the tripartitions at its nodes (Eq. S7), and the weight of a tripartition in a column is a polynomial in the counters of its parts, for JC69, F84 and the LM models (Eqs. S8 to S10) | lean4-caster: [`Caster.eq_S7`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Scoring.lean#L236), [`Caster.eq_S8`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Scoring.lean#L370), [`Caster.eq_S9`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Scoring.lean#L406), [`Caster.eq_S10`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Scoring.lean#L507), [`Caster.eq_S10_lm23`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Scoring.lean#L526) |
| [`Parameters.lean`](Parameters.lean): `caster_lm1_params`, `caster_lm23_params` | the seven parameters of each LM model (frequencies and `α, β, γ, δ`) are determined by its rate matrix, and a common factor of `α, β, γ, δ` is a factor of the matrix | lean4-caster: [`Caster.lm1_params`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Models.lean#L381), [`Caster.lm23_params`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Models.lean#L467) |
| [`Bridge.lean`](Bridge.lean): `baseEquivNucleotide`, `siteWeight_eq_f84Weight`, `jcWeight_eq_casterJcWeight`, `f84_eq_transition`, `jc69_eq_transition`, `expectedWeight_f84_eq` | the bases here and the nucleotides of lean4-phylogenetics, which lean4-caster uses, matched by name; under this equivalence, the F84 and JC69 weights here are lean4-caster's, the transition probabilities here are those of the rate matrices of lean4-phylogenetics at the lengths divided by `λ` of Eq. S35 (by `4/3` for JC69), and so are the expected weights on one gene tree | the weights case by case; the transition probabilities as solutions of the forward equation from the identity (`hasDerivAt_f84`, [`Phylogenetics.transition_of_rate`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/Models/Substitution.lean#L115)) |

## How the Lean forms relate to the source

* Weights. The F84 weights are `φ_R(x_a, x_b) φ_Y(x_c, x_d) + φ_Y(x_a, x_b) φ_R(x_c, x_d)`: those of
  ASTER's implementation, and of the supplement's counting formula (Eq. S9) and proof (Eq. S31).
  Fig. 1D and the supplementary table (p. S5) print the weights of the columns `R₁R₂Y₁Y₁` and
  `R₁R₁Y₁Y₂` (with their mirror images) exchanged with respect to these, and with the printed
  weights the gene tree's topology does not always have the largest expected weight
  (`printed_not_consistent`). The two tables agree when `π_A π_G (π_C² + π_T²) = π_C π_T (π_A² +
  π_G²)`, for instance with equal base frequencies. lean4-caster's F84 weights (`Caster.f84Weight`,
  Eq. S31) are these (`siteWeight_eq_f84Weight`). The LM pair weights are those of ASTER's
  implementation, which differ from those of fig. S2A and of the supplementary table by terms whose
  expectation is the same for the three topologies.
* Models. The LM models are GTR models strongly two-lumpable for one of the three ways of pairing
  the bases, LM1 for purines and pyrimidines; the supplement writes LM1's rate matrix explicitly
  (Eq. S1) and obtains LM2 and LM3 "by swapping G with T" and "by swapping G with C" (p. S4). The
  Lean predicate `IsLM` is the first description; lean4-caster writes the second ([`Caster.lm1Rate`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Models.lean#L56)),
  and no bridge between the two is proved. CASTER counts the overall rate among the parameters
  (GTR nine, LM seven: "the LM1 model has 7 free parameters ..., which would reduce by one if we
  force the expected number of substitutions per site per unit branch length to 1", p. S3); ASTER
  does not (LM six). [`Parameters.lean`](Parameters.lean) states, from lean4-caster, that the
  seven parameters are determined by the rate matrix and that a common factor of `α, β, γ, δ` is a
  factor of the matrix.
* Branch lengths. A branch length is the expected number of redraws of the base from `π` along the
  branch, so that a rate varying along a branch, across branches, genes or sites changes only the
  lengths: the statements on one gene tree hold for any lengths. In lean4-caster a length is the
  expected number of substitutions, F84 being normalized by `λ` of Eq. S35: a length `ℓ` here is
  `ℓ / λ` there (`f84_eq_transition`), and `3ℓ/4` under JC69 (`jc69_eq_transition`).

## Theorem 1, from lean4-caster

CASTER's Theorem 1, with the step of its proof that averages over the multispecies coalescent
("With deep coalescence, the expected scores of all three topologies are the same", the
supplement's Proposition 1), is proved in lean4-caster and restated in
[`Theorem1.lean`](Theorem1.lean), in lean4-caster's definitions. Its model:

* the species tree is binary, with branch lengths in coalescent units, and the gene tree of each
  gene is drawn from the multispecies coalescent with coalescence times of lean4-wastral;
* each gene has a rate field, the rate on each branch of the species tree at each height, shared by
  the lineages of the gene tree in that branch at that height, positive and locally integrable
  along each branch ([`Caster.IsRateLaw`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Consistency.lean#L1597)): the rates vary across genes, across the branches of the
  species tree and along each branch in time, and the length of an edge of the gene tree in
  substitutions is the integral of the rate along its lineage;
* each gene has its base frequencies, rate matrix and weights: JC69 with the weights of Fig. 1C or
  F84 with those of Eq. S31 for CASTER-site ([`Caster.IsSiteSchemeLaw`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Consistency.lean#L1606)), LM1, LM2 or LM3 with those
  of fig. S2 for CASTER-pair ([`Caster.IsPairSchemeLaw`](https://github.com/formal-phylogenetics/lean4-caster/blob/499dccd97bc86dab3606736d5550973613bd9310/Caster/Consistency.lean#L1613)), and these may vary across genes;
* one site, or one pair of sites evolving independently, per gene; the genes are independent and
  identically distributed, their parameters drawn from one law, which is how lean4-caster reads
  Remark 2. `caster_multiSite_consistent` allows a random number of sites per gene.

Proposition 1 is `caster_prop1_site` and `caster_prop1_pair`; Theorem 1 is `caster_theorem1_site`
and `caster_theorem1_pair`. ASTER's claims follow in
[`Aster/Tools/Caster.lean`](../../Tools/Caster.lean): [`Aster.caster_site_consistent`](../../Tools/Caster.lean#L190) (`sec-caster:consistent`,
`sec-caster:site`), [`Aster.caster_pair_consistent`](../../Tools/Caster.lean#L233)
(`sec-caster:pair`), and, from the counting formulas of [`Scoring.lean`](Scoring.lean),
[`Aster.caster_score_from_counters`](../../Tools/Caster.lean#L289) (`intro:no-enumeration`).
[`Aster.caster_tendsto_optimal`](../../Tools/Caster.lean#L141) proves the passage from a positive
expected gap of one unit of data to consistency for weights given by one frequency vector.
