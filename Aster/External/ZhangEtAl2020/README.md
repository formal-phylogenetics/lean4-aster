# Zhang et al. 2020 (ASTRAL-Pro)

C. Zhang, C. Scornavacca, E. K. Molloy, S. Mirarab, *ASTRAL-Pro: Quartet-Based Species-Tree
Inference despite Paralogy*, Mol. Biol. Evol. 37(11) (2020) 3292–3307,
[doi:10.1093/molbev/msaa139](https://doi.org/10.1093/molbev/msaa139), with its Supplementary
Material and the corrigendum of 2021.

Formalized in [lean4-astral-pro](https://github.com/formal-phylogenetics/lean4-astral-pro), which
this repository requires. Each statement of [`Score.lean`](Score.lean) and
[`Consistency.lean`](Consistency.lean) is proved by the theorem of lean4-astral-pro that its
docstring names; the labels are those of lean4-astral-pro's routes, prefixed with `astral-pro:`.
A gene tree is rooted, binary and tagged: each internal node is a speciation or a duplication. Its
speciation-driven quartets (SQs) are the quartets of genes on four species in which the least
common ancestor of any three genes is a speciation; two SQs are equivalent when they have the same
species and the same anchor LCA. The per-locus quartet score of a species tree
([`AstralPro.plScore`](https://github.com/formal-phylogenetics/lean4-astral-pro/blob/c7814b0ea75baff1a16383f144a3fee56c8353f4/AstralPro/Score/Defs.lean#L155)) counts, in each gene tree, the classes of SQs whose tree on species matches
it.

## The statements and how ASTER uses them

| Lean | ASTRAL-Pro | ASTER |
| --- | --- | --- |
| `prop1` (`astral-pro:prop1`), `prop1_unrooted` (`astral-pro:prop1:unrooted`) | Proposition 1, with the corrigendum: equivalent SQs have the same tree on species, rooted and unrooted ([`AstralPro.GeneTree.prop1`](https://github.com/formal-phylogenetics/lean4-astral-pro/blob/c7814b0ea75baff1a16383f144a3fee56c8353f4/AstralPro/Score/Quartets.lean#L1022), [`AstralPro.GeneTree.geneSides_eq_of_equivalent`](https://github.com/formal-phylogenetics/lean4-astral-pro/blob/c7814b0ea75baff1a16383f144a3fee56c8353f4/AstralPro/Score/Quartets.lean#L1040)) | ASTRAL-Pro "avoids double-counting multiple quartets that originated from the same speciation event, followed by subsequent duplications": each class of SQs adds one to the weight of a single quartet tree ([`Aster.sqClassesOn_disjoint`](../../Tools/AstralPro.lean#L292), `astralpro:score`) |
| `lemma2` (`astral-pro:lemma2`) | Lemma 2, formula (3): at a speciation node `w`, the classes of SQs mapped from left to a tripartition `P` number `QI_pro(P, M_w)` ([`AstralPro.GeneTree.lemma2`](https://github.com/formal-phylogenetics/lean4-astral-pro/blob/c7814b0ea75baff1a16383f144a3fee56c8353f4/AstralPro/Score/Lemma2.lean#L1201)) | the weights of the nodes of a tree are computed from the nodes of the gene trees, "without ever listing or enumerating all quartets" |
| `lemma4` (`astral-pro:lemma4`), `wProNode_eq` (`astral-pro:lemma4`) | Lemma 4: the per-locus quartet score of a binary tree is the sum of the weights `w_pro` of its nodes ([`AstralPro.lemma4`](https://github.com/formal-phylogenetics/lean4-astral-pro/blob/c7814b0ea75baff1a16383f144a3fee56c8353f4/AstralPro/Score/Lemmas.lean#L749), [`AstralPro.wProNode_eq`](https://github.com/formal-phylogenetics/lean4-astral-pro/blob/c7814b0ea75baff1a16383f144a3fee56c8353f4/AstralPro/Score/Lemmas.lean#L730)) | ASTRAL-Pro's score from the speciation nodes of the gene trees ([`Aster.astralpro_score_from_nodes`](../../Tools/AstralPro.lean#L313), `astralpro:score`, `intro:no-enumeration`) |
| `thm1` (`astral-pro:thm1`) | Theorem 1: with all bipartitions, ASTRAL's dynamic program with `w_pro` solves the MLQST problem ([`AstralPro.theorem1`](https://github.com/formal-phylogenetics/lean4-astral-pro/blob/c7814b0ea75baff1a16383f144a3fee56c8353f4/AstralPro/Algorithm/Theorem1.lean#L206)) | the search of ASTRAL-Pro before ASTRAL-Pro2; ASTRAL-Pro2 and later run the ASTER search on the same objective ([`Aster.astralpro_aster_search`](../../Tools/AstralPro.lean#L264), `astralpro:aster`) |
| `plScore_eq_score` (`astral-pro:sc:reduce`), `claim2` (`astral-pro:claim2`) | "Statistical Consistency" and Claim 2: with only speciations and every species present, the per-locus quartet score is ASTRAL's quartet score, and ASTRAL-Pro and ASTRAL return the same trees ([`AstralPro.plScore_eq_score`](https://github.com/formal-phylogenetics/lean4-astral-pro/blob/c7814b0ea75baff1a16383f144a3fee56c8353f4/AstralPro/Algorithm/Claim2.lean#L355), [`AstralPro.claim2`](https://github.com/formal-phylogenetics/lean4-astral-pro/blob/c7814b0ea75baff1a16383f144a3fee56c8353f4/AstralPro/Algorithm/Claim2.lean#L414)) | "for single-copy inputs ... ASTRAL-Pro can be run if the input trees are fully resolved, we recommend that users continue to use ASTRAL-IV" ([`Aster.astralpro_single_copy`](../../Tools/AstralPro.lean#L346), `astralpro:single-copy`) |
| `prop3` (`astral-pro:prop3`), `thm2` (`astral-pro:thm2`), `thm2_returns` (`astral-pro:thm2:returns`) | Proposition 3 and Theorem 2: under the model of gene duplication and loss (GDL), which has no incomplete lineage sorting, every SQ has the topology of the species tree, and ASTRAL-Pro is statistically consistent ([`AstralPro.GDLModel.prop3`](https://github.com/formal-phylogenetics/lean4-astral-pro/blob/c7814b0ea75baff1a16383f144a3fee56c8353f4/AstralPro/GDL/Prop3.lean#L1266), [`AstralPro.theorem2`](https://github.com/formal-phylogenetics/lean4-astral-pro/blob/c7814b0ea75baff1a16383f144a3fee56c8353f4/AstralPro/GDL/Theorem2.lean#L327), [`AstralPro.theorem2_returns`](https://github.com/formal-phylogenetics/lean4-astral-pro/blob/c7814b0ea75baff1a16383f144a3fee56c8353f4/AstralPro/GDL/Theorem2.lean#L338)) | what is proved of ASTRAL-Pro where ASTER says that every tool optimizes "a score that is proved to be statistically consistent under the multi-species coalescent" ([`Aster.astralpro_consistency_gdl`](../../Tools/AstralPro.lean#L378), `intro:consistent-sum`) |
| `consistent_msc` (`astral-pro:sc:msc`) | "Statistical Consistency": under the multispecies coalescent, for single-copy gene trees, on which it is ASTRAL, ASTRAL-Pro is statistically consistent ([`AstralPro.consistent_msc`](https://github.com/formal-phylogenetics/lean4-astral-pro/blob/c7814b0ea75baff1a16383f144a3fee56c8353f4/AstralPro/Consistency/MSC.lean#L98)) | the only consistency under the multispecies coalescent proved for ASTRAL-Pro ([`Aster.astralpro_consistency_msc`](../../Tools/AstralPro.lean#L395), `intro:consistent-sum`) |

ASTER's statement that ASTRAL-Pro runs the ASTER search (`astralpro:aster`) needs ASTRAL-Pro's
objective to be a score of ASTER, a sum of weights over the quartet trees that a tree displays.
This is proved in [`Aster/Tools/AstralPro.lean`](../../Tools/AstralPro.lean) from the definitions
of lean4-astral-pro: for any gene trees and every binary tree `T`, the per-locus quartet score of
`T` is `quartetSupport (astralProWeight 𝒢) T`, where the weight of a quartet tree `s` of species
is the number of classes of SQs, over the gene trees, whose tree on species is `s`
([`Aster.plScore_eq_quartetSupport`](../../Tools/AstralPro.lean#L233)). The MLQST problem is then
the problem of weighted quartet consensus for these weights
([`Aster.isMLQSTOptimal_iff_isWQCOptimal`](../../Tools/AstralPro.lean#L244)).
