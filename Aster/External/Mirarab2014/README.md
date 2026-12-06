# Mirarab et al. 2014 (ASTRAL)

S. Mirarab, R. Reaz, Md. S. Bayzid, T. Zimmermann, M. S. Swenson, T. Warnow, *ASTRAL:
genome-scale coalescent-based species tree estimation*, Bioinformatics 30(17) (2014) i541–i548,
[doi:10.1093/bioinformatics/btu462](https://doi.org/10.1093/bioinformatics/btu462).

Formalized in [lean4-astral](https://github.com/formal-phylogenetics/lean4-astral), which this
repository requires. Each statement of [`Astral.lean`](Astral.lean) is proved by the theorem of
lean4-astral that its docstring names; the labels are those of lean4-astral's routes, prefixed
with `astral:`.

## The statements and how ASTER uses them

| Lean | ASTRAL | ASTER |
| --- | --- | --- |
| `thm2_quartet` | proof of Theorem 2: under the multispecies coalescent each quartet tree of the species tree is strictly more probable than its alternatives (Degnan 2013, from the four-taxon probabilities of Allman, Degnan, Rhodes 2011) | the "theoretical advantages (Allman et al. 2011)" of the introduction, and "the central theorem underpinning all of them, matching of the quartet species tree and the most frequent quartet gene tree" of the Discussion |
| `thm2_margin` | proof of Theorem 2: each quartet topology of the species tree will "appear with greater frequency" | ASTRAL's score is consistent for each quartet ([`Aster.astral_isQuartetConsistent`](../../Tools/AstralIV.lean#L73)) |
| `thm2_exact`, `thm2_default` | Theorem 2: ASTRAL, exact or in default mode, is statistically consistent | "ASTRAL was designed for statistical consistency under the MSC model" |
| `supp_W` | Supplement, Section 1: the weight of a tripartition from the nodes of the gene trees | the sum over quartets is computed "without ever listing or enumerating all quartets" |

The identity that twice the score of a binary tree is the sum of the weights of the tripartitions
at its nodes (each displayed quartet tree is associated with exactly two nodes, Mirarab et al.
2014, Section 2) is in lean4-phylogenetics
([`Phylogenetics.IsBinaryTree.exists_two_mul_quartetSupport`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/3fcabfd7d191990dda268b0b3968d945b65eb59a/Phylogenetics/Tree/AstralDP.lean#L529)) and is used from there.
