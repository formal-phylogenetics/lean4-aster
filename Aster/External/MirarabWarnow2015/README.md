# Mirarab, Warnow 2015 (ASTRAL-II)

S. Mirarab, T. Warnow, *ASTRAL-II: coalescent-based species tree estimation with many hundreds of
taxa and thousands of genes*, Bioinformatics 31(12) (2015) i44–i52,
[doi:10.1093/bioinformatics/btv234](https://doi.org/10.1093/bioinformatics/btv234).

Formalized in [lean4-astral-ii](https://github.com/formal-phylogenetics/lean4-astral-ii), which
this repository requires. The statement of [`Polytomies.lean`](Polytomies.lean) is proved by the
theorem of lean4-astral-ii that its docstring names ([`AstralII.poly_intact`](https://github.com/formal-phylogenetics/lean4-astral-ii/blob/10eca4625a4c4c28f84a8f6da6b554419e978312/AstralII/Method/Polytomies.lean#L506)); the label is that of
lean4-astral-ii's routes, prefixed with `astral-ii:`. lean4-astral-iii, which this repository
requires too, states the same result as [`External.MirarabWarnow2015.weight_formula`](https://github.com/formal-phylogenetics/lean4-astral-iii/blob/64b5db1545fe9bb508dac85e3374bb55623073c3/AstralIII/External/MirarabWarnow2015/WeightFormula.lean#L32).

## The statement and how ASTER uses it

| Lean | ASTRAL-II | ASTER |
| --- | --- | --- |
| `poly_weight` (`astral-ii:poly:intact`) | Section 3.3 and Eq. (3): "all the algorithmic assumptions of ASTRAL remain intact, as long as for each degree `d` node in an input gene tree, we treat it as a collection of `C(d, 3)` tripartitions"; for unrooted gene trees, binary or not, the weight of a tripartition, the number of quartet trees of the gene trees associated with it, is the sum of `QI` of Eq. (3) over the nodes of the gene trees | "we recommend that users continue to use ASTRAL-IV, which can handle polytomies": ASTRAL's score of a binary tree, for gene trees with polytomies, from the nodes of the gene trees ([`Aster.astraliv_polytomies`](../../Tools/AstralIVFamily.lean#L188)) |
