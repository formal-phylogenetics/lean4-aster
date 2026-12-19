# The results the paper cites

One directory per source, `Aster/External/<Source>/`, with modules `Aster.External.<Source>.…`,
declarations in the namespace `External.<Source>`, and a [`README.md`](README.md) giving the source, the
statement, and how the paper uses it. Each result is stated in its source's terms and proved. These
modules import Mathlib, [`Aster/Basic/`](../Basic) and the libraries this repository requires, never the
paper's library.

A source that another repository of the collection already formalizes is not formalized again: its
statement here is proved from that repository's theorem (lean4-phylogenetics, docs/CONVENTIONS.md,
Sections 4 and 6).

| Source | Directory | What ASTER uses | How it is proved |
| --- | --- | --- | --- |
| Mirarab et al. 2014 (ASTRAL) | [`Mirarab2014/`](Mirarab2014) | the four-taxon theorem of the multispecies coalescent, ASTRAL's consistency, the weight of a tripartition from the gene trees | from lean4-astral, and, for the weight, the statement of lean4-astral-ii, both required |
| Mirarab, Warnow 2015 (ASTRAL-II) | [`MirarabWarnow2015/`](MirarabWarnow2015) | the weight of a tripartition from gene trees with polytomies | from lean4-astral-ii, which this repository requires |
| Zhang et al. 2018 (ASTRAL-III) | [`ZhangEtAl2018/`](ZhangEtAl2018) | the running time `O(D (nk)^1.726)`, and `O((nk)^2.726)` | from lean4-astral-iii, which this repository requires |
| Rabiee, Sayyari, Mirarab 2019 (ASTRAL-multi) | [`RabieeEtAl2019/`](RabieeEtAl2019) | consistency with several individuals per species | from lean4-astral-multi, which this repository requires |
| Zhang et al. 2020 (ASTRAL-Pro) | [`ZhangEtAl2020/`](ZhangEtAl2020) | the per-locus quartet score of tagged gene trees, from the nodes; consistency under gene duplication and loss, and for single-copy gene trees under the multispecies coalescent; agreement with ASTRAL on single-copy gene trees | from lean4-astral-pro, which this repository requires |
| Zhang, Mirarab 2022b (wASTRAL) | [`ZhangMirarab2022b/`](ZhangMirarab2022b) | the weights of gene trees; the consistency of the support and length weightings; the optimal placement, the output of the search under dominance, its cost, and the divide-and-conquer | from lean4-wastral, which this repository requires |
| Solís-Lemus, Yang, Ané 2016 | [`SolisLemus2016/`](SolisLemus2016) | the most frequent quartet gene tree need not be the major tree's quartet under gene flow | here, from the network of their Fig. 1 and its concordance factors in lean4-phylo-network, which this repository requires, on the network multispecies coalescent of lean4-phylogenetics |
| Zhang, Nielsen, Mirarab 2025 (CASTER) | [`Zhang2025/`](Zhang2025) | the site-pattern weights and Theorem 1; the substitution models of CASTER-site and CASTER-pair; the counting formulas | here: the expected weights on one gene tree, the models and their inclusions; from lean4-caster, which this repository requires: Theorem 1 with the average over the multispecies coalescent, the counting formulas, the parameters of the LM models; the two representations bridged |

## ASTRAL-Pro 2

ASTER also cites ASTRAL-Pro 2 (Zhang, Mirarab 2022a), where the NNI step of its search first
appears (the report, E2) and since which ASTRAL-Pro "has been re-implemented using the ASTER
algorithm". The re-implementation is covered by ASTRAL-Pro's score being ASTER's objective
([`Aster.plScore_eq_quartetSupport`](../Tools/AstralPro.lean)); ASTER claims nothing else of ASTRAL-Pro 2, so no
result of it is stated here.
