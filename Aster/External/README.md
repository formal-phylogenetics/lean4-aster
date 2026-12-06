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
| Mirarab et al. 2014 (ASTRAL) | [`Mirarab2014/`](Mirarab2014) | the four-taxon theorem of the multispecies coalescent, ASTRAL's consistency, the weight of a tripartition from the gene trees | from lean4-astral, which this repository requires |
| Solís-Lemus, Yang, Ané 2016 | [`SolisLemus2016/`](SolisLemus2016) | the most frequent quartet gene tree need not be the major tree's quartet under gene flow | here, on the network multispecies coalescent of lean4-phylogenetics and the chain computation of lean4-phylo-network |
| Zhang, Nielsen, Mirarab 2025 (CASTER) | [`Zhang2025/`](Zhang2025) | the site-pattern weights and Theorem 1; the substitution models of CASTER-site and CASTER-pair | here: the expected weights on one gene tree, the models and their inclusions |

## Results of papers formalized in other repositories of the collection

ASTER restates results of other papers of the ASTRAL family that other repositories of the
collection formalize. They are not stated here: each will be, with that repository's definitions,
and proved from its theorem.

| Source | What ASTER says of it | Repository |
| --- | --- | --- |
| Zhang, Mirarab 2022b (wASTRAL) | the weighting of gene trees by branch lengths and supports; the consistency of the weighted scores; the ASTER search, its optimal placement (Theorem 3), its output under dominance (Theorem 4), its running time linear in `k` (Proposition 4), the divide-and-conquer (Theorems 5, 6) | lean4-wastral |
| Zhang et al. 2020 (ASTRAL-Pro), Zhang, Mirarab 2022a (ASTRAL-Pro 2) | the tagged quartet score of multi-copy gene trees, its consistency, its value on single-copy binary gene trees | lean4-astral-pro, lean4-astral-pro2 |
| Zhang et al. 2018 (ASTRAL-III) | the worst-case running time `O((nk)^2.73)`; the score of gene trees with polytomies | lean4-astral-iii |
| Rabiee, Sayyari, Mirarab 2019 (ASTRAL-multi) | consistency with several individuals per species | lean4-astral-multi |
