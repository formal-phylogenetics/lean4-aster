# Rabiee, Sayyari, Mirarab 2019 (ASTRAL-multi)

M. Rabiee, E. Sayyari, S. Mirarab, *Multi-allele species reconstruction using ASTRAL*, Molecular
Phylogenetics and Evolution 130 (2019) 286–296,
[doi:10.1016/j.ympev.2018.10.033](https://doi.org/10.1016/j.ympev.2018.10.033).

Formalized in [lean4-astral-multi](https://github.com/formal-phylogenetics/lean4-astral-multi),
which this repository requires. Each statement of [`Consistency.lean`](Consistency.lean) is proved
by the theorem of lean4-astral-multi that its docstring names ([`AstralMulti.consistency`](https://github.com/formal-phylogenetics/lean4-astral-multi/blob/974b82e688f857b5846ec261ddc2ede6ab6cb77c/AstralMulti/Consistency.lean#L494),
[`AstralMulti.consistency_default`](https://github.com/formal-phylogenetics/lean4-astral-multi/blob/974b82e688f857b5846ec261ddc2ede6ab6cb77c/AstralMulti/DefaultMode.lean#L341)); the labels are those of lean4-astral-multi's routes, prefixed
with `astral-multi:`.

## The statements and how ASTER uses them

| Lean | ASTRAL-multi | ASTER |
| --- | --- | --- |
| `multi_consistent` (`astral-multi:sec2.2:consistency`) | Section 2.2: under the multispecies coalescent on a binary species tree, with several individuals per species, ASTRAL-multi is statistically consistent, over every search space whose clusters keep each species whole and that holds the bipartitions of the species tree | "extended later by Rabiee et al. 2019 to handle multiple individuals per species ... ASTRAL was designed for statistical consistency under the MSC model" ([`Aster.astraliv_multi`](../../Tools/AstralIVFamily.lean#L55)) |
| `multi_consistent_default` (`astral-multi:sec2.4:default-consistency`) | Sections 2.2 and 2.4: the same over the search space of the default mode, built from the greedy consensus of the gene trees subsampled to one individual per species, for every choice of the subsamples and every rule for breaking ties | the same sentence, for ASTRAL-multi as it is run ([`Aster.astraliv_multi`](../../Tools/AstralIVFamily.lean#L55)) |

The species tree must be binary, and each species must have an individual (the sampling map `m` is
surjective); the gene trees are error free and independent, each with the law of the multispecies
coalescent with the individuals sampled through `m`.
