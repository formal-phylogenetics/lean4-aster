# Zhang et al. 2018 (ASTRAL-III)

C. Zhang, M. Rabiee, E. Sayyari, S. Mirarab, *ASTRAL-III: polynomial time species tree
reconstruction from partially resolved gene trees*, BMC Bioinformatics 19(Suppl 6) (2018) 153,
[doi:10.1186/s12859-018-2129-y](https://doi.org/10.1186/s12859-018-2129-y), with its Additional
file 1.

Formalized in [lean4-astral-iii](https://github.com/formal-phylogenetics/lean4-astral-iii), which
this repository requires. Each statement of [`RunningTime.lean`](RunningTime.lean) is proved by the
theorem of lean4-astral-iii that its docstring names; the labels are those of lean4-astral-iii's
routes, prefixed with `astral-iii:`. The running time is the number of operations that ASTRAL-III
charges for each tripartition it scores ([`AstralIII.astral3Operations`](https://github.com/formal-phylogenetics/lean4-astral-iii/blob/64b5db1545fe9bb508dac85e3374bb55623073c3/AstralIII/RunningTime.lean#L578)); `D` is the sum of the
degrees of the distinct nodes of the gene trees (Eq. 2).

## The statements and how ASTER uses them

| Lean | ASTRAL-III | ASTER |
| --- | --- | --- |
| `X_linear` (`astral-iii:X:linear`) | Methods and Algorithm S1: with the defaults of the heuristics, the constraint set has at most `29344 nk` clusters ([`AstralIII.card_X_le_default`](https://github.com/formal-phylogenetics/lean4-astral-iii/blob/64b5db1545fe9bb508dac85e3374bb55623073c3/AstralIII/SearchSpace.lean#L420)) | a step of "O(k^2.73) in the worst case": the bounds of Theorem 1 with ASTRAL-III's constraint set ([`Aster.astral3_running_time`](../../Tools/AstralIVFamily.lean#L99), [`Aster.astral3_running_time_k`](../../Tools/AstralIVFamily.lean#L125)) |
| `D_linear` (`astral-iii:D:linear`) | Abstract: `D = O(nk)`, here `D ≤ 4nk` ([`AstralIII.D_le`](https://github.com/formal-phylogenetics/lean4-astral-iii/blob/64b5db1545fe9bb508dac85e3374bb55623073c3/AstralIII/Polytree.lean#L574)) | a step of "O(k^2.73) in the worst case": `D (nk)^1.726` is `O((nk)^2.726)` ([`Aster.astral3_running_time`](../../Tools/AstralIVFamily.lean#L99), [`Aster.astral3_running_time_k`](../../Tools/AstralIVFamily.lean#L125)) |
| `thm1` (`astral-iii:thm1`) | Theorem 1: at most `28 D \|X\|^1.726` operations on `n ≥ 3` species, `28 C^1.726 D (nk)^1.726` when `\|X\| ≤ C nk` ([`AstralIII.theorem1`](https://github.com/formal-phylogenetics/lean4-astral-iii/blob/64b5db1545fe9bb508dac85e3374bb55623073c3/AstralIII/RunningTime.lean#L794)) | Theorem 1 as ASTRAL-III states it, for any constraint set; ASTER's sentence uses it through `thm1_default` |
| `thm1_default` (`astral-iii:thm1`) | Theorem 1 for the constraint set that ASTRAL-III builds: `O(D (nk)^1.726)` ([`AstralIII.theorem1_astral3`](https://github.com/formal-phylogenetics/lean4-astral-iii/blob/64b5db1545fe9bb508dac85e3374bb55623073c3/AstralIII/RunningTime.lean#L842)) | "compared to super-quadratically for ASTRAL-III" ([`Aster.astral3_running_time`](../../Tools/AstralIVFamily.lean#L99)) |
| `thm1_nk` (`astral-iii:thm1:nk`) | feature 4 and Results: at most `112 C^1.726 (nk)^2.726` operations when `\|X\| ≤ C nk`, the worst case `O(k^2.726)` for fixed `n` ([`AstralIII.theorem1_nk`](https://github.com/formal-phylogenetics/lean4-astral-iii/blob/64b5db1545fe9bb508dac85e3374bb55623073c3/AstralIII/RunningTime.lean#L858)) | "O(k^2.73) in the worst case", for every `n` ([`Aster.astral3_running_time`](../../Tools/AstralIVFamily.lean#L99)) |
| `thm1_enumeration` (`astral-iii:thm1:enumeration`) | Theorem 1 with the search for the tripartitions, which its proof does not count: at most `28 D \|X\|^1.726 + 2\|X\|²` operations ([`AstralIII.theorem1_with_enumeration`](https://github.com/formal-phylogenetics/lean4-astral-iii/blob/64b5db1545fe9bb508dac85e3374bb55623073c3/AstralIII/RunningTime.lean#L929)) | "O(k^2.73) in the worst case", for the whole count ([`Aster.astral3_running_time_k`](../../Tools/AstralIVFamily.lean#L125)) |

These are upper bounds. ASTRAL-III gives no lower bound on its running time, so ASTER's
"super-quadratically" is not established by them; its "around quadratically in practice" is a
measurement.
