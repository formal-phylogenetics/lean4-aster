module

public import AstralIII.RunningTime

/-!
# ASTRAL-III (Zhang et al. 2018): the running time that ASTER restates

C. Zhang, M. Rabiee, E. Sayyari, S. Mirarab, *ASTRAL-III: polynomial time species tree
reconstruction from partially resolved gene trees*, BMC Bioinformatics 19(Suppl 6) (2018) 153,
Methods, with its Additional file 1. Formalized in lean4-astral-iii (namespace `AstralIII`), which
this repository requires; each statement below is proved from its theorem there.

The gene trees are `k` unrooted trees `𝒯` on the `n` species `L`, polytomies allowed. `D 𝒯`
(`AstralIII.D`, Eq. 2) is the sum of the degrees of the distinct nodes of the gene trees. The
running time is the number of operations that the paper charges
(`AstralIII.astral3Operations`): for each tripartition that the dynamic program scores over the
constraint set `X`, the operations of Lemma 2 (the polytree of the gene trees rooted at the species
`r`, with `pick` choosing for each of its clusters a gene tree that holds it) and one step of the
recursion. ASTRAL-III builds `X` from
the gene trees and the outputs of its heuristics (`AstralIII.Additions`), which Algorithm S1
constrains (`AstralIII.Additions.IsValid`).

* `X_linear` (`astral-iii:X:linear`): with the defaults of Algorithm S1, `|X| ≤ 29344 nk`;
* `D_linear` (`astral-iii:D:linear`): `D ≤ 4nk`;
* `thm1` (`astral-iii:thm1`): Theorem 1, at most `28 D |X|^1.726` operations, and at most
  `28 C^1.726 D (nk)^1.726` when `|X| ≤ C nk`;
* `thm1_default` (`astral-iii:thm1`): Theorem 1 for the constraint set of ASTRAL-III with its
  defaults, `O(D (nk)^1.726)` with an explicit constant;
* `thm1_nk` (`astral-iii:thm1:nk`): with `|X| ≤ C nk`, at most `112 C^1.726 (nk)^2.726`
  operations, the worst case `O((nk)^2.726)`;
* `thm1_enumeration` (`astral-iii:thm1:enumeration`): with the search for the tripartitions, which
  Theorem 1's proof does not count, at most `28 D |X|^1.726 + 2|X|²` operations.
-/

@[expose] public noncomputable section

namespace External.ZhangEtAl2018

open Finset Phylogenetics
open scoped Classical

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- **`|X| = O(nk)` with the defaults** (`astral-iii:X:linear`, Zhang et al. 2018, Methods, "New
search space: `|X| = O(nk)`", and Additional file 1, Algorithm S1). For `k ≥ 1` unrooted gene trees
on `n` species and any outputs of ASTRAL-III's heuristics that meet the guarantees of Algorithm S1
with its defaults (at most seven consensus trees, at most `205` linear resolutions of each polytomy,
at most nine rounds of caterpillar resolutions, `c = 25`), the constraint set has at most
`29344 nk` clusters. `AstralIII.card_X_le_default`. -/
theorem X_linear {k : ℕ} {𝒯 : Fin k → Finset (Finset L)}
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (hk : 1 ≤ k) {a : AstralIII.Additions 𝒯}
    (ha : a.IsValid 25) (hR : a.R ≤ 7) (hM : a.M ≤ 205) (hQ : a.Q ≤ 9) :
    #a.X ≤ 29344 * Fintype.card L * k :=
  AstralIII.card_X_le_default h𝒯 hk ha hR hM hQ

/-- **`D = O(nk)`** (`astral-iii:D:linear`, Zhang et al. 2018, Abstract: "`D = O(nk)` is the sum of
degrees of all unique nodes in input trees"). For `k` unrooted gene trees on `n` species, the sum
`D` of the degrees of their distinct nodes is at most `4nk`. `AstralIII.D_le`. -/
theorem D_linear {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) :
    AstralIII.D 𝒯 ≤ 4 * Fintype.card L * k :=
  AstralIII.D_le 𝒯 h𝒯

/-- **Theorem 1 of ASTRAL-III** (`astral-iii:thm1`, Zhang et al. 2018, Theorem 1: "The running time
of ASTRAL-III grows as `O(D(nk)^{1.726})` for both binary and multifurcating gene trees"). For `k`
unrooted gene trees on `n ≥ 3` species, rooted at the species `r`, and any constraint set `X`,
ASTRAL-III takes at most `28 D |X|^1.726` operations; when `|X| ≤ C nk`, at most
`28 C^1.726 D (nk)^1.726`. `AstralIII.theorem1`. -/
theorem thm1 {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (hn : 3 ≤ Fintype.card L) (r : L)
    {pick : Finset L → Fin k} (hpick : AstralIII.IsTreeChoice 𝒯 (fun _ => r) pick)
    (X : Finset (Finset L)) :
    (AstralIII.astral3Operations 𝒯 r pick X : ℝ) ≤
        28 * AstralIII.D 𝒯 * (#X : ℝ) ^ (1.726 : ℝ) ∧
      ∀ C : ℝ, (#X : ℝ) ≤ C * Fintype.card L * k →
        (AstralIII.astral3Operations 𝒯 r pick X : ℝ) ≤
          28 * C ^ (1.726 : ℝ) * AstralIII.D 𝒯 * ((Fintype.card L * k : ℕ) : ℝ) ^ (1.726 : ℝ) :=
  AstralIII.theorem1 𝒯 h𝒯 hn r hpick X

/-- **Theorem 1 for the constraint set of ASTRAL-III** (`astral-iii:thm1`, Zhang et al. 2018,
Theorem 1, with `|X| = O(nk)`). For `k` unrooted gene trees on `n ≥ 3` species, rooted at the
species `r`, and the constraint set that ASTRAL-III builds with the defaults of Algorithm S1,
ASTRAL-III takes at most `28 · 29344^1.726 · D (nk)^1.726` operations: `O(D (nk)^1.726)`.
`AstralIII.theorem1_astral3`. -/
theorem thm1_default {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (hn : 3 ≤ Fintype.card L) (r : L)
    {pick : Finset L → Fin k} (hpick : AstralIII.IsTreeChoice 𝒯 (fun _ => r) pick)
    {a : AstralIII.Additions 𝒯} (ha : a.IsValid 25) (hR : a.R ≤ 7) (hM : a.M ≤ 205)
    (hQ : a.Q ≤ 9) :
    (AstralIII.astral3Operations 𝒯 r pick a.X : ℝ) ≤
      28 * (29344 : ℝ) ^ (1.726 : ℝ) * AstralIII.D 𝒯 *
        ((Fintype.card L * k : ℕ) : ℝ) ^ (1.726 : ℝ) :=
  AstralIII.theorem1_astral3 𝒯 h𝒯 hn r hpick ha hR hM hQ

/-- **Theorem 1 in `n` and `k`** (`astral-iii:thm1:nk`, Zhang et al. 2018, feature 4: "reduces the
overall running time from `O((nk)^{2.726})` to `O(D(nk)^{1.726})`", and Results: "the theoretical
worst case, which is `O(k^{2.726})`"). For `k` unrooted gene trees on `n` species, rooted at the
species `r`, and a constraint set with `|X| ≤ C nk`, ASTRAL-III takes at most
`112 C^1.726 (nk)^2.726` operations. `AstralIII.theorem1_nk`. -/
theorem thm1_nk {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (r : L) {pick : Finset L → Fin k}
    (hpick : AstralIII.IsTreeChoice 𝒯 (fun _ => r) pick) (X : Finset (Finset L)) {C : ℝ}
    (hXC : (#X : ℝ) ≤ C * Fintype.card L * k) :
    (AstralIII.astral3Operations 𝒯 r pick X : ℝ) ≤
      112 * C ^ (1.726 : ℝ) * ((Fintype.card L * k : ℕ) : ℝ) ^ (2.726 : ℝ) :=
  AstralIII.theorem1_nk 𝒯 h𝒯 r hpick X hXC

/-- **Theorem 1, with the search for the tripartitions** (`astral-iii:thm1:enumeration`, Zhang et
al. 2018, Theorem 1). The recursion also finds, for each cluster `A` of `X` or `A = L`, the clusters
`A' ⊂ A` of `X`: one operation for each such pair (`Astral.recursionOperations`), which Theorem 1's
proof does not count. For `k` unrooted gene trees on `n` species, rooted at the species `r`, and any
constraint set `X`, the two together take at most `28 D |X|^1.726 + 2|X|²` operations.
`AstralIII.theorem1_with_enumeration`. -/
theorem thm1_enumeration {k : ℕ} (𝒯 : Fin k → Finset (Finset L))
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (r : L) {pick : Finset L → Fin k}
    (hpick : AstralIII.IsTreeChoice 𝒯 (fun _ => r) pick) (X : Finset (Finset L)) :
    ((AstralIII.astral3Operations 𝒯 r pick X + Astral.recursionOperations X : ℕ) : ℝ) ≤
      28 * AstralIII.D 𝒯 * (#X : ℝ) ^ (1.726 : ℝ) + 2 * (#X : ℝ) ^ 2 :=
  AstralIII.theorem1_with_enumeration 𝒯 h𝒯 r hpick X

end External.ZhangEtAl2018
