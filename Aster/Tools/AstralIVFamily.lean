module

public import Aster.External.RabieeEtAl2019.Consistency
public import Aster.External.ZhangEtAl2018.RunningTime
public import Aster.External.MirarabWarnow2015.Polytomies

/-!
# ASTRAL-IV: what ASTER says of ASTRAL-multi, ASTRAL-III and gene trees with polytomies

Zhang, Nielsen, Mirarab 2025, Section "ASTRAL-IV": "ASTRAL (Mirarab et al. 2014; Mirarab and Warnow
2015; Zhang et al. 2018) is a widely used tool for estimating an unrooted species tree from a set of
unrooted single-copy gene trees (extended later by Rabiee et al. 2019 to handle multiple individuals
per species). ASTRAL was designed for statistical consistency under the MSC model. ... (i) ASTRAL-IV
scales linearly with the number of genes k compared to super-quadratically for ASTRAL-III
(O(k^2.73) in the worst case and around quadratically in practice)"; Section "ASTRAL-Pro": "for
single-copy inputs with no support, while ASTRAL-Pro can be run if the input trees are fully
resolved, we recommend that users continue to use ASTRAL-IV, which can handle polytomies".

* `astraliv_multi` (`astraliv:multi`): ASTRAL with several individuals per species is statistically
  consistent under the multispecies coalescent, over any search space that respects the species and
  holds the species tree, and over the search space of its default mode
  (`External.RabieeEtAl2019.multi_consistent`, `External.RabieeEtAl2019.multi_consistent_default`);
* `astral3_running_time` (`astraliv:linear`, the part on ASTRAL-III): with its default search space,
  ASTRAL-III takes `O(D (nk)^1.726)` operations, `D ≤ 4nk`, and so `O((nk)^2.726)` operations
  (`External.ZhangEtAl2018.thm1_default`, `External.ZhangEtAl2018.D_linear`,
  `External.ZhangEtAl2018.thm1_nk`, `External.ZhangEtAl2018.X_linear`);
  `astral3_running_time_k`: for a fixed set of species, `O(k^2.73)`, the search for the
  tripartitions included (`External.ZhangEtAl2018.thm1_enumeration`). These are upper bounds; no
  lower bound shows that the running time grows faster than `k²`;
* `astraliv_polytomies` (`astralpro:polytomies`): for gene trees with polytomies, twice ASTRAL's
  score of a binary tree is the sum, over its nodes and the nodes of any degree of the gene trees,
  of `QI` of Eq. (3) of ASTRAL-II (`External.MirarabWarnow2015.poly_weight`).
-/

@[expose] public noncomputable section

namespace Aster

open Finset Phylogenetics MeasureTheory Filter Topology
open scoped Classical

/-! ### ASTRAL-multi -/

/-- **ASTRAL with several individuals per species is statistically consistent** (`astraliv:multi`:
"extended later by Rabiee et al. 2019 to handle multiple individuals per species ... ASTRAL was
designed for statistical consistency under the MSC model"). Under the multispecies coalescent on a
binary species tree `σ`, with the individuals sampled through the surjection `m`, the probability
tends to `1`, as the number `k` of genes grows, that ASTRAL-multi on the first `k` gene trees
returns a tree and that every tree it can return is the extended tree of the unrooted species tree:
for every search space that respects the species, is closed under complement and holds the lifted
bipartitions of the species tree (`External.RabieeEtAl2019.multi_consistent`), and for every search
space of the default mode, over `r ≥ 1` rounds with `n ≥ 1` subsampled trees per gene and round,
whatever the subsamples and the greedy consensus trees
(`External.RabieeEtAl2019.multi_consistent_default`). -/
theorem astraliv_multi {S : Type*} [Fintype S] [DecidableEq S] {R : Type*} [Fintype R]
    [DecidableEq R] {σ : SpeciesTree S} (hσ : σ.IsBinary) {m : R → S}
    (hm : Function.Surjective m) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset R)}
    (hG : AstralMulti.IsMultiSample σ m P G) :
    Tendsto (fun k => P {ω | ∀ 𝒞 : Finset (Finset R), (∀ A ∈ 𝒞, AstralMulti.IsSpeciesClosed m A) →
      (∀ A ∈ 𝒞, Aᶜ ∈ 𝒞) → (unroot σ.clusters).image (AstralMulti.lift m) ⊆ 𝒞 →
        (∃ U, AstralMulti.IsMultiOutput (AstralMulti.geneWeight (AstralMulti.allLeaves R k)
          (AstralMulti.geneTrees G k ω)) m 𝒞 U) ∧
        ∀ U, AstralMulti.IsMultiOutput (AstralMulti.geneWeight (AstralMulti.allLeaves R k)
          (AstralMulti.geneTrees G k ω)) m 𝒞 U →
            U = AstralMulti.extend m (unroot σ.clusters)}) atTop (𝓝 1) ∧
    ∀ {r n : ℕ}, 0 < r → 0 < n →
      Tendsto (fun k => P {ω | ∀ c : Fin k → Fin r → Fin n → S → R,
        (∀ i j t s, m (c i j t s) = s) → ∀ C : Fin k → Fin r → Finset (Finset S),
        (∀ i j, AstralMulti.IsGreedyConsensus
          (fun t => AstralMulti.subsample (c i j t) (AstralMulti.geneTrees G k ω i)) (C i j)) →
        ∀ 𝒞 : Finset (Finset R), (∀ A ∈ 𝒞, AstralMulti.IsSpeciesClosed m A) →
          (∀ A ∈ 𝒞, Aᶜ ∈ 𝒞) →
          AstralMulti.extendedSearchSpace m (Function.uncurry C ∘ finProdFinEquiv.symm) ⊆ 𝒞 →
          (∃ U, AstralMulti.IsMultiOutput (AstralMulti.geneWeight (AstralMulti.allLeaves R k)
            (AstralMulti.geneTrees G k ω)) m 𝒞 U) ∧
          ∀ U, AstralMulti.IsMultiOutput (AstralMulti.geneWeight (AstralMulti.allLeaves R k)
            (AstralMulti.geneTrees G k ω)) m 𝒞 U →
              U = AstralMulti.extend m (unroot σ.clusters)}) atTop (𝓝 1) :=
  ⟨External.RabieeEtAl2019.multi_consistent hσ hm hG,
    fun hr hn => External.RabieeEtAl2019.multi_consistent_default hσ hm hG hr hn⟩

/-! ### The running time of ASTRAL-III -/

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The running time of ASTRAL-III** (`astraliv:linear`, the part on ASTRAL-III: "compared to
super-quadratically for ASTRAL-III (O(k^2.73) in the worst case ...)"). For `k` unrooted gene trees
`𝒯` on the `n` species `X`, polytomies allowed, rooted at the species `r`, and the constraint set
that ASTRAL-III builds with the defaults of Algorithm S1, the operations of ASTRAL-III's dynamic
program over that set (the weights of its tripartitions and the recursion; building the set by the
heuristics of Algorithm S1 is not counted) are at most
`28 · 29344^1.726 · D (nk)^1.726` when `n ≥ 3` (ASTRAL-III's Theorem 1,
`External.ZhangEtAl2018.thm1_default`); the sum `D` of the degrees of the distinct nodes of the
gene trees is at most `4nk` (`External.ZhangEtAl2018.D_linear`); and so, for every `n`, the
operations are at most `112 · 29344^1.726 · (nk)^2.726` (`External.ZhangEtAl2018.thm1_nk` with
`External.ZhangEtAl2018.X_linear`). This is an upper bound on the worst case: it does not show that
the running time grows faster than `k²`, which "super-quadratically" says. -/
theorem astral3_running_time {k : ℕ} (𝒯 : Fin k → Finset (Finset X))
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) (r : X) {pick : Finset X → Fin k}
    (hpick : AstralIII.IsTreeChoice 𝒯 (fun _ => r) pick) {a : AstralIII.Additions 𝒯}
    (ha : a.IsValid 25) (hR : a.R ≤ 7) (hM : a.M ≤ 205) (hQ : a.Q ≤ 9) :
    (3 ≤ Fintype.card X → (AstralIII.astral3Operations 𝒯 r pick a.X : ℝ) ≤
      28 * (29344 : ℝ) ^ (1.726 : ℝ) * AstralIII.D 𝒯 *
        ((Fintype.card X * k : ℕ) : ℝ) ^ (1.726 : ℝ)) ∧
    AstralIII.D 𝒯 ≤ 4 * Fintype.card X * k ∧
    (AstralIII.astral3Operations 𝒯 r pick a.X : ℝ) ≤
      112 * (29344 : ℝ) ^ (1.726 : ℝ) * ((Fintype.card X * k : ℕ) : ℝ) ^ (2.726 : ℝ) := by
  refine ⟨fun hn => External.ZhangEtAl2018.thm1_default 𝒯 h𝒯 hn r hpick ha hR hM hQ,
    External.ZhangEtAl2018.D_linear 𝒯 h𝒯, ?_⟩
  -- `pick` takes values in `Fin k`, so that there is a gene tree
  have hX : (#a.X : ℝ) ≤ 29344 * Fintype.card X * k := by
    exact_mod_cast External.ZhangEtAl2018.X_linear h𝒯 (pick ∅).pos ha hR hM hQ
  exact External.ZhangEtAl2018.thm1_nk 𝒯 h𝒯 r hpick a.X hX

/-- **The running time of ASTRAL-III in `k`** (`astraliv:linear`: "O(k^2.73) in the worst case").
For a fixed set `X` of `n` species, there is a constant `c` such that, for every number `k` of
genes, all `k` unrooted gene trees on `X`, polytomies allowed, and the constraint set that
ASTRAL-III builds with the defaults of Algorithm S1, ASTRAL-III's dynamic program over that set
takes at most `c k^2.73` operations (building the set is not counted).
The count includes the search for the tripartitions, one operation for each pair `A' ⊂ A` of
clusters, which Theorem 1's proof leaves out (`External.ZhangEtAl2018.thm1_enumeration`): with
`D ≤ 4nk` and `|X| ≤ 29344 nk`, `28 D |X|^1.726 + 2|X|²` is at most
`(112 n (29344 n)^1.726 + 2 (29344 n)²) k^2.73`. -/
theorem astral3_running_time_k :
    ∃ c : ℝ, ∀ {k : ℕ} (𝒯 : Fin k → Finset (Finset X)), (∀ i, IsUnrootedTree (𝒯 i)) →
      ∀ (r : X) {pick : Finset X → Fin k}, AstralIII.IsTreeChoice 𝒯 (fun _ => r) pick →
      ∀ {a : AstralIII.Additions 𝒯}, a.IsValid 25 → a.R ≤ 7 → a.M ≤ 205 → a.Q ≤ 9 →
        ((AstralIII.astral3Operations 𝒯 r pick a.X + Astral.recursionOperations a.X : ℕ) : ℝ) ≤
          c * (k : ℝ) ^ (2.73 : ℝ) := by
  set N : ℝ := (Fintype.card X : ℝ) with hNdef
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨112 * N * (29344 * N) ^ (1.726 : ℝ) + 2 * (29344 * N) ^ 2,
    fun {k} 𝒯 h𝒯 r pick hpick a ha hR hM hQ => ?_⟩
  have h := External.ZhangEtAl2018.thm1_enumeration 𝒯 h𝒯 r hpick a.X
  -- `pick` takes values in `Fin k`, so that there is a gene tree
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (pick ∅).pos
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have hD : (AstralIII.D 𝒯 : ℝ) ≤ 4 * N * k := by
    rw [hNdef]
    exact_mod_cast External.ZhangEtAl2018.D_linear 𝒯 h𝒯
  have hX : (#a.X : ℝ) ≤ 29344 * N * k := by
    rw [hNdef]
    exact_mod_cast External.ZhangEtAl2018.X_linear h𝒯 (pick ∅).pos ha hR hM hQ
  have hx0 : (0 : ℝ) ≤ #a.X := Nat.cast_nonneg _
  have hpow : (#a.X : ℝ) ^ (1.726 : ℝ) ≤ (29344 * N) ^ (1.726 : ℝ) * (k : ℝ) ^ (1.726 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) hk0]
    exact Real.rpow_le_rpow hx0 hX (by norm_num)
  have hsq : (#a.X : ℝ) ^ 2 ≤ (29344 * N) ^ 2 * (k : ℝ) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hx0 hX 2
  have hone : (k : ℝ) * (k : ℝ) ^ (1.726 : ℝ) = (k : ℝ) ^ (2.726 : ℝ) := by
    rw [show (2.726 : ℝ) = 1 + 1.726 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
  have h2726 : (k : ℝ) ^ (2.726 : ℝ) ≤ (k : ℝ) ^ (2.73 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
  have h2 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ (2.73 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
  have hP : 0 ≤ (#a.X : ℝ) ^ (1.726 : ℝ) := Real.rpow_nonneg hx0 _
  calc ((AstralIII.astral3Operations 𝒯 r pick a.X + Astral.recursionOperations a.X : ℕ) : ℝ)
      ≤ 28 * AstralIII.D 𝒯 * (#a.X : ℝ) ^ (1.726 : ℝ) + 2 * (#a.X : ℝ) ^ 2 := h
    _ ≤ 28 * (4 * N * k) * ((29344 * N) ^ (1.726 : ℝ) * (k : ℝ) ^ (1.726 : ℝ)) +
        2 * ((29344 * N) ^ 2 * (k : ℝ) ^ 2) := by
      refine add_le_add (mul_le_mul (by linarith) hpow hP (by positivity)) (by linarith)
    _ = 112 * N * (29344 * N) ^ (1.726 : ℝ) * ((k : ℝ) * (k : ℝ) ^ (1.726 : ℝ)) +
        2 * (29344 * N) ^ 2 * (k : ℝ) ^ 2 := by ring
    _ ≤ 112 * N * (29344 * N) ^ (1.726 : ℝ) * (k : ℝ) ^ (2.73 : ℝ) +
        2 * (29344 * N) ^ 2 * (k : ℝ) ^ (2.73 : ℝ) := by
      rw [hone]
      exact add_le_add (mul_le_mul_of_nonneg_left h2726 (by positivity))
        (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = (112 * N * (29344 * N) ^ (1.726 : ℝ) + 2 * (29344 * N) ^ 2) * (k : ℝ) ^ (2.73 : ℝ) := by
      ring

/-! ### Gene trees with polytomies -/

/-- **ASTRAL-IV handles polytomies** (`astralpro:polytomies`: "we recommend that users continue to
use ASTRAL-IV, which can handle polytomies"). ASTRAL's score of a tree `T` counts, for each gene
tree, the quartet trees that `T` and the gene tree both display, and is defined for gene trees with
polytomies: a gene tree displays no quartet tree on four taxa that lie in four distinct parts of one
of its nodes. For `k` unrooted gene trees, binary or not, and a binary tree `T`, in a binary rooting
`H` of `T` whose node `U` (other than the root) has children `l U`, `r U` and tripartition
`(l U | r U | X - U)`, twice ASTRAL's score of `T` is the sum, over these nodes and over the nodes
`M` of any degree of the gene trees, of `QI((l U | r U | X - U), M)` of Eq. (3) of ASTRAL-II
(`External.MirarabWarnow2015.poly_weight`, through
`Phylogenetics.IsBinaryTree.exists_two_mul_quartetSupport`): the score is computed from the
gene trees' nodes, polytomies included, without listing quartets. -/
theorem astraliv_polytomies {k : ℕ} (𝒯 : Fin k → Finset (Finset X))
    (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i)) {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    ∃ (H : Finset (Finset X)) (l r : Finset X → Finset X), IsHierarchy H ∧ unroot H = T ∧
      (∀ U ∈ H, 2 ≤ #U → l U ≠ r U ∧ childClusters H U = {l U, r U}) ∧
      2 * Astral.score 𝒯 T = ∑ U ∈ H.filter (fun U => 2 ≤ #U ∧ U ≠ univ),
        ∑ i, ∑ P ∈ Astral.vertices (𝒯 i), (Astral.qiNode (l U) (r U) Uᶜ P : ℝ) := by
  obtain ⟨H, l, r, hH, hHT, hlr, hsum⟩ :=
    hT.exists_two_mul_quartetSupport (Astral.geneWeight 𝒯)
  refine ⟨H, l, r, hH, hHT, hlr, ?_⟩
  rw [show Astral.score 𝒯 T = quartetSupport (Astral.geneWeight 𝒯) T from rfl, hsum]
  refine sum_congr rfl fun U hU => ?_
  obtain ⟨hUH, hU2, -⟩ := mem_filter.1 hU
  obtain ⟨hne, hch⟩ := hlr U hUH hU2
  have hl : l U ∈ childClusters H U := by rw [hch]; simp
  have hr : r U ∈ childClusters H U := by rw [hch]; simp
  obtain ⟨hlH, hlU, -⟩ := mem_childClusters.1 hl
  obtain ⟨hrH, hrU, -⟩ := mem_childClusters.1 hr
  -- the children of a cluster are disjoint
  have hlr' : Disjoint (l U) (r U) := by
    rcases hH.2.2.2 _ hlH _ hrH with h | h | h
    · exact absurd h (fun _ => (mem_childClusters.1 hl).2.2 _ hrH
        (lt_of_le_of_ne h hne) hrU)
    · exact absurd h (fun _ => (mem_childClusters.1 hr).2.2 _ hlH
        (lt_of_le_of_ne h (Ne.symm hne)) hlU)
    · exact h
  exact External.MirarabWarnow2015.poly_weight 𝒯 h𝒯 hlr'
    (disjoint_compl_right.mono_left hlU.subset) (disjoint_compl_right.mono_left hrU.subset)

end Aster
