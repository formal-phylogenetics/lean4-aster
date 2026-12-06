module

public import Aster.Framework.Consistency
public import Aster.External.Mirarab2014.Astral

/-!
# ASTRAL-IV: ASTRAL's score in the framework of ASTER

Zhang, Nielsen, Mirarab 2025, Section "ASTRAL-IV": "ASTRAL (Mirarab et al. 2014; Mirarab and Warnow
2015; Zhang et al. 2018) is a widely used tool for estimating an unrooted species tree from a set
of unrooted single-copy gene trees ... ASTRAL was designed for statistical consistency under the
MSC model. ASTRAL-IV is a re-implementation of ASTRAL that adopts the ASTER algorithm".

ASTRAL's objective is the score of ASTER with the gene-tree counts as weights: the weight of a
quartet tree is the number of gene trees that display it (`Astral.geneWeight`).

* `astral_score_eq` (`aster:same-strategy`): ASTRAL's score is `quartetSupport` of these weights;
  `astral_score_self`: on `k` copies of one binary gene tree, that tree scores `k · C(n, 4)`;
* `astral_isQuartetConsistent` (`intro:consistent-sum`, for ASTRAL): under the multispecies
  coalescent, these weights are consistent for each quartet;
* `astral_tendsto_optimal`: so, by the framework, maximizing ASTRAL's score is a consistent
  estimator of the species tree (`Aster.IsQuartetConsistent.tendsto_optimal`), as ASTRAL's
  Theorem 2 says (`astraliv_consistency`, `astraliv:consistency`);
* `two_mul_quartetSupport_eq_sum_nodes`, `astral_score_from_gene_tree_nodes`
  (`intro:no-enumeration`): twice the score of a binary tree is the sum of the weights of the
  tripartitions at its nodes, and, for ASTRAL, each such weight is a sum over the nodes of the gene
  trees of a polynomial in the sizes of intersections: the score is computed without listing
  quartets.
-/

@[expose] public noncomputable section

namespace Aster

open Finset Phylogenetics MeasureTheory Filter Topology
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **ASTRAL's objective is a score summed over the induced quartet trees** (`aster:same-strategy`):
the weight of a quartet tree is the number of gene trees that display it. -/
theorem astral_score_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (T : Finset (Finset X)) :
    Astral.score 𝒯 T = quartetSupport (Astral.geneWeight 𝒯) T :=
  rfl

/-- The gene-tree counts after `k` genes are random variables. -/
theorem measurable_geneWeight_geneTrees {σ : SpeciesTree X} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : ℕ → Ω → Finset (Finset X)} (hG : Astral.IsMSCSample σ P G) (k : ℕ)
    (s : QuartetTree X) :
    Measurable fun ω => Astral.geneWeight (Astral.geneTrees G k ω) s := by
  have hset : ∀ i, MeasurableSet {ω | Displays (unroot (G i ω)) s} := by
    intro i
    have e : {ω | Displays (unroot (G i ω)) s} =
        ⋃ g ∈ (univ.filter fun g : Finset (Finset X) => Displays (unroot g) s), G i ⁻¹' {g} := by
      ext ω
      simp
    rw [e]
    exact Finset.measurableSet_biUnion _ fun g _ => hG.measurable i g
  have e : (fun ω => Astral.geneWeight (Astral.geneTrees G k ω) s) =
      fun ω => ∑ i ∈ range k, {ω | Displays (unroot (G i ω)) s}.indicator (fun _ => (1 : ℝ)) ω := by
    funext ω
    rw [Astral.geneWeight_geneTrees, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : Displays (unroot (G i ω)) s <;> simp [h, Set.indicator]
  rw [e]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator (hset i)

/-- **ASTRAL's score is consistent for each quartet** (`intro:consistent-sum`, for ASTRAL). Under
the multispecies coalescent on a binary species tree, each quartet tree of the species tree is, with
probability tending to one, displayed by more gene trees than either alternative
(`External.Mirarab2014.thm2_margin`, from the four-taxon theorem of Allman, Degnan, Rhodes 2011 and
Degnan 2013). -/
theorem astral_isQuartetConsistent {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : Astral.IsMSCSample σ P G) :
    IsQuartetConsistent P (fun k ω => Astral.geneWeight (Astral.geneTrees G k ω))
      (unroot σ.clusters) := by
  refine ⟨fun k s => measurable_geneWeight_geneTrees hG k s, fun s hs r hr => ?_⟩
  refine Astral.tendsto_measure_of_ae_eventually ?_
  filter_upwards [External.Mirarab2014.thm2_margin hσ hG] with ω hω
  filter_upwards [hω] with k hk
  exact hk s r hs hr

/-- **Maximizing ASTRAL's score is consistent**, by the framework (`intro:consistent-sum`): with
probability tending to one, the unrooted species tree is the only binary tree of largest score. -/
theorem astral_tendsto_optimal {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : Astral.IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | ∀ T, IsWQCOptimal (Astral.geneWeight (Astral.geneTrees G k ω)) T ↔
      T = unroot σ.clusters}) atTop (𝓝 1) :=
  (astral_isQuartetConsistent hσ hG).tendsto_optimal
    (isBinaryTree_iff.2 ⟨σ.clusters, ⟨σ.isHierarchy, hσ⟩, rfl⟩)

/-- **ASTRAL is statistically consistent under the MSC** (`astraliv:consistency`): Theorem 2 of
Mirarab et al. 2014, for ASTRAL run exactly (`External.Mirarab2014.thm2_exact`) and in default mode
(`External.Mirarab2014.thm2_default`). -/
theorem astraliv_consistency {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : Astral.IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | Astral.Returns (Astral.geneTrees G k ω) Astral.allBipartitions
      (unroot σ.clusters)}) atTop (𝓝 1) ∧
    Tendsto (fun k => P {ω | Astral.Returns (Astral.geneTrees G k ω)
      (Astral.defaultBipartitions (Astral.geneTrees G k ω)) (unroot σ.clusters)}) atTop (𝓝 1) :=
  ⟨External.Mirarab2014.thm2_exact hσ hG, External.Mirarab2014.thm2_default hσ hG⟩

/-- **The score of a tree on copies of itself.** On `k` copies of one binary gene tree `T`, the tree
`T` has ASTRAL score `k · C(n, 4)`: it displays one quartet tree on each of the `C(n, 4)` quartets,
each displayed by the `k` gene trees. -/
theorem astral_score_self {T : Finset (Finset X)} (hT : IsBinaryTree T) (k : ℕ) :
    Astral.score (fun _ : Fin k => T) T = k * (Fintype.card X).choose 4 := by
  have hw : ∀ s, Astral.geneWeight (fun _ : Fin k => T) s =
      if Displays T s then (k : ℝ) else 0 := by
    intro s
    unfold Astral.geneWeight quartetCount
    by_cases h : Displays T s <;> simp [h]
  rw [astral_score_eq, quartetSupport_eq_sum_quartets]
  have hq : ∀ q ∈ univ.filter (fun q : Finset X => #q = 4),
      (∑ s ∈ treesOn q, if Displays T s then Astral.geneWeight (fun _ : Fin k => T) s else 0) =
        (k : ℝ) := by
    intro q hq
    obtain ⟨s, ⟨hs, hds⟩, huniq⟩ := hT.existsUnique_displays (mem_filter.1 hq).2
    rw [sum_eq_single_of_mem s hs]
    · rw [ite_eq_left hds, hw, ite_eq_left hds]
    · intro r hr hrs
      exact ite_eq_right fun hdr => hrs (huniq r ⟨hr, hdr⟩)
  rw [sum_congr rfl hq, sum_const, card_quartets, nsmul_eq_mul, mul_comm]

/-! ### The score without listing quartets -/

/-- **The score from the nodes of the tree** (`intro:no-enumeration`; Zhang and Mirarab 2022b,
"Optimization Algorithm": `W(S, G) = ½ ∑_{A|B|C ∈ T_S} W(A|B|C, G)`). For any weights, twice the
score of a binary tree is the sum, over its nodes, of the weights `W(A|B|C)` of their tripartitions,
in a binary rooting `H` of the tree whose node `U` (other than the root) has children `l U`, `r U`
and tripartition `(l U | r U | S - U)`. `Phylogenetics.IsBinaryTree.exists_two_mul_quartetSupport`
(Mirarab et al. 2014, Section 2: each quartet tree "is associated to exactly two nodes"). -/
theorem two_mul_quartetSupport_eq_sum_nodes {T : Finset (Finset X)} (hT : IsBinaryTree T)
    (w : QuartetTree X → ℝ) :
    ∃ (H : Finset (Finset X)) (l r : Finset X → Finset X), IsHierarchy H ∧ unroot H = T ∧
      (∀ U ∈ H, 2 ≤ #U → l U ≠ r U ∧ childClusters H U = {l U, r U}) ∧
      2 * quartetSupport w T =
        ∑ U ∈ H.filter (fun U => 2 ≤ #U ∧ U ≠ univ), tripartitionWeight w (l U) (r U) Uᶜ :=
  hT.exists_two_mul_quartetSupport w

/-- **ASTRAL's score without listing quartets** (`intro:no-enumeration`). For binary gene trees and
a binary tree `T`, twice ASTRAL's score of `T` is the sum, over the nodes of `T` with tripartition
`N = (A₁|A₂|A₃)` and the nodes `M` of the gene trees, of `QI(N, M)`, a polynomial in the sizes of
the intersections of the parts of `N` and `M` (`External.Mirarab2014.supp_W`). -/
theorem astral_score_from_gene_tree_nodes {k : ℕ} (𝒯 : Fin k → Finset (Finset X))
    (h𝒯 : ∀ i, IsBinaryTree (𝒯 i)) {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    ∃ (H : Finset (Finset X)) (l r : Finset X → Finset X), IsHierarchy H ∧ unroot H = T ∧
      (∀ U ∈ H, 2 ≤ #U → l U ≠ r U ∧ childClusters H U = {l U, r U}) ∧
      2 * Astral.score 𝒯 T = ∑ U ∈ H.filter (fun U => 2 ≤ #U ∧ U ≠ univ),
        ∑ i, ∑ P ∈ Astral.vertices (𝒯 i), (Astral.qiNode (l U) (r U) Uᶜ P : ℝ) := by
  obtain ⟨H, l, r, hH, hHT, hlr, hsum⟩ :=
    two_mul_quartetSupport_eq_sum_nodes hT (Astral.geneWeight 𝒯)
  refine ⟨H, l, r, hH, hHT, hlr, ?_⟩
  rw [astral_score_eq, hsum]
  refine sum_congr rfl fun U hU => ?_
  obtain ⟨hUH, hU2, -⟩ := mem_filter.1 hU
  obtain ⟨hne, hch⟩ := hlr U hUH hU2
  have hl : l U ∈ childClusters H U := by rw [hch]; simp
  have hr : r U ∈ childClusters H U := by rw [hch]; simp
  obtain ⟨hlH, hlU, -⟩ := mem_childClusters.1 hl
  obtain ⟨hrH, hrU, -⟩ := mem_childClusters.1 hr
  have hlr' : Disjoint (l U) (r U) := by
    rcases hH.2.2.2 _ hlH _ hrH with h | h | h
    · exact absurd h (fun h' => (mem_childClusters.1 hl).2.2 _ hrH
        (lt_of_le_of_ne h hne) hrU)
    · exact absurd h (fun h' => (mem_childClusters.1 hr).2.2 _ hlH
        (lt_of_le_of_ne h (Ne.symm hne)) hlU)
    · exact h
  exact External.Mirarab2014.supp_W 𝒯 h𝒯 hlr' (disjoint_compl_right.mono_left hlU.subset)
    (disjoint_compl_right.mono_left hrU.subset)

end Aster
