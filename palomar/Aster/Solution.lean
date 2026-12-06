module

public import Aster.Bridge
public import Aster.Tools.AstralIV

/-! # ASTER (Zhang, Nielsen, Mirarab 2025): the proofs of the statements of record

Restates each theorem of `Aster.Challenge` word for word, in the namespace `AsterChallenge`, and
proves it from the library, through the agreement of the Challenge's definitions with those of the
library (`Aster.Bridge`). It is the entry point of the library. The compared theorem `score_self` is
`Aster.astral_score_self`, on ASTRAL's score (`Aster.astral_score_eq`).
-/

@[expose] public noncomputable section

namespace AsterChallenge

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- **The quartets** (`intro:quartets`): there are `C(n, 4)` sets of four species. -/
theorem card_quartets :
    #(univ.filter fun q : Finset X => #q = 4) = (Fintype.card X).choose 4 := by
  exact Aster.card_quartets

/-- A binary tree displays exactly one quartet tree on each set of four species (`intro:quartets`),
so that its score is a sum of `C(n, 4)` terms. -/
theorem existsUnique_displays {T : Finset (Finset X)} (hT : IsBinaryTree T) {q : Finset X}
    (hq : #q = 4) : ∃! s : QuartetTree X, s.taxa = q ∧ Displays T s := by
  obtain ⟨s, ⟨hs, hd⟩, hu⟩ :=
    Phylogenetics.IsBinaryTree.existsUnique_displays ((isBinaryTree_iff T).1 hT) hq
  refine ⟨s, ⟨(taxa_eq s).trans (Phylogenetics.mem_treesOn.1 hs), (displays_iff T s).2 hd⟩,
    fun r ⟨hr, hdr⟩ => hu r ⟨Phylogenetics.mem_treesOn.2 ((taxa_eq r).symm.trans hr),
      (displays_iff T r).1 hdr⟩⟩

/-- **The unique optimum** (`intro:consistent-sum`). If every quartet tree of the binary tree `S`
has a larger weight than both alternatives, `S` has a larger score than every other binary
tree. -/
theorem quartetSupport_lt_of_dominates {w : QuartetTree X → ℝ} {S T : Finset (Finset X)}
    (hS : IsBinaryTree S) (hm : Dominates w S) (hT : IsBinaryTree T) (hne : T ≠ S) :
    quartetSupport w T < quartetSupport w S := by
  rw [quartetSupport_eq, quartetSupport_eq]
  exact Aster.quartetSupport_lt_of_dominates ((isBinaryTree_iff S).1 hS) ((dominates_iff w S).1 hm)
    ((isBinaryTree_iff T).1 hT) hne

/-- **A score consistent for each quartet, summed over all quartets, is consistent**
(`intro:consistent-sum`). With probability tending to one, the binary species tree `S` is the only
binary tree of largest score. -/
theorem tendsto_optimal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → QuartetTree X → ℝ} {S : Finset (Finset X)} (hS : IsBinaryTree S)
    (h : IsQuartetConsistent P W S) :
    Tendsto (fun k => P {ω | ∀ T, IsWQCOptimal (W k ω) T ↔ T = S}) atTop (𝓝 1) := by
  simp only [isWQCOptimal_iff]
  exact ((isQuartetConsistent_iff P W S).1 h).tendsto_optimal ((isBinaryTree_iff S).1 hS)

/-- **Expected dominance per unit gives a score consistent for each quartet**
(`intro:consistent-sum`). Weights summed over independent, identically distributed, integrable
units, under which each quartet tree of `S` has a strictly larger expected weight than its
alternatives. -/
theorem isQuartetConsistent_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (x : ℕ → Ω → QuartetTree X → ℝ) (hmeas : ∀ j, Measurable (x j))
    (hint : ∀ q, Integrable (fun ω => x 0 ω q) P)
    (hindep : Pairwise fun i j => IndepFun (x i) (x j) P)
    (hident : ∀ j, IdentDistrib (x j) (x 0) P P) {S : Finset (Finset X)}
    (hgap : ∀ s, Displays S s → ∀ r ∈ s.alternatives,
      ∫ ω, x 0 ω r ∂P < ∫ ω, x 0 ω s ∂P) :
    IsQuartetConsistent P (fun k ω q => ∑ j ∈ range k, x j ω q) S := by
  refine (isQuartetConsistent_iff P _ S).2
    (Aster.isQuartetConsistent_of_iid x hmeas hint hindep hident fun s hs r hr => ?_)
  exact hgap s ((displays_iff S s).2 hs) r ((alternatives_eq s).symm ▸ hr)

/-- **What the ASTER search returns** (`aster:dp`, with `aster:placement` and `aster:nni`). An output
of the search is a binary tree drawing its tripartitions from its initial trees, of largest score
among such trees, and so at least as good as each initial tree. -/
theorem aster_search {w : QuartetTree X → ℝ} {T : Finset (Finset X)} (h : IsAsterOutput w T) :
    ∃ (r : ℕ) (𝒮 : Fin r → Finset (Finset X)), 0 < r ∧ (∀ i, IsInitialTree w (𝒮 i)) ∧
      IsTripOptimal w (initialTripartitions 𝒮) T ∧
      ∀ i, quartetSupport w (𝒮 i) ≤ quartetSupport w T := by
  obtain ⟨r, 𝒮, hr, hinit, hopt, hle⟩ := ((isAsterOutput_iff w T).1 h).spec
  refine ⟨r, 𝒮, hr, fun i => (isInitialTree_iff w (𝒮 i)).2 (hinit i), ?_, fun i => ?_⟩
  · rw [isTripOptimal_iff, initialTripartitions_eq]
    exact hopt
  · rw [quartetSupport_eq, quartetSupport_eq]
    exact hle i

/-- **Initial trees from any order of the species** (`aster:placement`, `aster:nni`): greedy
placement in that order, then improving moves until none improves. -/
theorem exists_isInitialTree {w : QuartetTree X → ℝ} {l : List X} (hnd : l.Nodup)
    (hl : l.toFinset = univ) [Nonempty X] :
    ∃ T, IsInitialTree w T ∧ IsNNILocalOptimum w T := by
  obtain ⟨T, hT, hloc⟩ := Aster.exists_isInitialTree (w := w) hnd hl
  exact ⟨T, (isInitialTree_iff w T).2 hT, (isNNILocalOptimum_iff w T).2 hloc⟩

/-- **The search can run**, for every number `r ≥ 1` of initial trees. -/
theorem exists_isAsterOutput (w : QuartetTree X → ℝ) [Nonempty X] {r : ℕ} (hr : 0 < r) :
    ∃ T, IsAsterOutput w T := by
  obtain ⟨T, hT⟩ := Aster.exists_isAsterOutput w hr
  exact ⟨T, (isAsterOutput_iff w T).2 hT⟩

/-- **The search returns a dominant tree that it meets**: if the quartet trees of the binary tree
`S` dominate and one of the initial trees is `S`, the dynamic program returns `S`. -/
theorem eq_of_dominates_of_initial {w : QuartetTree X → ℝ} {S : Finset (Finset X)}
    (hS : IsBinaryTree S) (hm : Dominates w S) {r : ℕ} {𝒮 : Fin r → Finset (Finset X)} (i : Fin r)
    (hi : 𝒮 i = S) {R : Finset (Finset X)}
    (hR : IsTripTraceback w (initialTripartitions 𝒮) univ R) : unroot R = S := by
  rw [isTripTraceback_iff, initialTripartitions_eq] at hR
  rw [unroot_eq]
  exact Aster.IsAsterOutput.eq_of_dominates_of_initial ((isBinaryTree_iff S).1 hS)
    ((dominates_iff w S).1 hm) i hi hR

/-- **Compared theorem.** On `k` copies of one binary gene tree, that tree has ASTRAL score
`k · C(n, 4)`: it displays the quartet tree of each gene tree on each quartet. -/
theorem score_self {T : Finset (Finset X)} (hT : IsBinaryTree T) (k : ℕ) :
    quartetSupport (geneWeight fun _ : Fin k => T) T = k * (Fintype.card X).choose 4 := by
  rw [quartetSupport_eq, geneWeight_eq, ← Aster.astral_score_eq]
  exact Aster.astral_score_self ((isBinaryTree_iff T).1 hT) k

end AsterChallenge
