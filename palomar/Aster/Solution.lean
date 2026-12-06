module

public import Aster.Bridge
public import Aster.Tools.AstralIV
public import Aster.Search.Dominance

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

/-- **What a run of the ASTER search returns** (`aster:dp`, with `aster:placement` and `aster:nni`).
For initial trees `𝒮 0, …, 𝒮 (r-1)`, each built by placement and improved by moves, the tree that
the dynamic program over their tripartitions produces, under any rule for breaking ties, is a binary
tree drawing its tripartitions from the initial trees, of largest score among such trees, and so at
least as good as each initial tree. -/
theorem aster_search {w : QuartetTree X → ℝ} {r : ℕ} {𝒮 : Fin r → Finset (Finset X)}
    (h𝒮 : ∀ i, IsInitialTree w (𝒮 i)) {R : Finset (Finset X)}
    (hR : IsTripTraceback w (initialTripartitions 𝒮) univ R) :
    IsTripOptimal w (initialTripartitions 𝒮) (unroot R) ∧
      ∀ i, quartetSupport w (𝒮 i) ≤ quartetSupport w (unroot R) := by
  have h := Aster.aster_search (w := w) (fun i => (isInitialTree_iff w (𝒮 i)).1 (h𝒮 i))
    ((isTripTraceback_iff w _ univ R).1 (by rwa [initialTripartitions_eq] at hR))
  refine ⟨?_, fun i => ?_⟩
  · rw [isTripOptimal_iff, initialTripartitions_eq]
    exact h.1
  · rw [quartetSupport_eq, quartetSupport_eq]
    exact h.2 i

/-- **Initial trees from any order of the species** (`aster:placement`, `aster:nni`): for every list
of all the species, each once, greedy placement in the order of the list builds a tree `R`, and
improving moves from `R` lead to a tree `T` that no move improves. -/
theorem exists_isInitialTree {w : QuartetTree X → ℝ} {l : List X} (hnd : l.Nodup)
    (hl : l.toFinset = univ) [Nonempty X] :
    ∃ R T, IsGreedyTree w l univ R ∧ IsNNIImprovement w (unroot R) T ∧
      IsNNILocalOptimum w T := by
  obtain ⟨R, T, hR, hT, hloc⟩ := Aster.exists_isInitialTree (w := w) hnd hl
  exact ⟨R, T, (isGreedyTree_iff w l univ R).2 hR, (isNNIImprovement_iff w _ T).2 hT,
    (isNNILocalOptimum_iff w T).2 hloc⟩

/-- **The search can run** (`aster:dp`): for every number `r ≥ 1` of initial trees, there are `r`
initial trees and an output of the dynamic program over their tripartitions. -/
theorem exists_aster_run (w : QuartetTree X → ℝ) [Nonempty X] {r : ℕ} (hr : 0 < r) :
    ∃ 𝒮 : Fin r → Finset (Finset X), (∀ i, IsInitialTree w (𝒮 i)) ∧
      ∃ R, IsTripTraceback w (initialTripartitions 𝒮) univ R := by
  obtain ⟨𝒮, h𝒮, R, hR⟩ := Aster.exists_aster_run w hr
  refine ⟨𝒮, fun i => (isInitialTree_iff w (𝒮 i)).2 (h𝒮 i), R, ?_⟩
  rw [initialTripartitions_eq]
  exact (isTripTraceback_iff w _ univ R).2 hR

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

/-- **Under dominance the search returns the dominant tree** (`aster:dp`). If the quartet trees of
the binary tree `S` dominate, every output of the ASTER search, whatever its choices (the orders of
placement, the moves, the number of initial trees, the ties of the dynamic program), is `S`. -/
theorem isAsterOutput_eq_of_dominates {w : QuartetTree X → ℝ} {S : Finset (Finset X)}
    (hS : IsBinaryTree S) (hm : Dominates w S) {T : Finset (Finset X)} (hT : IsAsterOutput w T) :
    T = S :=
  Aster.isAsterOutput_eq_of_dominates ((isBinaryTree_iff S).1 hS) ((dominates_iff w S).1 hm)
    ((isAsterOutput_iff w T).1 hT)

/-- **The ASTER search is consistent for a score consistent for each quartet**
(`intro:consistent-sum`, `aster:dp`). With probability tending to one, the binary species tree `S`
is an output of the search on the weights after `k` units, and the only one. -/
theorem tendsto_aster_output {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → QuartetTree X → ℝ} {S : Finset (Finset X)}
    (hS : IsBinaryTree S) (h : IsQuartetConsistent P W S) :
    Tendsto (fun k => P {ω | ∀ T, IsAsterOutput (W k ω) T ↔ T = S}) atTop (𝓝 1) := by
  simp only [isAsterOutput_iff]
  exact Aster.IsQuartetConsistent.tendsto_aster_output ((isBinaryTree_iff S).1 hS)
    ((isQuartetConsistent_iff P W S).1 h)

/-- **Compared theorem.** On `k` copies of one binary gene tree, that tree has ASTRAL score
`k · C(n, 4)`: it displays the quartet tree of each gene tree on each quartet. -/
theorem score_self {T : Finset (Finset X)} (hT : IsBinaryTree T) (k : ℕ) :
    quartetSupport (geneWeight fun _ : Fin k => T) T = k * (Fintype.card X).choose 4 := by
  rw [quartetSupport_eq, geneWeight_eq, ← Aster.astral_score_eq]
  exact Aster.astral_score_self ((isBinaryTree_iff T).1 hT) k

end AsterChallenge
