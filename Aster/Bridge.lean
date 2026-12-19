module

public import Aster.Defs
public import Aster.Framework.Consistency
public import Aster.Search.Algorithm

/-!
# The Challenge's definitions agree with those of the library

The Challenge states its theorems with the definitions of `Aster.Defs`, in the namespace
`AsterChallenge`, which import only Mathlib. The library states the paper's results with the
definitions of `Phylogenetics`, of lean4-phylo-astral, of lean4-astral and of its own modules, which
have the same text. This module proves that the two agree, so that the Solution can apply the
library's theorems to the Challenge's statements.

* Trees, quartet trees and scores: most agree by definition (`isBinaryTree_iff`, `displays_iff`,
  `quartetSupport_eq`, `geneWeight_eq`, `tripartitionWeight_eq`, ...); `isVertexPartition_iff`
  and `tripartitions_eq`, field by field.
* The framework: `dominates_iff`, `isQuartetConsistent_iff`.
* The dynamic program: `tripValue_eq`, by strong induction on the size of the cluster, and hence
  `optimalTripSplits_eq`, `isTripTraceback_iff`, `isTripOptimal_iff`.
* The search: `isGreedyTree_iff`, `isNNIQuad_iff`, `isNNIImprovement_iff`,
  `isNNILocalOptimum_iff`, and hence `isInitialTree_iff`, `isAsterOutput_iff`.
-/

@[expose] public noncomputable section

namespace AsterChallenge

open Finset MeasureTheory Filter Topology
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {Ω : Type*} [MeasurableSpace Ω]

/-! ### Trees, quartet trees and scores -/

omit [DecidableEq X] in
theorem isHierarchy_iff (H : Finset (Finset X)) : IsHierarchy H ↔ Phylogenetics.IsHierarchy H :=
  Iff.rfl

theorem childClusters_eq (H : Finset (Finset X)) (A : Finset X) :
    childClusters H A = Phylogenetics.childClusters H A := rfl

theorem unroot_eq (G : Finset (Finset X)) : unroot G = Phylogenetics.unroot G := rfl

theorem isBinaryTree_iff (T : Finset (Finset X)) : IsBinaryTree T ↔ Phylogenetics.IsBinaryTree T :=
  Iff.rfl

omit [Fintype X] in
theorem quartetTree_eq : QuartetTree X = Phylogenetics.QuartetTree X := rfl

omit [Fintype X] in
theorem taxa_eq (s : QuartetTree X) : s.taxa = Phylogenetics.QuartetTree.taxa s := rfl

theorem alternatives_eq (s : QuartetTree X) :
    s.alternatives = Phylogenetics.QuartetTree.alternatives s := rfl

omit [Fintype X] in
theorem displays_iff (T : Finset (Finset X)) (s : QuartetTree X) :
    Displays T s ↔ Phylogenetics.Displays T s := Iff.rfl

theorem quartetSupport_eq (w : QuartetTree X → ℝ) (T : Finset (Finset X)) :
    quartetSupport w T = Phylogenetics.quartetSupport w T := rfl

theorem isWQCOptimal_iff (c : QuartetTree X → ℝ) (B : Finset (Finset X)) :
    IsWQCOptimal c B ↔ Phylogenetics.IsWQCOptimal c B := Iff.rfl

omit [Fintype X] in
theorem geneWeight_eq {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) :
    geneWeight 𝒯 = Astral.geneWeight 𝒯 := rfl

theorem isVertexPartition_iff (T P : Finset (Finset X)) :
    IsVertexPartition T P ↔ Phylogenetics.IsVertexPartition T P := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩

omit [Fintype X] in
theorem isSplitBy_iff (A B C : Finset X) (s : QuartetTree X) :
    IsSplitBy A B C s ↔ Phylogenetics.IsSplitBy A B C s := Iff.rfl

omit [Fintype X] in
theorem isAnchoredAt_iff (A B C : Finset X) (s : QuartetTree X) :
    IsAnchoredAt A B C s ↔ Phylogenetics.IsAnchoredAt A B C s := Iff.rfl

theorem tripartitionWeight_eq (w : QuartetTree X → ℝ) (A B C : Finset X) :
    tripartitionWeight w A B C = Phylogenetics.tripartitionWeight w A B C := rfl

/-! ### The framework -/

theorem dominates_iff (w : QuartetTree X → ℝ) (S : Finset (Finset X)) :
    Dominates w S ↔ Aster.Dominates w S := Iff.rfl

theorem isQuartetConsistent_iff (P : Measure Ω) (W : ℕ → Ω → QuartetTree X → ℝ)
    (S : Finset (Finset X)) : IsQuartetConsistent P W S ↔ Aster.IsQuartetConsistent P W S := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2⟩

/-! ### The dynamic program -/

theorem tripartitions_eq (T : Finset (Finset X)) : tripartitions T = Aster.tripartitions T := by
  unfold tripartitions Aster.tripartitions Astral.vertices
  exact filter_congr fun P _ => isVertexPartition_iff T P

theorem nodeTripartition_eq (A B : Finset X) :
    nodeTripartition A B = Aster.nodeTripartition A B := rfl

theorem tripSplits_eq (𝔗 : Finset (Finset (Finset X))) (C : Finset X) :
    tripSplits 𝔗 C = Aster.tripSplits 𝔗 C := rfl

/-- The recursion of the Challenge is that of the library. -/
theorem tripValue_eq (w : QuartetTree X → ℝ) (𝔗 : Finset (Finset (Finset X))) (C : Finset X) :
    tripValue w 𝔗 C = Aster.tripValue w 𝔗 C := by
  induction h : #C using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    by_cases h1 : #C = 1
    · rw [tripValue, ite_eq_left h1, Aster.tripValue_of_card_eq_one w 𝔗 h1]
    · rw [tripValue, ite_eq_right h1, Aster.tripValue_of_card_ne_one w 𝔗 h1,
        ← Finset.sup_attach (Aster.tripSplits 𝔗 C) (fun A =>
          Aster.tripValue w 𝔗 A + Aster.tripValue w 𝔗 (C \ A) +
            ((Phylogenetics.tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ))]
      refine Finset.sup_congr rfl fun A _ => ?_
      rw [ih #A.1 (h ▸ Aster.card_lt_of_mem_tripSplits A.2) A.1 rfl,
        ih #(C \ A.1) (h ▸ Aster.card_sdiff_lt_of_mem_tripSplits A.2) _ rfl,
        tripartitionWeight_eq]

theorem optimalTripSplits_eq (w : QuartetTree X → ℝ) (𝔗 : Finset (Finset (Finset X)))
    (C : Finset X) : optimalTripSplits w 𝔗 C = Aster.optimalTripSplits w 𝔗 C := by
  unfold optimalTripSplits Aster.optimalTripSplits
  refine filter_congr fun A _ => ?_
  rw [tripValue_eq, tripValue_eq, tripValue_eq, tripartitionWeight_eq]

/-- Backtracking in the Challenge is backtracking in the library. -/
theorem isTripTraceback_iff (w : QuartetTree X → ℝ) (𝔗 : Finset (Finset (Finset X)))
    (C : Finset X) (R : Finset (Finset X)) :
    IsTripTraceback w 𝔗 C R ↔ Aster.IsTripTraceback w 𝔗 C R := by
  constructor
  · intro h
    induction h with
    | leaf x => exact .leaf x
    | node hA _ _ ih₁ ih₂ => exact .node (optimalTripSplits_eq w 𝔗 _ ▸ hA) ih₁ ih₂
  · intro h
    induction h with
    | leaf x => exact .leaf x
    | node hA _ _ ih₁ ih₂ => exact .node ((optimalTripSplits_eq w 𝔗 _).symm ▸ hA) ih₁ ih₂

theorem initialTripartitions_eq {r : ℕ} (𝒮 : Fin r → Finset (Finset X)) :
    initialTripartitions 𝒮 = Aster.initialTripartitions 𝒮 := by
  unfold initialTripartitions Aster.initialTripartitions
  simp only [tripartitions_eq]

theorem isTripOptimal_iff (w : QuartetTree X → ℝ) (𝔗 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : IsTripOptimal w 𝔗 T ↔ Aster.IsTripOptimal w 𝔗 T := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, tripartitions_eq T ▸ h2, fun T' hT' hsub => h3 T' hT' ?_⟩
    rwa [tripartitions_eq]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, (tripartitions_eq T).symm ▸ h2, fun T' hT' hsub => h3 T' hT' ?_⟩
    rwa [← tripartitions_eq]

/-! ### Greedy sequential placement -/

omit [Fintype X] in
theorem place_eq (R : Finset (Finset X)) (U : Finset X) (i : X) :
    place R U i = PhyloAstral.place R U i := rfl

theorem subScore_eq (w : QuartetTree X → ℝ) (Y : Finset X) (R : Finset (Finset X)) :
    subScore w Y R = Aster.subScore w Y R := rfl

theorem isGreedyPlacement_iff (w : QuartetTree X → ℝ) (Y : Finset X) (R : Finset (Finset X))
    (i : X) (R' : Finset (Finset X)) :
    IsGreedyPlacement w Y R i R' ↔ Aster.IsGreedyPlacement w Y R i R' := Iff.rfl

/-- Greedy placement in the Challenge is greedy placement in the library. -/
theorem isGreedyTree_iff (w : QuartetTree X → ℝ) (l : List X) (Y : Finset X)
    (R : Finset (Finset X)) : IsGreedyTree w l Y R ↔ Aster.IsGreedyTree w l Y R := by
  constructor
  · intro h
    induction h with
    | single x => exact .single x
    | step _ hi hp ih => exact .step ih hi hp
  · intro h
    induction h with
    | single x => exact .single x
    | step _ hi hp ih => exact .step ih hi hp

/-! ### Nearest-neighbor interchanges -/

theorem isNNIQuad_iff (T : Finset (Finset X)) (A B C D : Finset X) :
    IsNNIQuad T A B C D ↔ Phylogenetics.IsNNIQuad T A B C D := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

omit [Fintype X] in
theorem nni_eq (T : Finset (Finset X)) (A B C D : Finset X) :
    nni T A B C D = Phylogenetics.nni T A B C D := rfl

theorem isNNI_iff (T T' : Finset (Finset X)) : IsNNI T T' ↔ Phylogenetics.IsNNI T T' := by
  unfold IsNNI Phylogenetics.IsNNI
  simp only [isNNIQuad_iff, nni_eq]

theorem nniStep_iff (w : QuartetTree X → ℝ) (T T' : Finset (Finset X)) :
    NNIStep w T T' ↔ Aster.NNIStep w T T' := by
  unfold NNIStep Aster.NNIStep
  rw [isNNI_iff, quartetSupport_eq, quartetSupport_eq]

theorem isNNIImprovement_iff (w : QuartetTree X → ℝ) (T T' : Finset (Finset X)) :
    IsNNIImprovement w T T' ↔ Aster.IsNNIImprovement w T T' := by
  have h : NNIStep w = Aster.NNIStep w := by
    funext T T'
    exact propext (nniStep_iff w T T')
  unfold IsNNIImprovement Aster.IsNNIImprovement
  rw [h]

theorem isNNILocalOptimum_iff (w : QuartetTree X → ℝ) (T : Finset (Finset X)) :
    IsNNILocalOptimum w T ↔ Aster.IsNNILocalOptimum w T := by
  unfold IsNNILocalOptimum Aster.IsNNILocalOptimum
  simp only [isNNI_iff, quartetSupport_eq]

/-! ### The search -/

theorem isInitialTree_iff (w : QuartetTree X → ℝ) (T : Finset (Finset X)) :
    IsInitialTree w T ↔ Aster.IsInitialTree w T := by
  unfold IsInitialTree Aster.IsInitialTree
  simp only [isGreedyTree_iff, isNNIImprovement_iff, unroot_eq]

theorem isAsterOutput_iff (w : QuartetTree X → ℝ) (T : Finset (Finset X)) :
    IsAsterOutput w T ↔ Aster.IsAsterOutput w T := by
  unfold IsAsterOutput Aster.IsAsterOutput
  simp only [isInitialTree_iff, isTripTraceback_iff, initialTripartitions_eq, unroot_eq]

end AsterChallenge
