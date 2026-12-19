module

public import Aster.Framework.Objective
public import Phylogenetics.Tree.NNI

/-!
# Nearest-neighbor interchanges

Zhang, Nielsen, Mirarab 2025, Section "ASTER" (`aster:nni`): the ASTER search uses "(ii)
nearest-neighbor interchange (NNI) moves to improve each initial tree". Zhang and Mirarab 2022a
(ASTRAL-Pro 2), p. 4950: "On the full tree, perform up to `O(√n)` NNI moves to improve its score".

An internal edge of a binary unrooted tree has four subtrees around it, with species `A`, `B` at
one end and `C`, `D` at the other, and splits the species as `A ∪ B | C ∪ D`. A nearest-neighbor
interchange exchanges two subtrees across the edge, here `B` and `C`, so that the split becomes
`A ∪ C | B ∪ D`; the other splits are unchanged. The moves are those of `Phylogenetics.Tree.NNI`:
`Phylogenetics.IsNNIQuad T A B C D` for the four subtrees around an internal edge of `T`,
`Phylogenetics.nni T A B C D` and `Phylogenetics.IsNNI T T'` for the move and the relation of trees
one move apart, and `Phylogenetics.IsBinaryTree.nni` for a move turning a binary tree into a binary
tree.

* `NNIStep`, `IsNNIImprovement`, `IsNNILocalOptimum`: moves that raise the score, chains of them,
  and trees that no move improves;
* `IsNNIImprovement.isBinaryTree`, `IsNNIImprovement.le`: improving keeps a binary tree and never
  lowers the score;
* `wellFounded_nniStep`, `exists_isNNIImprovement_isNNILocalOptimum`: improvement always stops,
  at a tree that no move improves (there are finitely many trees, and each move raises the score).
-/

@[expose] public noncomputable section

namespace Aster

open Finset Phylogenetics
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Improvement by moves -/

/-- An improving move: one nearest-neighbor interchange that raises the score. -/
def NNIStep (w : QuartetTree X → ℝ) (T T' : Finset (Finset X)) : Prop :=
  IsNNI T T' ∧ quartetSupport w T < quartetSupport w T'

/-- `T'` is obtained from `T` by a chain of improving moves (possibly none). -/
def IsNNIImprovement (w : QuartetTree X → ℝ) : Finset (Finset X) → Finset (Finset X) → Prop :=
  Relation.ReflTransGen (NNIStep w)

/-- No move improves `T`. -/
def IsNNILocalOptimum (w : QuartetTree X → ℝ) (T : Finset (Finset X)) : Prop :=
  ∀ T', IsNNI T T' → quartetSupport w T' ≤ quartetSupport w T

theorem IsNNIImprovement.isBinaryTree {w : QuartetTree X → ℝ} {T T' : Finset (Finset X)}
    (hT : IsBinaryTree T) (h : IsNNIImprovement w T T') : IsBinaryTree T' := by
  induction h with
  | refl => exact hT
  | tail _ hstep ih => exact IsNNI.isBinaryTree ih hstep.1

/-- **Improving never lowers the score** (`aster:nni`). -/
theorem IsNNIImprovement.le {w : QuartetTree X → ℝ} {T T' : Finset (Finset X)}
    (h : IsNNIImprovement w T T') : quartetSupport w T ≤ quartetSupport w T' := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans hstep.2.le

/-- **Improvement stops** (`aster:nni`). There is no infinite chain of improving moves. -/
theorem wellFounded_nniStep (w : QuartetTree X → ℝ) :
    WellFounded fun T' T : Finset (Finset X) => NNIStep w T T' := by
  -- each step raises the score, and there are finitely many families of sides
  let r : Finset (Finset X) → Finset (Finset X) → Prop := fun T' T =>
    quartetSupport w T < quartetSupport w T'
  have : IsTrans _ r := ⟨fun _ _ _ hab hbc => hbc.trans hab⟩
  have : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  exact Subrelation.wf (fun h => h.2) (Finite.wellFounded_of_trans_of_irrefl r)

/-- From every tree, improving moves lead to a tree that no move improves. -/
theorem exists_isNNIImprovement_isNNILocalOptimum (w : QuartetTree X → ℝ) (T : Finset (Finset X)) :
    ∃ T', IsNNIImprovement w T T' ∧ IsNNILocalOptimum w T' := by
  refine (wellFounded_nniStep w).induction
    (C := fun T => ∃ T', IsNNIImprovement w T T' ∧ IsNNILocalOptimum w T') T fun T ih => ?_
  by_cases hT : IsNNILocalOptimum w T
  · exact ⟨T, Relation.ReflTransGen.refl, hT⟩
  · obtain ⟨T', hT', hlt⟩ : ∃ T', IsNNI T T' ∧ quartetSupport w T < quartetSupport w T' := by
      by_contra hne
      exact hT fun T' hT' => not_lt.1 fun hlt => hne ⟨T', hT', hlt⟩
    obtain ⟨T'', h, hopt⟩ := ih T' ⟨hT', hlt⟩
    exact ⟨T'', Relation.ReflTransGen.head ⟨hT', hlt⟩ h, hopt⟩

/-- An optimal binary tree admits no improving move, so improving it leaves it unchanged. -/
theorem IsNNIImprovement.eq_of_isWQCOptimal {w : QuartetTree X → ℝ} {S T : Finset (Finset X)}
    (hS : IsWQCOptimal w S) (h : IsNNIImprovement w S T) : T = S := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨T', hstep, -⟩
  · exact h.symm
  · exact absurd (hS.2 T' (IsNNI.isBinaryTree hS.1 hstep.1)) (not_le.2 hstep.2)

end Aster
