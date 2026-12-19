module

public import Aster.Framework.Objective
public import PhyloAstral.Placement

/-!
# Greedy sequential placement

Zhang, Nielsen, Mirarab 2025, Section "ASTER" (`aster:placement`): the ASTER search starts with
"(i) the greedy inference of a set of initial trees using the sequential placement of species into
a growing tree". Zhang and Mirarab 2022b, "Optimization Algorithm", step 1: "Starting from an empty
tree, add each species to the tree one-by-one with a random order to obtain a full tree", each
species at a place that maximizes the score (their Theorem 3: Algorithm S1 finds such a place).

A growing tree is a binary rooted tree on the species placed so far, given by its clusters
(`Phylogenetics.IsBinaryClusterTree univ Y R`: no constraint on the clusters). Its root is
arbitrary: the unrooted tree is what matters, and every edge of the unrooted tree is the edge above
some cluster (the two edges below the root are one edge of the unrooted tree).

* `PhyloAstral.place R U i` (lean4-phylo-astral): the species `i` placed on the edge above the
  cluster `U` (above the root when `U` is the whole tree), with a new node joining `U` and the leaf
  `i`; placing a new species on any edge of a binary tree gives a binary tree on one more species
  (`Phylogenetics.IsBinaryClusterTree.place`);
* `subScore w Y R`: the score of a tree on the species `Y`, the total weight of the quartet trees on
  species of `Y` that it displays; on all the species it is the score of the unrooted tree
  (`subScore_univ`);
* `IsGreedyPlacement`, `IsGreedyTree`: each species is placed where the score of the new tree is
  largest, in a given order;
* `IsGreedyTree.isBinaryClusterTree`, `exists_isGreedyTree`: sequential placement, in any order of
  all the species, can run, and produces a binary tree on all of them.
-/

@[expose] public noncomputable section

namespace Aster

open Finset Phylogenetics
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The score of a tree on some of the species -/

/-- The score of the rooted tree `R` on the species `Y`: the total weight of the quartet trees on
four species of `Y` that it displays, those with one cherry the trace of a cluster of `R`. -/
def subScore (w : QuartetTree X → ℝ) (Y : Finset X) (R : Finset (Finset X)) : ℝ :=
  ∑ s, if s.taxa ⊆ Y ∧ ∃ V ∈ R, V ∩ s.taxa ∈ s.val then w s else 0

/-- On all the species, the score of a rooted tree, or of any family of clusters, is the score of
its unrooted tree. -/
theorem subScore_univ (w : QuartetTree X → ℝ) (R : Finset (Finset X)) :
    subScore w univ R = quartetSupport w (unroot R) := by
  refine sum_congr rfl fun s _ => if_congr ?_ rfl rfl
  rw [and_iff_right (subset_univ _)]
  constructor
  · rintro ⟨V, hV, hVs⟩
    refine ⟨V, mem_unroot.2 (Or.inl ⟨hV, ?_⟩), hVs⟩
    rintro rfl
    have h := s.card_of_mem hVs
    rw [univ_inter, s.card_taxa] at h
    omega
  · rintro ⟨V, hV, hVs⟩
    rcases mem_unroot.1 hV with ⟨hV, -⟩ | ⟨hV, -⟩
    · exact ⟨V, hV, hVs⟩
    · refine ⟨Vᶜ, hV, ?_⟩
      have h : Vᶜ ∩ s.taxa = s.taxa \ (V ∩ s.taxa) := by
        ext x
        simp only [mem_inter, mem_compl, mem_sdiff]
        tauto
      rw [h]
      exact s.sdiff_mem hVs

/-! ### Greedy sequential placement -/

/-- A greedy placement of the species `i` on the tree `R` on the species `Y`: on an edge where the
score of the new tree, on `Y` and `i`, is the largest. -/
def IsGreedyPlacement (w : QuartetTree X → ℝ) (Y : Finset X) (R : Finset (Finset X)) (i : X)
    (R' : Finset (Finset X)) : Prop :=
  ∃ U ∈ R, R' = PhyloAstral.place R U i ∧
    ∀ U' ∈ R, subScore w (insert i Y) (PhyloAstral.place R U' i) ≤ subScore w (insert i Y) R'

/-- Greedy sequential placement: `IsGreedyTree w l Y R` says that placing the species of the list
`l`, from its last to its first, greedily one by one from the tree with one species, can produce the
tree `R` on the species `Y`. -/
inductive IsGreedyTree (w : QuartetTree X → ℝ) : List X → Finset X → Finset (Finset X) → Prop
  | single (x : X) : IsGreedyTree w [x] {x} {{x}}
  | step {l : List X} {Y : Finset X} {R R' : Finset (Finset X)} {i : X} (h : IsGreedyTree w l Y R)
      (hi : i ∉ Y) (hp : IsGreedyPlacement w Y R i R') : IsGreedyTree w (i :: l) (insert i Y) R'

/-- The species placed are those of the list, each once. -/
theorem IsGreedyTree.toFinset_eq {w : QuartetTree X → ℝ} {l : List X} {Y : Finset X}
    {R : Finset (Finset X)} (h : IsGreedyTree w l Y R) : l.toFinset = Y ∧ l.Nodup := by
  induction h with
  | single x => exact ⟨by simp, List.nodup_singleton x⟩
  | step _ hi _ ih =>
    obtain ⟨hl, hnd⟩ := ih
    refine ⟨by rw [List.toFinset_cons, hl], List.nodup_cons.2 ⟨fun h => hi ?_, hnd⟩⟩
    rw [← hl]
    exact List.mem_toFinset.2 h

/-- **Sequential placement produces binary trees** (`aster:placement`). -/
theorem IsGreedyTree.isBinaryClusterTree {w : QuartetTree X → ℝ} {l : List X} {Y : Finset X}
    {R : Finset (Finset X)} (h : IsGreedyTree w l Y R) : IsBinaryClusterTree univ Y R := by
  induction h with
  | single x => exact .leaf x
  | step _ hi hp ih =>
    obtain ⟨U, hU, rfl, -⟩ := hp
    exact ih.place hi hU

/-- **Sequential placement can run in any order** (`aster:placement`). For every nonempty list of
distinct species, greedy placement in its order produces a tree on its species. -/
theorem exists_isGreedyTree (w : QuartetTree X → ℝ) {l : List X} (hl : l ≠ []) (hnd : l.Nodup) :
    ∃ R, IsGreedyTree w l l.toFinset R := by
  induction l with
  | nil => exact absurd rfl hl
  | cons i l ih =>
    obtain ⟨hil, hnd⟩ := List.nodup_cons.1 hnd
    rcases eq_or_ne l [] with rfl | hl'
    · exact ⟨{{i}}, by simpa using IsGreedyTree.single (w := w) i⟩
    obtain ⟨R, hR⟩ := ih hl' hnd
    have hi : i ∉ l.toFinset := fun h => hil (List.mem_toFinset.1 h)
    obtain ⟨U, hU, hmax⟩ := R.exists_max_image
      (fun U => subScore w (insert i l.toFinset) (PhyloAstral.place R U i))
      ⟨_, hR.isBinaryClusterTree.self_mem⟩
    rw [List.toFinset_cons]
    exact ⟨_, .step hR hi ⟨U, hU, rfl, hmax⟩⟩

/-- A greedy tree on all the species is a binary unrooted tree. -/
theorem IsGreedyTree.isBinaryTree_unroot {w : QuartetTree X → ℝ} {l : List X}
    {R : Finset (Finset X)} (h : IsGreedyTree w l univ R) : IsBinaryTree (unroot R) :=
  h.isBinaryClusterTree.isBinaryTree_unroot

end Aster
