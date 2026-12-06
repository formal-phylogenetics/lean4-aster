module

public import Aster.Search.DP
public import Aster.Search.Placement
public import Aster.Search.NNI

/-!
# The ASTER search

Zhang, Nielsen, Mirarab 2025, Section "ASTER": "The underlying search algorithm, called ASTER
hereafter and first introduced by Zhang and Mirarab (2022b) for weighted ASTRAL, is designed to find
the unrooted cladogram maximizing a score summed over all induced quartet trees without explicitly
computing the score for each quartet. ... It is comprised of (i) the greedy inference of a set of
initial trees using the sequential placement of species into a growing tree, (ii) nearest-neighbor
interchange (NNI) moves to improve each initial tree, and (iii) dynamic programing akin to ASTRAL to
find an optimal tree drawing its tripartitions from initial trees".

The search is a specification here, for any weights `w` of the quartet trees: every choice it
makes (the order of the species, the number of rounds, which improving moves to make and when to
stop, how to break ties) is left free, and the results hold for all of them.

* `IsInitialTree w T`: `T` is obtained by greedy sequential placement of all the species, in some
  order, followed by improving NNI moves (`aster:placement`, `aster:nni`);
* `IsAsterOutput w T`: `T` is produced by the dynamic program over the tripartitions of `r ≥ 1`
  initial trees (`aster:dp`);
* `IsInitialTree.isBinaryTree`, `exists_isInitialTree`: initial trees are binary trees on all the
  species, and the search builds one from any given order of the species, improved until no move
  improves it;
* `aster_search` (`aster:dp`): the output of a run is a binary tree drawing its tripartitions from
  the run's initial trees, of largest score among such trees, and so of score at least that of each
  initial tree; `exists_aster_run`: for every number of initial trees, the search can run;
* `IsAsterOutput.eq_of_dominates_of_initial`: when the quartet trees of a binary tree `S` outweigh
  their alternatives and `S` is among the initial trees, the search returns `S`.

The divide-and-conquer strategy that ASTER adds for speed (Zhang and Mirarab 2022b, Algorithm S3,
Theorems 5 and 6) is not part of this specification.
-/

@[expose] public noncomputable section

namespace Aster

open Finset Phylogenetics
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- An initial tree of the ASTER search on the weights `w`: greedy sequential placement of all the
species, in the order of a list, followed by a chain of improving NNI moves. -/
def IsInitialTree (w : QuartetTree X → ℝ) (T : Finset (Finset X)) : Prop :=
  ∃ (l : List X) (R : Finset (Finset X)), IsGreedyTree w l univ R ∧ IsNNIImprovement w (unroot R) T

/-- An output of the ASTER search on the weights `w`: the tree that the dynamic program produces,
under some rule for breaking ties, from the tripartitions of `r ≥ 1` initial trees. -/
def IsAsterOutput (w : QuartetTree X → ℝ) (T : Finset (Finset X)) : Prop :=
  ∃ (r : ℕ) (𝒮 : Fin r → Finset (Finset X)), 0 < r ∧ (∀ i, IsInitialTree w (𝒮 i)) ∧
    ∃ R, IsTripTraceback w (initialTripartitions 𝒮) univ R ∧ T = unroot R

/-- **Initial trees are binary trees on all the species** (`aster:placement`, `aster:nni`). -/
theorem IsInitialTree.isBinaryTree {w : QuartetTree X → ℝ} {T : Finset (Finset X)}
    (h : IsInitialTree w T) : IsBinaryTree T := by
  obtain ⟨l, R, hg, himp⟩ := h
  exact himp.isBinaryTree hg.isBinaryTree_unroot

/-- **The initial trees can be built from any order of the species** (`aster:placement`,
`aster:nni`): for every list of all the species, each once, greedy placement in the order of the
list builds a tree `R`, and improving moves from `R` lead to a tree `T` that no move improves; `T`
is an initial tree. -/
theorem exists_isInitialTree {w : QuartetTree X → ℝ} {l : List X} (hnd : l.Nodup)
    (hl : l.toFinset = univ) [Nonempty X] :
    ∃ R T, IsGreedyTree w l univ R ∧ IsNNIImprovement w (unroot R) T ∧
      IsNNILocalOptimum w T := by
  have hne : l ≠ [] := by
    rintro rfl
    obtain ⟨x⟩ := ‹Nonempty X›
    have : x ∈ ([] : List X).toFinset := hl ▸ mem_univ x
    simp at this
  obtain ⟨R, hR⟩ := exists_isGreedyTree w hne hnd
  rw [hl] at hR
  obtain ⟨T, hT, hloc⟩ := exists_isNNIImprovement_isNNILocalOptimum w (unroot R)
  exact ⟨R, T, hR, hT, hloc⟩

/-- **What a run of the ASTER search returns** (`aster:dp`, with `aster:placement` and
`aster:nni`). For initial trees `𝒮 0, …, 𝒮 (r-1)`, each built by placement and improved by moves,
the tree that the dynamic program over their tripartitions produces, under any rule for breaking
ties, is a binary tree drawing its tripartitions from the initial trees, of largest score among
such trees; in particular its score is at least that of each initial tree. -/
theorem aster_search {w : QuartetTree X → ℝ} {r : ℕ} {𝒮 : Fin r → Finset (Finset X)}
    (h𝒮 : ∀ i, IsInitialTree w (𝒮 i)) {R : Finset (Finset X)}
    (hR : IsTripTraceback w (initialTripartitions 𝒮) univ R) :
    IsTripOptimal w (initialTripartitions 𝒮) (unroot R) ∧
      ∀ i, quartetSupport w (𝒮 i) ≤ quartetSupport w (unroot R) :=
  aster_dp 𝒮 (fun i => (h𝒮 i).isBinaryTree) hR

/-- **What the ASTER search returns**, for an output (`aster:dp`): a binary tree drawing its
tripartitions from the initial trees of its run, of largest score among such trees. -/
theorem IsAsterOutput.spec {w : QuartetTree X → ℝ} {T : Finset (Finset X)}
    (h : IsAsterOutput w T) :
    ∃ (r : ℕ) (𝒮 : Fin r → Finset (Finset X)), 0 < r ∧ (∀ i, IsInitialTree w (𝒮 i)) ∧
      IsTripOptimal w (initialTripartitions 𝒮) T ∧
      ∀ i, quartetSupport w (𝒮 i) ≤ quartetSupport w T := by
  obtain ⟨r, 𝒮, hr, hinit, R, hR, rfl⟩ := h
  have h := aster_search hinit hR
  exact ⟨r, 𝒮, hr, hinit, h.1, h.2⟩

theorem IsAsterOutput.isBinaryTree {w : QuartetTree X → ℝ} {T : Finset (Finset X)}
    (h : IsAsterOutput w T) : IsBinaryTree T := by
  obtain ⟨r, 𝒮, -, -, hopt, -⟩ := h.spec
  exact hopt.isBinaryTree

/-- **The search can run** (`aster:dp`): for every number `r ≥ 1` of initial trees, there are `r`
initial trees and an output of the dynamic program over their tripartitions. -/
theorem exists_aster_run (w : QuartetTree X → ℝ) [Nonempty X] {r : ℕ} (hr : 0 < r) :
    ∃ 𝒮 : Fin r → Finset (Finset X), (∀ i, IsInitialTree w (𝒮 i)) ∧
      ∃ R, IsTripTraceback w (initialTripartitions 𝒮) univ R := by
  obtain ⟨R₀, T₀, hR₀, hT₀, -⟩ := exists_isInitialTree (w := w) (univ : Finset X).nodup_toList
    (Finset.toList_toFinset _)
  have hinit : IsInitialTree w T₀ := ⟨_, R₀, hR₀, hT₀⟩
  let 𝒮 : Fin r → Finset (Finset X) := fun _ => T₀
  exact ⟨𝒮, fun _ => hinit, _, isTripTraceback_asterDP 𝒮 (fun _ => hinit.isBinaryTree) hr⟩

/-- There is an output of the search. -/
theorem exists_isAsterOutput (w : QuartetTree X → ℝ) [Nonempty X] : ∃ T, IsAsterOutput w T := by
  obtain ⟨𝒮, h𝒮, R, hR⟩ := exists_aster_run w (r := 1) one_pos
  exact ⟨_, 1, 𝒮, one_pos, h𝒮, R, hR, rfl⟩

/-- An optimum over the trees drawing their tripartitions from `𝔗` is the binary tree `S` whose
quartet trees outweigh their alternatives, as soon as `S` draws its tripartitions from `𝔗`. -/
theorem IsTripOptimal.eq_of_dominates {w : QuartetTree X → ℝ} {𝔗 : Finset (Finset (Finset X))}
    {S T : Finset (Finset X)} (hS : IsBinaryTree S) (hm : Dominates w S)
    (hsub : tripartitions S ⊆ 𝔗) (hT : IsTripOptimal w 𝔗 T) : T = S := by
  by_contra hne
  exact absurd (hT.le S hS hsub)
    (not_le.2 (quartetSupport_lt_of_dominates hS hm hT.isBinaryTree hne))

/-- **The search returns the dominant tree when it meets it.** If the quartet trees of the binary
tree `S` outweigh their alternatives and one of the initial trees of a run is `S`, the run returns
`S`. (A tree built by placement that is `S` stays `S` under the NNI moves,
`IsNNIImprovement.eq_of_isWQCOptimal`.) -/
theorem IsAsterOutput.eq_of_dominates_of_initial {w : QuartetTree X → ℝ}
    {S : Finset (Finset X)} (hS : IsBinaryTree S) (hm : Dominates w S) {r : ℕ}
    {𝒮 : Fin r → Finset (Finset X)} (i : Fin r) (hi : 𝒮 i = S) {R : Finset (Finset X)}
    (hR : IsTripTraceback w (initialTripartitions 𝒮) univ R) : unroot R = S :=
  hR.isTripOptimal.eq_of_dominates hS hm (hi ▸ tripartitions_subset_initialTripartitions 𝒮 i)

end Aster
