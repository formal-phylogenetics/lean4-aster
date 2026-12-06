module

public import Astral.Approach.Theorem1

/-!
# The objective of the ASTER tools: a score summed over all induced quartet trees

Zhang, Nielsen, Mirarab 2025, introduction: methods "operate by defining a statistically consistent
score per four species (a quartet) and finding the species tree with the maximum score summed over
all the `(n 4)` quartets", and Section "ASTER": the search "is designed to find the unrooted
cladogram maximizing a score summed over all induced quartet trees".

Each tool of ASTER gives each quartet tree `q` a weight `w q`, computed from its input (gene trees,
sites of an alignment, ...), and scores an unrooted tree `T` by the sum of `w q` over the quartet
trees `q` that `T` induces: `Phylogenetics.quartetSupport w T`. The problem is to find a binary tree
of largest score, `Phylogenetics.IsWQCOptimal w T` (weighted quartet consensus).

* `card_quartets` (`intro:quartets`): there are `C(n, 4)` sets of four species;
* `IsBinaryTree.existsUnique_displays`, `quartetSupport_eq_sum_quartets`: a binary tree induces
  exactly one quartet tree on each, so that its score is a sum of `C(n, 4)` terms, one per quartet;
* `Dominates`, `quartetSupport_lt_of_dominates`: when every quartet tree of a binary tree `S` has a
  larger weight than both alternatives on its four species, `S` has a larger score than every other
  binary tree. This is the argument of Mirarab et al. 2014, Theorem 2 (`Astral.score_lt_of_margin`,
  for the gene-tree counts), for any weights.

Trees are given by the sides of their splits, as in `Phylogenetics` (`Phylogenetics.IsBinaryTree`).
-/

@[expose] public noncomputable section

namespace Aster

open Finset Phylogenetics
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The quartets -/

omit [DecidableEq X] in
/-- **The quartets** (`intro:quartets`). There are `C(n, 4)` sets of four species. -/
theorem card_quartets :
    #(univ.filter fun q : Finset X => #q = 4) = (Fintype.card X).choose 4 := by
  have h := card_powersetCard 4 (univ : Finset X)
  rw [card_univ] at h
  rw [← h, powersetCard_eq_filter, powerset_univ]

/-- A binary tree displays exactly one quartet tree on each set of four species. -/
theorem _root_.Phylogenetics.IsBinaryTree.existsUnique_displays {T : Finset (Finset X)}
    (hT : IsBinaryTree T) {q : Finset X} (hq : #q = 4) :
    ∃! s, s ∈ treesOn q ∧ Displays T s := by
  obtain ⟨s, hs, hds⟩ := hT.exists_displays hq
  refine ⟨s, ⟨hs, hds⟩, fun r ⟨hr, hdr⟩ => ?_⟩
  exact hT.isUnrootedTree.displays_unique hdr hds
    ((mem_treesOn.1 hr).trans (mem_treesOn.1 hs).symm)

/-- **The score is a sum over the `C(n, 4)` quartets** (`intro:quartets`): the sum, over the sets
`q` of four species, of the weights of the quartet trees on `q` that `T` displays. For a binary tree
there is exactly one on each `q` (`IsBinaryTree.existsUnique_displays`), the quartet tree `T|q` that
`T` induces, so that the score is the sum of `w (T|q)` over the quartets `q`. -/
theorem quartetSupport_eq_sum_quartets (w : QuartetTree X → ℝ) (T : Finset (Finset X)) :
    quartetSupport w T = ∑ q ∈ univ.filter (fun q : Finset X => #q = 4),
      ∑ s ∈ treesOn q, if Displays T s then w s else 0 := by
  unfold quartetSupport treesOn
  rw [sum_fiberwise_of_maps_to (g := QuartetTree.taxa)
    (fun s _ => mem_filter.2 ⟨mem_univ _, s.card_taxa⟩)]

/-! ### Dominant quartet trees -/

/-- Every quartet tree of `S` has a larger weight than both alternatives on its four species: the
condition under which `S` is the unique optimum (Zhang and Mirarab 2022b, condition (6) of
Theorem 4). -/
def Dominates (w : QuartetTree X → ℝ) (S : Finset (Finset X)) : Prop :=
  ∀ s, Displays S s → ∀ r ∈ s.alternatives, w r < w s

/-- **The unique maximum.** If every quartet tree of the binary tree `S` dominates its alternatives,
`S` has a larger score than every other binary tree. The argument of Mirarab et al. 2014,
Theorem 2: on each set of four species, the quartet tree of `S` has the largest weight, and a binary
tree other than `S` misses one of them (`Astral.eq_of_forall_displays`). -/
theorem quartetSupport_lt_of_dominates {w : QuartetTree X → ℝ} {S : Finset (Finset X)}
    (hS : IsBinaryTree S) (hm : Dominates w S) {T : Finset (Finset X)} (hT : IsBinaryTree T)
    (hne : T ≠ S) : quartetSupport w T < quartetSupport w S := by
  have hUs := hS.isUnrootedTree
  have hU := hT.isUnrootedTree
  let star : QuartetTree X → QuartetTree X := fun q => (hS.exists_displays q.card_taxa).choose
  have hstar : ∀ q, star q ∈ treesOn q.taxa ∧ Displays S (star q) := fun q =>
    (hS.exists_displays q.card_taxa).choose_spec
  have hle : ∀ q, Displays T q → w q ≤ w (star q) := fun q _ => by
    by_cases h : q = star q
    · rw [← h]
    · exact (hm (star q) (hstar q).2 q (QuartetTree.mem_alternatives.2
        ⟨(mem_treesOn.1 (hstar q).1).symm, h⟩)).le
  obtain ⟨q₀, hq₀, hq₀'⟩ : ∃ q, Displays T q ∧ ¬ Displays S q := by
    by_contra hno
    push Not at hno
    exact hne (Astral.eq_of_forall_displays hT hS hno)
  have hq₀s : q₀ ≠ star q₀ := fun h => hq₀' (h ▸ (hstar q₀).2)
  unfold quartetSupport
  rw [← sum_filter, ← sum_filter]
  calc ∑ q ∈ univ.filter (fun q => Displays T q), w q
      < ∑ q ∈ univ.filter (fun q => Displays T q), w (star q) := by
        refine sum_lt_sum (fun q hq => hle q (mem_filter.1 hq).2)
          ⟨q₀, mem_filter.2 ⟨mem_univ _, hq₀⟩, ?_⟩
        exact hm (star q₀) (hstar q₀).2 q₀ (QuartetTree.mem_alternatives.2
          ⟨(mem_treesOn.1 (hstar q₀).1).symm, hq₀s⟩)
    _ = ∑ q ∈ univ.filter (fun q => Displays S q), w q := by
        refine sum_bij (fun q _ => star q) (fun q _ => mem_filter.2 ⟨mem_univ _, (hstar q).2⟩)
          (fun q hq q' hq' h => ?_) (fun q' hq' => ?_) (fun _ _ => rfl)
        · have ht : q.taxa = q'.taxa := by
            rw [← mem_treesOn.1 (hstar q).1, ← mem_treesOn.1 (hstar q').1, h]
          exact hU.displays_unique (mem_filter.1 hq).2 (mem_filter.1 hq').2 ht
        · obtain ⟨q, hq, hdq⟩ := hT.exists_displays q'.card_taxa
          refine ⟨q, mem_filter.2 ⟨mem_univ _, hdq⟩, ?_⟩
          have ht : (star q).taxa = q'.taxa := by
            rw [mem_treesOn.1 (hstar q).1, mem_treesOn.1 hq]
          exact hUs.displays_unique (hstar q).2 (mem_filter.1 hq').2 ht

/-- Under dominance, the binary trees of largest score are exactly `S`. -/
theorem isWQCOptimal_iff_of_dominates {w : QuartetTree X → ℝ} {S : Finset (Finset X)}
    (hS : IsBinaryTree S) (hm : Dominates w S) (T : Finset (Finset X)) :
    IsWQCOptimal w T ↔ T = S := by
  constructor
  · rintro ⟨hT, hle⟩
    by_contra hne
    exact absurd (hle S hS) (not_le.2 (quartetSupport_lt_of_dominates hS hm hT hne))
  · rintro rfl
    refine ⟨hS, fun T' hT' => ?_⟩
    by_cases h : T' = T
    · rw [h]
    · exact (quartetSupport_lt_of_dominates hS hm hT' h).le

end Aster
