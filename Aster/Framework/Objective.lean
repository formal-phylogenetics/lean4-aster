module

public import Astral.Approach.Theorem1
public import PhyloAstral.Dominance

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
* `quartetSupport_eq_sum_quartets`: a binary tree induces exactly one quartet tree on each
  (`Phylogenetics.IsBinaryTree.existsUnique_displays`), so that its score is a sum of `C(n, 4)`
  terms, one per quartet;
* `Dominates`, `quartetSupport_lt_of_dominates`: when every quartet tree of a binary tree `S` has a
  larger weight than both alternatives on its four species, `S` has a larger score than every other
  binary tree. This is the argument of Mirarab et al. 2014, Theorem 2 (`Astral.score_lt_of_margin`,
  for the gene-tree counts), for any weights: the dominance of lean4-phylo-astral
  (`PhyloAstral.Dominates`, `PhyloAstral.quartetSupport_lt_of_dominates`), with its consequence
  that the binary trees of largest score are then exactly `S`
  (`PhyloAstral.isWQCOptimal_iff_of_dominates`).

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
Theorem 4). The dominance of lean4-phylo-astral, `PhyloAstral.Dominates`. -/
abbrev Dominates (w : QuartetTree X → ℝ) (S : Finset (Finset X)) : Prop :=
  PhyloAstral.Dominates w S

/-- **The unique maximum.** If every quartet tree of the binary tree `S` dominates its alternatives,
`S` has a larger score than every other binary tree. The argument of Mirarab et al. 2014,
Theorem 2: on each set of four species, the quartet tree of `S` has the largest weight, and a binary
tree other than `S` misses one of them. lean4-phylo-astral's
`PhyloAstral.quartetSupport_lt_of_dominates`. -/
theorem quartetSupport_lt_of_dominates {w : QuartetTree X → ℝ} {S : Finset (Finset X)}
    (hS : IsBinaryTree S) (hm : Dominates w S) {T : Finset (Finset X)} (hT : IsBinaryTree T)
    (hne : T ≠ S) : quartetSupport w T < quartetSupport w S :=
  PhyloAstral.quartetSupport_lt_of_dominates hS hm hT hne

end Aster
