module

public import Aster.Framework.Objective
public import Astral.Approach.Tripartitions

/-!
# The dynamic program over tripartitions

Zhang, Nielsen, Mirarab 2025, Section "ASTER" (`aster:dp`): the ASTER search uses "(iii) dynamic
programing akin to ASTRAL to find an optimal tree drawing its tripartitions from initial trees".
Zhang and Mirarab 2022b, "Dynamic Programming", describe it: the tripartitions of the initial trees
and their weights are stored in a table, and "the DP step computes an optimal species tree
restricted to the tripartitions" of the table; it "proceeds almost identically to ASTRAL-III, with
one difference: although the search space in ASTRAL-III is the set of bipartitions found in all of
the `S_i` trees, here, the search space is the set of all tripartitions".

The recursion is that of Mirarab et al. 2014 (`Phylogenetics.astralValue`), over rooted binary
trees, with the allowed splits of a cluster `C` into `A` and `C - A` those whose node has its
tripartition `(A | C - A | S - C)` in the table `𝔗`. The root, where `C = S`, is not a node of the
unrooted tree and is not constrained.

* `tripartitions T`: the tripartitions of an unrooted binary tree, its vertices
  (`Astral.vertices`);
* `IsTripTree 𝔗 C R`: `R` is a binary rooted tree on `C` each of whose nodes other than the root `S`
  has its tripartition in `𝔗`;
* `tripValue`, `IsTripTraceback`, `tripTrace`: the recursion, backtracking under any rule for
  breaking ties, and one such rule;
* `IsTripTraceback.isTripOptimal`, `asterDPTree_isTripOptimal`: the output is a binary tree
  drawing its tripartitions from `𝔗` whose score is the largest among such trees;
* `aster_dp` (`aster:dp`): with `𝔗` the tripartitions of the initial trees, the output is optimal
  among the trees drawing their tripartitions from the initial trees, and so scores at least as
  much as each of them.
-/

@[expose] public noncomputable section

namespace Aster

open Finset Phylogenetics
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Tripartitions of a tree and of a rooted tree -/

/-- The tripartitions of an unrooted tree `T`: the partitions of the species at its nodes of degree
at least three (three blocks in a binary tree, `Astral.card_eq_three_of_mem_vertices`). -/
abbrev tripartitions (T : Finset (Finset X)) : Finset (Finset (Finset X)) := Astral.vertices T

/-- The tripartition `(A | B | S - (A ∪ B))` of the node of a rooted tree with children `A` and
`B`. -/
def nodeTripartition (A B : Finset X) : Finset (Finset X) := {A, B, (A ∪ B)ᶜ}

/-- The tripartition of a node does not depend on the order of its children. -/
theorem nodeTripartition_comm (A B : Finset X) : nodeTripartition A B = nodeTripartition B A := by
  unfold nodeTripartition
  rw [union_comm, insert_comm]

/-- Two disjoint sets covering all the taxa are complements. -/
private theorem compl_eq_of_union_eq_univ {A B : Finset X} (hAB : Disjoint A B)
    (h : A ∪ B = univ) : Aᶜ = B := by
  ext x
  rw [mem_compl]
  constructor
  · intro hx
    exact (mem_union.1 (h ▸ mem_univ x)).resolve_left hx
  · intro hx hxA
    exact disjoint_left.1 hAB hxA hx

/-- Two disjoint nonempty sets whose complements are clusters of a hierarchy cover all the taxa. -/
private theorem union_eq_univ_of_compl_mem {R : Finset (Finset X)} (hR : IsHierarchy R)
    {A D : Finset X} (hA : Aᶜ ∈ R) (hD : Dᶜ ∈ R) (hAne : A.Nonempty) (hDne : D.Nonempty)
    (hAD : Disjoint A D) : A ∪ D = univ := by
  rcases hR.2.2.2 _ hA _ hD with h | h | h
  · obtain ⟨x, hx⟩ := hDne
    exact absurd (compl_subset_compl.1 h hx) (disjoint_right.1 hAD hx)
  · obtain ⟨x, hx⟩ := hAne
    exact absurd (compl_subset_compl.1 h hx) (disjoint_left.1 hAD hx)
  · refine eq_univ_iff_forall.2 fun x => ?_
    by_contra hx
    rw [mem_union, not_or] at hx
    exact disjoint_left.1 h (mem_compl.2 hx.1) (mem_compl.2 hx.2)

/-- **The vertices of a binary rooted tree.** Every tripartition of the unrooted tree of a binary
hierarchy `R` is the tripartition of a node of `R` other than the root: two disjoint clusters `A`,
`B` of `R` whose union is a cluster other than `S`. -/
theorem exists_nodeTripartition_of_mem_tripartitions {R : Finset (Finset X)} (hR : IsHierarchy R)
    (hbin : ∀ A ∈ R, 2 ≤ #A → #(childClusters R A) = 2) {P : Finset (Finset X)}
    (hP : P ∈ tripartitions (unroot R)) :
    ∃ A ∈ R, ∃ B ∈ R, Disjoint A B ∧ A ∪ B ∈ R ∧ A ∪ B ≠ univ ∧ P = nodeTripartition A B := by
  have hV : IsVertexPartition (unroot R) P := (mem_filter.1 hP).2
  have h3 : #P = 3 := Astral.card_eq_three_of_mem_vertices ⟨R, hR, rfl, hbin⟩ hP
  have hdisj := hV.pairwiseDisjoint
  have hne : ∀ D ∈ P, D.Nonempty := fun D hD => by
    rcases mem_unroot.1 (hV.mem D hD) with ⟨h, -⟩ | ⟨-, hu⟩
    · exact hR.2.2.1 D h
    · rw [← ne_empty_iff_nonempty]
      rintro rfl
      exact hu compl_empty
  -- a block whose complement is a cluster
  obtain ⟨D, hD, hDR⟩ : ∃ D ∈ P, Dᶜ ∈ R := by
    by_contra hno
    push Not at hno
    have hmem : ∀ D ∈ P, D ∈ R := fun D hD => by
      rcases mem_unroot.1 (hV.mem D hD) with ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h (hno D hD)
    have hbu : ∀ D ∈ P, D ≠ univ := fun D hD hDu => by
      obtain ⟨E, hE, hED⟩ := exists_mem_ne (by omega : 1 < #P) D
      obtain ⟨x, hx⟩ := hne E hE
      exact disjoint_left.1 (hdisj E hE D hD hED) hx (hDu ▸ mem_univ x)
    have hu2 : 2 ≤ #(univ : Finset X) := by
      obtain ⟨D₁, hD₁, D₂, hD₂, h12⟩ := one_lt_card.1 (by omega : 1 < #P)
      obtain ⟨x, hx⟩ := hne D₁ hD₁
      obtain ⟨y, hy⟩ := hne D₂ hD₂
      have hxy : x ≠ y := fun e => disjoint_left.1 (hdisj D₁ hD₁ D₂ hD₂ h12) hx (e ▸ hy)
      exact one_lt_card.2 ⟨x, mem_univ _, y, mem_univ _, hxy⟩
    obtain ⟨K₁, K₂, hK12, hch⟩ := card_eq_two.1 (hbin univ hR.1 hu2)
    have hK₁ : K₁ ∈ childClusters R univ := by simp [hch]
    have hK₂ : K₂ ∈ childClusters R univ := by simp [hch]
    have hdK : Disjoint K₁ K₂ := hR.disjoint_of_mem_childClusters hK₁ hK₂ hK12
    have hsK : K₁ ∪ K₂ = univ := by
      have := hR.sup_childClusters hu2
      rw [hch] at this
      simpa using this
    have hc₁ : K₁ᶜ = K₂ := compl_eq_of_union_eq_univ hdK hsK
    have hc₂ : K₂ᶜ = K₁ := compl_eq_of_union_eq_univ hdK.symm (by rw [union_comm, hsK])
    -- a child of the root lies in a block
    obtain ⟨K, hK, B, hB, hKB⟩ : ∃ K ∈ childClusters R univ, ∃ B ∈ P, K ⊆ B := by
      have hK₁u : K₁ ∈ unroot R :=
        mem_unroot.2 (Or.inl ⟨(mem_childClusters.1 hK₁).1, (mem_childClusters.1 hK₁).2.1.ne⟩)
      rcases hV.edge_in_block K₁ hK₁u with ⟨B, hB, h⟩ | ⟨B, hB, h⟩
      · exact ⟨K₁, hK₁, B, hB, h⟩
      · exact ⟨K₂, hK₂, B, hB, hc₁ ▸ h⟩
    -- that block is the child
    obtain ⟨E, hE, hBE⟩ :=
      hR.exists_subset_child hu2 (hmem B hB) ((subset_univ B).ssubset_of_ne (hbu B hB))
    have hKE : K = E := by
      by_contra hKE
      obtain ⟨x, hx⟩ := hR.2.2.1 K (mem_childClusters.1 hK).1
      exact disjoint_left.1 (hR.disjoint_of_mem_childClusters hK hE hKE) hx (hBE (hKB hx))
    subst hKE
    obtain rfl : B = K := Subset.antisymm hBE hKB
    -- its complement is the other child
    rw [hch, mem_insert, mem_singleton] at hK
    rcases hK with rfl | rfl
    · exact hno _ hB (hc₁ ▸ (mem_childClusters.1 hK₂).1)
    · exact hno _ hB (hc₂ ▸ (mem_childClusters.1 hK₁).1)
  -- the other two blocks
  obtain ⟨A, B, hAB, hPe⟩ := card_eq_two.1 (show #(P.erase D) = 2 by
    rw [card_erase_of_mem hD, h3])
  have hA : A ∈ P.erase D := by rw [hPe]; simp
  have hB : B ∈ P.erase D := by rw [hPe]; simp
  obtain ⟨hAD, hAP⟩ := mem_erase.1 hA
  obtain ⟨hBD, hBP⟩ := mem_erase.1 hB
  have hPeq : P = {D, A, B} := by rw [← insert_erase hD, hPe]
  have hAB' : Disjoint A B := hdisj A hAP B hBP hAB
  have hDA : Disjoint D A := hdisj D hD A hAP hAD.symm
  have hDB : Disjoint D B := hdisj D hD B hBP hBD.symm
  have hDeq : Dᶜ = A ∪ B := by
    refine compl_eq_of_union_eq_univ (disjoint_union_right.2 ⟨hDA, hDB⟩) ?_
    have := hV.cover
    rw [hPeq] at this
    simpa [union_assoc] using this
  -- they are clusters
  have hmemR : ∀ E ∈ P, E ≠ D → ∀ F ∈ P, F ≠ D → E ≠ F → E ∈ R := by
    intro E hEP hED F hFP hFD hEF
    rcases mem_unroot.1 (hV.mem E hEP) with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exfalso
      have hu := union_eq_univ_of_compl_mem hR h hDR (hne E hEP) (hne D hD)
        (hdisj E hEP D hD hED)
      obtain ⟨x, hx⟩ := hne F hFP
      rcases mem_union.1 (hu ▸ mem_univ x) with h' | h'
      · exact disjoint_left.1 (hdisj E hEP F hFP hEF) h' hx
      · exact disjoint_left.1 (hdisj D hD F hFP hFD.symm) h' hx
  refine ⟨A, hmemR A hAP hAD B hBP hBD hAB, B, hmemR B hBP hBD A hAP hAD hAB.symm, hAB',
    hDeq ▸ hDR, fun hu => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hne D hD
    have : x ∈ Dᶜ := hDeq ▸ hu ▸ mem_univ x
    exact mem_compl.1 this hx
  · rw [hPeq, nodeTripartition, ← hDeq, compl_compl]
    ext E
    simp only [mem_insert, mem_singleton]
    tauto

/-- Every node of a binary hierarchy other than the root gives a tripartition of its unrooted
tree. -/
theorem nodeTripartition_mem_tripartitions {R : Finset (Finset X)} (hR : IsHierarchy R)
    {A B : Finset X} (hA : A ∈ R) (hB : B ∈ R) (hAB : Disjoint A B) (hK : A ∪ B ∈ R)
    (hKu : A ∪ B ≠ univ) : nodeTripartition A B ∈ tripartitions (unroot R) := by
  have h2 : 2 ≤ #(A ∪ B) := by
    rw [card_union_of_disjoint hAB]
    have := card_pos.2 (hR.2.2.1 A hA)
    have := card_pos.2 (hR.2.2.1 B hB)
    omega
  have hVP := hR.isVertexPartition_insert_compl hK hKu h2
  rw [hR.childClusters_eq_pair hA hB hAB rfl] at hVP
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  have he : nodeTripartition A B = insert (A ∪ B)ᶜ {A, B} := by
    unfold nodeTripartition
    ext E
    simp only [mem_insert, mem_singleton]
    tauto
  rw [he]
  exact hVP

/-! ### Rooted trees with allowed tripartitions -/

/-- `R` is a binary rooted tree on the taxa `C`, given by its clusters, each of whose nodes, other
than a root `S`, has its tripartition in `𝔗`. -/
inductive IsTripTree (𝔗 : Finset (Finset (Finset X))) : Finset X → Finset (Finset X) → Prop
  | leaf (x : X) : IsTripTree 𝔗 {x} {{x}}
  | node {A B : Finset X} {RA RB : Finset (Finset X)} (hAB : Disjoint A B)
      (hP : A ∪ B = univ ∨ nodeTripartition A B ∈ 𝔗) (hRA : IsTripTree 𝔗 A RA)
      (hRB : IsTripTree 𝔗 B RB) :
      IsTripTree 𝔗 (A ∪ B) (insert (A ∪ B) (RA ∪ RB))

/-- A tree with allowed tripartitions is a binary cluster tree (with no constraint on its
clusters). -/
theorem IsTripTree.isBinaryClusterTree {𝔗 : Finset (Finset (Finset X))} {C : Finset X}
    {R : Finset (Finset X)} (h : IsTripTree 𝔗 C R) : IsBinaryClusterTree univ C R := by
  induction h with
  | leaf x => exact .leaf x
  | node hAB _ _ _ ihA ihB => exact .node (mem_univ _) (mem_univ _) hAB ihA ihB

omit [Fintype X] in
/-- Two clusters below the two sides of a split and covering it are the two sides. -/
private theorem eq_of_union_eq {A B A₀ B₀ : Finset X} (hA : A ⊆ A₀) (hB : B ⊆ B₀)
    (hd : Disjoint A₀ B₀) (h : A ∪ B = A₀ ∪ B₀) : A = A₀ := by
  refine Subset.antisymm hA fun x hx => ?_
  rcases mem_union.1 (h ▸ mem_union_left B₀ hx : x ∈ A ∪ B) with h' | h'
  · exact h'
  · exact absurd (hB h') (disjoint_left.1 hd hx)

omit [Fintype X] in
/-- Two sets below one side of a split do not cover it. -/
private theorem union_ne_of_subset {A B A₀ B₀ : Finset X} (hA : A ⊆ A₀) (hB : B ⊆ A₀)
    (hd : Disjoint A₀ B₀) (hne : B₀.Nonempty) : A ∪ B ≠ A₀ ∪ B₀ := by
  intro h
  obtain ⟨x, hx⟩ := hne
  have : x ∈ A ∪ B := h ▸ mem_union_right A₀ hx
  exact disjoint_right.1 hd hx (union_subset hA hB this)

/-- In a tree with allowed tripartitions, two disjoint clusters whose union is a cluster other than
`S` are the children of a node, so that their tripartition is allowed. -/
theorem IsTripTree.nodeTripartition_mem {𝔗 : Finset (Finset (Finset X))} {C : Finset X}
    {R : Finset (Finset X)} (h : IsTripTree 𝔗 C R) :
    ∀ A ∈ R, ∀ B ∈ R, Disjoint A B → A ∪ B ∈ R → A ∪ B ≠ univ → nodeTripartition A B ∈ 𝔗 := by
  induction h with
  | leaf x =>
    intro A hA B hB hAB _ _
    rw [mem_singleton] at hA hB
    subst hA hB
    exact absurd hAB (by simp)
  | @node A₀ B₀ RA RB hAB₀ hP hRA hRB ihA ihB =>
    intro A hA B hB hAB hK hKu
    have hcA := hRA.isBinaryClusterTree
    have hcB := hRB.isBinaryClusterTree
    have hc := (IsTripTree.node hAB₀ hP hRA hRB).isBinaryClusterTree
    have hA₀ne := hcA.nonempty A₀ hcA.self_mem
    have hB₀ne := hcB.nonempty B₀ hcB.self_mem
    have hAne := hc.nonempty A hA
    have hBne := hc.nonempty B hB
    -- a cluster other than the root lies on one side
    have hside : ∀ U ∈ insert (A₀ ∪ B₀) (RA ∪ RB), U ≠ A₀ ∪ B₀ →
        U ∈ RA ∧ U ⊆ A₀ ∨ U ∈ RB ∧ U ⊆ B₀ := by
      intro U hU hUC
      rcases mem_insert.1 hU with rfl | hU
      · exact absurd rfl hUC
      · rcases mem_union.1 hU with hU | hU
        · exact Or.inl ⟨hU, hcA.subset U hU⟩
        · exact Or.inr ⟨hU, hcB.subset U hU⟩
    -- a cluster on one side is in the subtree of that side
    have htoA : ∀ U ∈ insert (A₀ ∪ B₀) (RA ∪ RB), U.Nonempty → U ⊆ A₀ → U ∈ RA := by
      intro U hU hUne hUA
      by_cases hUC : U = A₀ ∪ B₀
      · subst hUC
        obtain ⟨x, hx⟩ := hB₀ne
        exact absurd (hUA (mem_union_right _ hx)) (disjoint_right.1 hAB₀ hx)
      · rcases hside U hU hUC with ⟨h, -⟩ | ⟨-, h⟩
        · exact h
        · obtain ⟨x, hx⟩ := hUne
          exact absurd (h hx) (disjoint_left.1 hAB₀ (hUA hx))
    have htoB : ∀ U ∈ insert (A₀ ∪ B₀) (RA ∪ RB), U.Nonempty → U ⊆ B₀ → U ∈ RB := by
      intro U hU hUne hUB
      by_cases hUC : U = A₀ ∪ B₀
      · subst hUC
        obtain ⟨x, hx⟩ := hA₀ne
        exact absurd (hUB (mem_union_left _ hx)) (disjoint_left.1 hAB₀ hx)
      · rcases hside U hU hUC with ⟨-, h⟩ | ⟨h, -⟩
        · obtain ⟨x, hx⟩ := hUne
          exact absurd (hUB hx) (disjoint_left.1 hAB₀ (h hx))
        · exact h
    have hKne : (A ∪ B).Nonempty := hAne.mono subset_union_left
    by_cases hKC : A ∪ B = A₀ ∪ B₀
    · -- the node of the root of this subtree
      have hAC : A ≠ A₀ ∪ B₀ := by
        intro e
        obtain ⟨x, hx⟩ := hBne
        have : x ∈ A := e ▸ hKC ▸ mem_union_right A hx
        exact disjoint_left.1 hAB this hx
      have hBC : B ≠ A₀ ∪ B₀ := by
        intro e
        obtain ⟨x, hx⟩ := hAne
        have : x ∈ B := e ▸ hKC ▸ mem_union_left B hx
        exact disjoint_left.1 hAB hx this
      have hKu' : A₀ ∪ B₀ ≠ univ := hKC ▸ hKu
      rcases hside A hA hAC with ⟨-, hA₀⟩ | ⟨-, hA₀⟩ <;>
        rcases hside B hB hBC with ⟨-, hB₀⟩ | ⟨-, hB₀⟩
      · exact absurd hKC (union_ne_of_subset hA₀ hB₀ hAB₀ hB₀ne)
      · obtain rfl := eq_of_union_eq hA₀ hB₀ hAB₀ hKC
        obtain rfl := eq_of_union_eq hB₀ hA₀ hAB₀.symm (by rw [union_comm, hKC, union_comm])
        exact hP.resolve_left hKu'
      · obtain rfl := eq_of_union_eq hA₀ hB₀ hAB₀.symm (by rw [hKC, union_comm])
        obtain rfl := eq_of_union_eq hB₀ hA₀ hAB₀ (by rw [union_comm, hKC])
        rw [nodeTripartition_comm]
        exact hP.resolve_left hKu'
      · exact absurd hKC
          (by rw [union_comm A₀]; exact union_ne_of_subset hA₀ hB₀ hAB₀.symm hA₀ne)
    · -- a node of one of the subtrees
      rcases hside _ hK hKC with ⟨hKA, hKA'⟩ | ⟨hKB, hKB'⟩
      · exact ihA A (htoA A hA hAne (subset_union_left.trans hKA'))
          B (htoA B hB hBne (subset_union_right.trans hKA')) hAB hKA hKu
      · exact ihB A (htoB A hA hAne (subset_union_left.trans hKB'))
          B (htoB B hB hBne (subset_union_right.trans hKB')) hAB hKB hKu

/-- The unrooted tree of a tree on all the taxa with allowed tripartitions draws its tripartitions
from `𝔗`. -/
theorem IsTripTree.tripartitions_subset {𝔗 : Finset (Finset (Finset X))} {R : Finset (Finset X)}
    (h : IsTripTree 𝔗 univ R) : tripartitions (unroot R) ⊆ 𝔗 := by
  intro P hP
  have hc := h.isBinaryClusterTree
  obtain ⟨A, hA, B, hB, hAB, hK, hKu, rfl⟩ :=
    exists_nodeTripartition_of_mem_tripartitions hc.isHierarchy hc.binary hP
  exact h.nodeTripartition_mem A hA B hB hAB hK hKu

/-- A binary cluster tree whose nodes other than a root `S` have their tripartitions in `𝔗` is a
tree with allowed tripartitions. -/
private theorem isTripTree_of_isBinaryClusterTree {𝒞 : Finset (Finset X)}
    {𝔗 : Finset (Finset (Finset X))} {C : Finset X} {R : Finset (Finset X)}
    (h : IsBinaryClusterTree 𝒞 C R)
    (hP : ∀ A ∈ R, ∀ B ∈ R, Disjoint A B → A ∪ B ∈ R → A ∪ B ≠ univ →
      nodeTripartition A B ∈ 𝔗) :
    IsTripTree 𝔗 C R := by
  induction h with
  | leaf x => exact .leaf x
  | @node A B RA RB _ _ hAB hRA hRB ihA ihB =>
    have hsA : RA ⊆ insert (A ∪ B) (RA ∪ RB) := fun U hU =>
      mem_insert_of_mem (mem_union_left _ hU)
    have hsB : RB ⊆ insert (A ∪ B) (RA ∪ RB) := fun U hU =>
      mem_insert_of_mem (mem_union_right _ hU)
    refine .node hAB ?_
      (ihA fun U hU V hV hUV hK hKu => hP U (hsA hU) V (hsA hV) hUV (hsA hK) hKu)
      (ihB fun U hU V hV hUV hK hKu => hP U (hsB hU) V (hsB hV) hUV (hsB hK) hKu)
    by_cases hu : A ∪ B = univ
    · exact Or.inl hu
    · exact Or.inr (hP A (hsA hRA.self_mem) B (hsB hRB.self_mem) hAB (mem_insert_self _ _) hu)

/-- A binary tree drawing its tripartitions from `𝔗` has a rooting with allowed tripartitions. -/
theorem IsBinaryTree.exists_isTripTree {𝔗 : Finset (Finset (Finset X))} {T : Finset (Finset X)}
    (hT : IsBinaryTree T) (hsub : tripartitions T ⊆ 𝔗) :
    ∃ R, IsTripTree 𝔗 univ R ∧ unroot R = T := by
  obtain ⟨H, hH, rfl, hbin⟩ := hT
  refine ⟨H, isTripTree_of_isBinaryClusterTree
    (IsBinaryClusterTree.of_isHierarchy (𝒞 := univ) hH hbin fun _ _ _ => mem_univ _)
    fun A hA B hB hAB hK hKu => hsub (nodeTripartition_mem_tripartitions hH hA hB hAB hK hKu), rfl⟩

/-! ### The recursion -/

/-- The allowed splits of `C`: the nonempty `A ⊂ C` whose node, with children `A` and `C - A`, has
its tripartition in `𝔗`, or any split when `C` is all the taxa. Each unordered split appears in both
orders. -/
def tripSplits (𝔗 : Finset (Finset (Finset X))) (C : Finset X) : Finset (Finset X) :=
  C.powerset.filter fun A => A.Nonempty ∧ A ⊂ C ∧ (C = univ ∨ nodeTripartition A (C \ A) ∈ 𝔗)

theorem card_lt_of_mem_tripSplits {𝔗 : Finset (Finset (Finset X))} {C A : Finset X}
    (h : A ∈ tripSplits 𝔗 C) : #A < #C :=
  card_lt_card (mem_filter.1 h).2.2.1

theorem card_sdiff_lt_of_mem_tripSplits {𝔗 : Finset (Finset (Finset X))} {C A : Finset X}
    (h : A ∈ tripSplits 𝔗 C) : #(C \ A) < #C := by
  obtain ⟨-, hne, hAC, -⟩ := mem_filter.1 h
  exact card_lt_card (sdiff_ssubset hAC.subset hne)

/-- The recursion of the dynamic program, `V(C) = max {V(A) + V(C - A) + W(A | C - A | S - C)}`
over the allowed splits of `C`, with `V({x}) = 0`; `⊥` when `C` has no tree with allowed
tripartitions. -/
def tripValue (w : QuartetTree X → ℝ) (𝔗 : Finset (Finset (Finset X))) (C : Finset X) :
    WithBot ℝ :=
  if #C = 1 then 0 else
    (tripSplits 𝔗 C).attach.sup fun A =>
      tripValue w 𝔗 A.1 + tripValue w 𝔗 (C \ A.1) +
        ((tripartitionWeight w A.1 (C \ A.1) Cᶜ : ℝ) : WithBot ℝ)
termination_by #C
decreasing_by
  · exact card_lt_of_mem_tripSplits A.2
  · exact card_sdiff_lt_of_mem_tripSplits A.2

/-- The allowed splits attaining the maximum, among which backtracking chooses. -/
def optimalTripSplits (w : QuartetTree X → ℝ) (𝔗 : Finset (Finset (Finset X))) (C : Finset X) :
    Finset (Finset X) :=
  (tripSplits 𝔗 C).filter fun A =>
    tripValue w 𝔗 C = tripValue w 𝔗 A + tripValue w 𝔗 (C \ A) +
      ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ)

/-- Backtracking, under any rule for breaking ties: `R` is a tree that backtracking can produce
from `C`. -/
inductive IsTripTraceback (w : QuartetTree X → ℝ) (𝔗 : Finset (Finset (Finset X))) :
    Finset X → Finset (Finset X) → Prop
  | leaf (x : X) : IsTripTraceback w 𝔗 {x} {{x}}
  | node {C A : Finset X} {R₁ R₂ : Finset (Finset X)} (hA : A ∈ optimalTripSplits w 𝔗 C)
      (h₁ : IsTripTraceback w 𝔗 A R₁) (h₂ : IsTripTraceback w 𝔗 (C \ A) R₂) :
      IsTripTraceback w 𝔗 C (insert C (R₁ ∪ R₂))

/-- Backtracking with one rule for breaking ties, an arbitrary choice among the optimal splits. -/
def tripTrace (w : QuartetTree X → ℝ) (𝔗 : Finset (Finset (Finset X))) (C : Finset X) :
    Finset (Finset X) :=
  if h : (optimalTripSplits w 𝔗 C).Nonempty then
    insert C (tripTrace w 𝔗 h.choose ∪ tripTrace w 𝔗 (C \ h.choose))
  else {C}
termination_by #C
decreasing_by
  · exact card_lt_of_mem_tripSplits (mem_filter.1 h.choose_spec).1
  · exact card_sdiff_lt_of_mem_tripSplits (mem_filter.1 h.choose_spec).1

/-- The output of the dynamic program: the unrooted tree of the tree that backtracking produces
from all the taxa. -/
def asterDPTree (w : QuartetTree X → ℝ) (𝔗 : Finset (Finset (Finset X))) : Finset (Finset X) :=
  unroot (tripTrace w 𝔗 univ)

/-! ### Correctness -/

/-- `T` is an optimum of the quartet score among the binary trees drawing their tripartitions from
`𝔗`. -/
structure IsTripOptimal (w : QuartetTree X → ℝ) (𝔗 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : Prop where
  isBinaryTree : IsBinaryTree T
  subset : tripartitions T ⊆ 𝔗
  le : ∀ T', IsBinaryTree T' → tripartitions T' ⊆ 𝔗 → quartetSupport w T' ≤ quartetSupport w T

variable {w : QuartetTree X → ℝ} {𝔗 : Finset (Finset (Finset X))} {C : Finset X}
  {R : Finset (Finset X)}

theorem tripValue_of_card_eq_one (w : QuartetTree X → ℝ) (𝔗 : Finset (Finset (Finset X)))
    {C : Finset X} (h : #C = 1) : tripValue w 𝔗 C = 0 := by
  rw [tripValue, ite_eq_left h]

theorem tripValue_of_card_ne_one (w : QuartetTree X → ℝ) (𝔗 : Finset (Finset (Finset X)))
    {C : Finset X} (h : #C ≠ 1) :
    tripValue w 𝔗 C = (tripSplits 𝔗 C).sup fun A =>
      tripValue w 𝔗 A + tripValue w 𝔗 (C \ A) +
        ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ) := by
  rw [tripValue, ite_eq_right h]
  exact sup_attach (tripSplits 𝔗 C) fun A =>
    tripValue w 𝔗 A + tripValue w 𝔗 (C \ A) +
      ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ)

/-- A tree on `C` with allowed tripartitions has weight at most the value of `C`. -/
theorem IsTripTree.coe_treeWeight_le (h : IsTripTree 𝔗 C R) :
    ((treeWeight w R : ℝ) : WithBot ℝ) ≤ tripValue w 𝔗 C := by
  induction h with
  | leaf x =>
    rw [IsBinaryClusterTree.treeWeight_leaf, tripValue_of_card_eq_one w 𝔗 (card_singleton x)]
    exact le_rfl
  | @node A B RA RB hAB hP hRA hRB ihA ihB =>
    have hcA := hRA.isBinaryClusterTree
    have hcB := hRB.isBinaryClusterTree
    have hAne := hcA.nonempty A hcA.self_mem
    have hBne := hcB.nonempty B hcB.self_mem
    have hcard : #(A ∪ B) ≠ 1 := by
      rw [card_union_of_disjoint hAB]
      have h1 := card_pos.2 hAne
      have h2 := card_pos.2 hBne
      omega
    have hAT : A ⊂ A ∪ B := by
      obtain ⟨x, hx⟩ := hBne
      exact (ssubset_iff_of_subset subset_union_left).2
        ⟨x, mem_union_right _ hx, fun hxA => disjoint_left.1 hAB hxA hx⟩
    have hsd : (A ∪ B) \ A = B := union_sdiff_cancel_left hAB
    have hmem : A ∈ tripSplits 𝔗 (A ∪ B) :=
      mem_filter.2 ⟨mem_powerset.2 hAT.subset, hAne, hAT, by rwa [hsd]⟩
    rw [IsBinaryClusterTree.treeWeight_node w hcA hcB hAB, tripValue_of_card_ne_one w 𝔗 hcard]
    refine le_trans ?_ (le_sup hmem)
    simp only [hsd]
    rw [WithBot.coe_add, WithBot.coe_add]
    exact add_le_add (add_le_add ihA ihB) le_rfl

/-- What backtracking produces is a tree with allowed tripartitions whose weight is the value of
`C`. -/
theorem IsTripTraceback.spec (h : IsTripTraceback w 𝔗 C R) :
    IsTripTree 𝔗 C R ∧ tripValue w 𝔗 C = ((treeWeight w R : ℝ) : WithBot ℝ) := by
  induction h with
  | leaf x =>
    exact ⟨.leaf x, by
      rw [tripValue_of_card_eq_one w 𝔗 (card_singleton x), IsBinaryClusterTree.treeWeight_leaf]
      rfl⟩
  | @node C A R₁ R₂ hA _ _ ih₁ ih₂ =>
    obtain ⟨hsplit, hval⟩ := mem_filter.1 hA
    obtain ⟨-, -, hAC, hcond⟩ := mem_filter.1 hsplit
    have hAB : Disjoint A (C \ A) := disjoint_sdiff
    have hCe : A ∪ (C \ A) = C := union_sdiff_of_subset hAC.subset
    have htree := IsTripTree.node hAB (by rw [hCe]; exact hcond) ih₁.1 ih₂.1
    have hw := IsBinaryClusterTree.treeWeight_node w ih₁.1.isBinaryClusterTree
      ih₂.1.isBinaryClusterTree hAB
    rw [hCe] at htree hw
    refine ⟨htree, ?_⟩
    rw [hval, ih₁.2, ih₂.2, hw, WithBot.coe_add, WithBot.coe_add]

/-- The rule of `tripTrace` is a backtracking rule, on a feasible `C`. -/
theorem isTripTraceback_tripTrace (w : QuartetTree X → ℝ) (𝔗 : Finset (Finset (Finset X)))
    {C : Finset X} (hC : tripValue w 𝔗 C ≠ ⊥) : IsTripTraceback w 𝔗 C (tripTrace w 𝔗 C) := by
  induction hn : #C using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    by_cases h1 : #C = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.1 h1
      have hemp : ¬ (optimalTripSplits w 𝔗 {x}).Nonempty := by
        rintro ⟨A, hA⟩
        obtain ⟨-, hne, hAC, -⟩ := mem_filter.1 (mem_filter.1 hA).1
        have h1' := card_lt_card hAC
        have h2' := card_pos.2 hne
        rw [card_singleton] at h1'
        omega
      rw [tripTrace, dite_eq_right hemp]
      exact .leaf x
    · have hsup := tripValue_of_card_ne_one w 𝔗 h1
      have hne : (tripSplits 𝔗 C).Nonempty := by
        rw [ne_empty_iff_nonempty.symm]
        rintro he
        rw [he, sup_empty] at hsup
        exact hC hsup
      obtain ⟨A₀, hA₀, hval₀⟩ := exists_mem_eq_sup (tripSplits 𝔗 C) hne fun A =>
        tripValue w 𝔗 A + tripValue w 𝔗 (C \ A) +
          ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ)
      have hopt : (optimalTripSplits w 𝔗 C).Nonempty :=
        ⟨A₀, mem_filter.2 ⟨hA₀, hsup.trans hval₀⟩⟩
      rw [tripTrace, dite_eq_left hopt]
      have hA := hopt.choose_spec
      generalize hopt.choose = A at hA
      obtain ⟨hsplit, hval⟩ := mem_filter.1 hA
      rw [hval] at hC
      have hbot : tripValue w 𝔗 A ≠ ⊥ ∧ tripValue w 𝔗 (C \ A) ≠ ⊥ := by
        constructor
        · intro hb
          exact hC (by rw [hb]; simp)
        · intro hb
          exact hC (by rw [hb]; simp)
      exact .node hA
        (ih _ (hn ▸ card_lt_of_mem_tripSplits hsplit) hbot.1 rfl)
        (ih _ (hn ▸ card_sdiff_lt_of_mem_tripSplits hsplit) hbot.2 rfl)

/-- `C` has a tree with allowed tripartitions exactly when its value is not `⊥`. -/
theorem tripValue_ne_bot_iff : tripValue w 𝔗 C ≠ ⊥ ↔ ∃ R, IsTripTree 𝔗 C R := by
  constructor
  · exact fun h => ⟨_, (isTripTraceback_tripTrace w 𝔗 h).spec.1⟩
  · rintro ⟨R, hR⟩ hb
    have := hR.coe_treeWeight_le (w := w)
    rw [hb, le_bot_iff] at this
    exact WithBot.coe_ne_bot this

/-- **Correctness of the dynamic program.** For any rule for breaking ties, the tree that
backtracking produces from all the taxa is a binary tree drawing its tripartitions from `𝔗`, of
largest score among such trees. -/
theorem IsTripTraceback.isTripOptimal (h : IsTripTraceback w 𝔗 univ R) :
    IsTripOptimal w 𝔗 (unroot R) := by
  obtain ⟨hR, hval⟩ := h.spec
  have hc := hR.isBinaryClusterTree
  refine ⟨hc.isBinaryTree_unroot, hR.tripartitions_subset, fun T hT hsub => ?_⟩
  obtain ⟨H, hH, rfl⟩ := IsBinaryTree.exists_isTripTree hT hsub
  have hle := hH.coe_treeWeight_le (w := w)
  rw [hval] at hle
  have hle' : treeWeight w H ≤ treeWeight w R := by exact_mod_cast hle
  have h1 := hH.isBinaryClusterTree.two_mul_quartetSupport w
  have h2 := hc.two_mul_quartetSupport w
  linarith

/-- The output `asterDPTree` is optimal, when some binary tree draws its tripartitions from `𝔗`. -/
theorem asterDPTree_isTripOptimal (w : QuartetTree X → ℝ)
    (hne : ∃ T, IsBinaryTree T ∧ tripartitions T ⊆ 𝔗) : IsTripOptimal w 𝔗 (asterDPTree w 𝔗) := by
  obtain ⟨T, hT, hsub⟩ := hne
  obtain ⟨H, hH, -⟩ := IsBinaryTree.exists_isTripTree hT hsub
  exact (isTripTraceback_tripTrace w 𝔗 (tripValue_ne_bot_iff.2 ⟨H, hH⟩)).isTripOptimal

/-! ### The dynamic program over the tripartitions of the initial trees -/

/-- The table of the dynamic program: the tripartitions of the initial trees `𝒮 0, …, 𝒮 (r-1)`. -/
def initialTripartitions {r : ℕ} (𝒮 : Fin r → Finset (Finset X)) : Finset (Finset (Finset X)) :=
  univ.biUnion fun i => tripartitions (𝒮 i)

/-- Each initial tree draws its tripartitions from the table. -/
theorem tripartitions_subset_initialTripartitions {r : ℕ} (𝒮 : Fin r → Finset (Finset X))
    (i : Fin r) : tripartitions (𝒮 i) ⊆ initialTripartitions 𝒮 :=
  fun _ hP => mem_biUnion.2 ⟨i, mem_univ i, hP⟩

/-- **The dynamic program of ASTER** (`aster:dp`). With the tripartitions of binary initial trees
as its table, the tree that backtracking produces (under any rule for breaking ties) is a binary
tree drawing its tripartitions from the initial trees, of largest score among such trees; in
particular its score is at least that of each initial tree. -/
theorem aster_dp {r : ℕ} (𝒮 : Fin r → Finset (Finset X)) (h𝒮 : ∀ i, IsBinaryTree (𝒮 i))
    (h : IsTripTraceback w (initialTripartitions 𝒮) univ R) :
    IsTripOptimal w (initialTripartitions 𝒮) (unroot R) ∧
      ∀ i, quartetSupport w (𝒮 i) ≤ quartetSupport w (unroot R) := by
  have hopt := h.isTripOptimal
  exact ⟨hopt, fun i => hopt.le (𝒮 i) (h𝒮 i) (tripartitions_subset_initialTripartitions 𝒮 i)⟩

/-- With at least one initial tree, backtracking from all the taxa can run, and `asterDPTree` is
such an output. -/
theorem isTripTraceback_asterDP {r : ℕ} (𝒮 : Fin r → Finset (Finset X))
    (h𝒮 : ∀ i, IsBinaryTree (𝒮 i)) (hr : 0 < r) :
    IsTripTraceback w (initialTripartitions 𝒮) univ
      (tripTrace w (initialTripartitions 𝒮) univ) := by
  obtain ⟨H, hH, -⟩ := IsBinaryTree.exists_isTripTree (h𝒮 ⟨0, hr⟩)
    (tripartitions_subset_initialTripartitions 𝒮 ⟨0, hr⟩)
  exact isTripTraceback_tripTrace w _ (tripValue_ne_bot_iff.2 ⟨H, hH⟩)

end Aster
