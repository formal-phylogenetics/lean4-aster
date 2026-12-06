module

public import Aster.Search.Algorithm
public import Aster.External.ZhangEtAl2020.Score
public import Aster.External.ZhangEtAl2020.Consistency

/-!
# ASTRAL-Pro: its score in the framework of ASTER

Zhang, Nielsen, Mirarab 2025, Section "ASTRAL-Pro-3": "Its main conceptual difference from ASTRAL
is that it tags internal nodes of gene trees as either duplication or (putatively) speciation and
uses these tags to discount quartets resulting from paralogous copies; it also avoids
double-counting multiple quartets that originated from the same speciation event, followed by
subsequent duplications. Since ASTRAL-Pro2, the tool has been re-implemented using the ASTER
algorithm, resulting in significantly reduced memory consumption and runtime (Zhang and Mirarab
2022a)." And: "for single-copy inputs with no support, while ASTRAL-Pro can be run if the input
trees are fully resolved, we recommend that users continue to use ASTRAL-IV, which can handle
polytomies".

ASTRAL-Pro (Zhang et al. 2020) scores a species tree `T` by the per-locus quartet score
`AstralPro.plScore 𝒢 T`: in each gene tree, the number of equivalence classes of speciation-driven
quartets (SQs) whose tree on species matches `T`. A quartet of genes counts only if the least common
ancestor of any three of its genes is a speciation, and the SQs with the same species and the same
anchor LCA count once together.

The weight `astralProWeight 𝒢 s` of a quartet tree `s` of species is the number of these classes,
over all gene trees, whose tree on species is `s` (`sqClassesOn`).

* `plScore_eq_quartetSupport` (`astralpro:aster`): for every binary tree `T`, the per-locus quartet
  score of `T` is `quartetSupport (astralProWeight 𝒢) T`, the score that the ASTER search
  maximizes; `isMLQSTOptimal_iff_isWQCOptimal`: the MLQST problem is the weighted quartet consensus
  problem for these weights;
* `astralpro_aster_search` (`astralpro:aster`, with `aster:dp`): so the tree that the ASTER search
  returns on these weights is a binary tree drawing its tripartitions from its initial trees, of
  largest per-locus quartet score among such trees, and of score at least that of each initial
  tree;
* `sqClassesOn_disjoint` (`astralpro:score`): in a tagged gene tree, a class of SQs counts toward
  one quartet tree only (Proposition 1), so the multiple quartets of one class, which come from the
  same speciation event followed by duplications, add one to the score;
* `astralpro_score_from_nodes` (`astralpro:score`, `intro:no-enumeration`): the score of a binary
  tree is the sum of the weights `w_pro` of its nodes (Lemma 4), and `w_pro` sums a polynomial in
  the sizes of intersections over the speciation nodes of the gene trees only: the score is
  computed without listing quartets, and the tags discount the duplication nodes;
* `astralpro_single_copy` (`astralpro:single-copy`): on gene trees with only speciations in which
  every species has a gene, ASTRAL-Pro's score of a binary tree is ASTRAL's, the dynamic program of
  ASTER has the same optima with both weights, and ASTRAL-Pro and ASTRAL return the same trees
  (Claim 2);
* `astralpro_consistency_gdl`, `astralpro_consistency_msc` (`intro:consistent-sum`, for
  ASTRAL-Pro): ASTRAL-Pro is statistically consistent under the model of gene duplication and loss
  (Theorem 2), which has no incomplete lineage sorting, and under the multispecies coalescent for
  single-copy gene trees, on which it is ASTRAL.
-/

@[expose] public noncomputable section

namespace Aster

open Finset Phylogenetics MeasureTheory Filter Topology
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### The weights of ASTRAL-Pro -/

omit [Fintype X] in
/-- The sides of the splits of a quartet tree `s = ab|cd`, as an unrooted tree on its four taxa: the
sets of one and of three of its taxa (the sides of its pendant edges), and its two cherries. -/
def quartetTreeSides (s : QuartetTree X) : Finset (Finset X) :=
  (s.taxa.powerset.filter fun B => #B = 1 ∨ #B = 3) ∪ s.val

/-- The classes of SQs of the gene tree `G` whose tree on species is the quartet tree `s`: the pairs
`(α_G(Q), ψ_G(Q))` (species, anchor LCA) of the SQs `Q` on the four species of `s` such that the
sides of the splits of `Ω(G|Q)`, genes replaced by species, are those of `s`. -/
def sqClassesOn (G : AstralPro.GeneTree X) (s : QuartetTree X) :
    Finset (Finset X × Finset (Fin G.m)) :=
  (G.sqs.filter fun Q => G.species Q = s.taxa ∧ G.geneSides Q = quartetTreeSides s).image
    fun Q => (G.species Q, G.anchorLCA Q)

/-- **The weights of ASTRAL-Pro.** The weight of a quartet tree `s` of species is the number of
classes of SQs of the gene trees `𝒢` whose tree on species is `s`. -/
def astralProWeight {k : ℕ} (𝒢 : Fin k → AstralPro.GeneTree X) (s : QuartetTree X) : ℝ :=
  ∑ i, (#(sqClassesOn (𝒢 i) s) : ℝ)

omit [Fintype X] in
/-- The cherries of a quartet tree are the sides of two of its taxa. -/
theorem quartetTreeSides_filter_card_two (s : QuartetTree X) :
    (quartetTreeSides s).filter (fun B => #B = 2) = s.val := by
  ext B
  simp only [quartetTreeSides, mem_filter, mem_union, mem_powerset]
  constructor
  · rintro ⟨(⟨-, h | h⟩ | h), h2⟩
    · omega
    · omega
    · exact h
  · intro h
    exact ⟨Or.inr h, s.card_of_mem h⟩

omit [Fintype X] in
/-- A quartet tree is determined by the sides of its splits. -/
theorem quartetTreeSides_injective : Function.Injective (quartetTreeSides (X := X)) := by
  intro s s' h
  apply Subtype.ext
  rw [← quartetTreeSides_filter_card_two s, h, quartetTreeSides_filter_card_two]

/-- **The tree that an unrooted tree induces on four species.** If the unrooted tree `U` displays
the quartet tree `s`, the sides of the splits of the tree that `U` induces on the four taxa of `s`
(the traces of the sides of `U` that cut them) are those of `s`. -/
theorem speciesSides_eq_quartetTreeSides {U : Finset (Finset X)} (hU : IsUnrootedTree U)
    {s : QuartetTree X} (hd : Displays U s) :
    AstralPro.speciesSides U s.taxa = quartetTreeSides s := by
  have hq : #s.taxa = 4 := s.card_taxa
  have hX : 2 ≤ Fintype.card X := by
    have := card_le_univ s.taxa
    omega
  have hSF := hU.isSplitFamily hX
  -- a side `A` with the trace `B` on the taxa of `s`
  have mk : ∀ {A B : Finset X}, A ∈ U → A ∩ s.taxa = B → B.Nonempty →
      (s.taxa \ A).Nonempty → B ∈ AstralPro.speciesSides U s.taxa :=
    fun {A B} hA he hne hne' => mem_image.2 ⟨A, mem_filter.2 ⟨hA, he ▸ hne, hne'⟩, he⟩
  ext B
  constructor
  · intro hB
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hB
    obtain ⟨hAU, hne, hne'⟩ := mem_filter.1 hA
    have hcard : #(A ∩ s.taxa) + #(s.taxa \ A) = 4 := by
      rw [← hq, inter_comm]
      exact card_inter_add_card_sdiff s.taxa A
    have h1 := card_pos.2 hne
    have h1' := card_pos.2 hne'
    by_cases h2 : #(A ∩ s.taxa) = 2
    · -- a cherry: the quartet tree it defines is displayed, so it is `s`
      refine mem_union_right _ ?_
      have he := hU.displays_unique (displays_quartetOfCherry hAU hq h2) hd
        (by rw [quartetOfCherry_taxa])
      rw [← he]
      simp
    · exact mem_union_left _ (mem_filter.2 ⟨mem_powerset.2 inter_subset_right, by omega⟩)
  · intro hB
    rcases mem_union.1 hB with hB | hB
    · obtain ⟨hBq, h13⟩ := mem_filter.1 hB
      have hBq := mem_powerset.1 hBq
      have hcard : #B + #(s.taxa \ B) = 4 := by
        rw [← hq, add_comm]
        exact card_sdiff_add_card_eq_card hBq
      rcases h13 with h1 | h3
      · -- a pendant edge
        obtain ⟨x, rfl⟩ := card_eq_one.1 h1
        have hxq : x ∈ s.taxa := hBq (mem_singleton_self x)
        exact mk (hSF.singleton_mem x) (singleton_inter_of_mem hxq) (singleton_nonempty x)
          (card_pos.1 (by omega))
      · -- the complement of a pendant edge
        obtain ⟨x, hx⟩ := card_eq_one.1 (show #(s.taxa \ B) = 1 by omega)
        have hxq : x ∈ s.taxa := (mem_sdiff.1 (hx ▸ mem_singleton_self x : x ∈ s.taxa \ B)).1
        refine mk (hSF.compl_mem _ (hSF.singleton_mem x)) ?_ (card_pos.1 (by omega))
          ⟨x, mem_sdiff.2 ⟨hxq, by simp⟩⟩
        rw [inter_comm, ← sdiff_eq_inter_compl, ← hx, Finset.sdiff_sdiff_eq_self hBq]
    · -- a cherry of `s`: the trace of the side displaying `s`, or of its complement
      obtain ⟨A, hA, hAs⟩ := hd
      have hpair := s.eq_pair_of_mem hAs
      have hc2 : #(A ∩ s.taxa) = 2 := s.card_of_mem hAs
      have hcard : #(A ∩ s.taxa) + #(s.taxa \ A) = 4 := by
        rw [← hq, inter_comm]
        exact card_inter_add_card_sdiff s.taxa A
      rw [hpair] at hB
      rcases mem_insert.1 hB with rfl | hB
      · exact mk hA rfl (card_pos.1 (by omega)) (card_pos.1 (by omega))
      · rw [mem_singleton.1 hB, sdiff_inter_self_right]
        refine mk (hSF.compl_mem A hA) ?_ (card_pos.1 (by omega)) ?_
        · rw [inter_comm, ← sdiff_eq_inter_compl]
        · rw [sdiff_compl, inter_comm]
          exact card_pos.1 (by omega)

/-- **A quartet of genes matches a binary tree exactly when its tree on species is the quartet tree
of the binary tree.** For a quartet `Q` of genes on four species, `Ω(G|Q) ≅ T|α_G(Q)` exactly when
the tree on species of `Q` is a quartet tree that `T` displays. -/
theorem matches_iff_exists_displays (G : AstralPro.GeneTree X) {T : Finset (Finset X)}
    (hT : IsBinaryTree T) {Q : Finset (Fin G.m)} (hQ : #(G.species Q) = 4) :
    G.Matches T Q ↔
      ∃ s, Displays T s ∧ G.species Q = s.taxa ∧ G.geneSides Q = quartetTreeSides s := by
  unfold AstralPro.GeneTree.Matches
  constructor
  · intro h
    obtain ⟨s, hs, hd⟩ := hT.exists_displays hQ
    have hsq : s.taxa = G.species Q := mem_treesOn.1 hs
    refine ⟨s, hd, hsq.symm, ?_⟩
    rw [h, ← hsq, speciesSides_eq_quartetTreeSides hT.isUnrootedTree hd]
  · rintro ⟨s, hd, hsq, h⟩
    rw [h, hsq, speciesSides_eq_quartetTreeSides hT.isUnrootedTree hd]

/-- **The score of one gene tree.** The per-locus quartet score of a binary tree `T` with respect to
one gene tree is the sum, over the quartet trees `s` that `T` displays, of the number of classes of
SQs whose tree on species is `s`. -/
theorem geneTree_plScore_eq_sum (G : AstralPro.GeneTree X) {T : Finset (Finset X)}
    (hT : IsBinaryTree T) :
    (G.plScore T : ℝ) = ∑ s ∈ univ.filter (fun s => Displays T s), (#(sqClassesOn G s) : ℝ) := by
  have hU := hT.isUnrootedTree
  -- the classes matching `T` are those of the quartet trees that `T` displays
  have himage : (G.sqs.filter (G.Matches T)).image (fun Q => (G.species Q, G.anchorLCA Q)) =
      (univ.filter fun s => Displays T s).biUnion (sqClassesOn G) := by
    ext c
    simp only [sqClassesOn, mem_image, mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨Q, ⟨hQ, hM⟩, rfl⟩
      obtain ⟨s, hd, hsq, hsides⟩ :=
        (matches_iff_exists_displays G hT (mem_filter.1 hQ).2.2.1).1 hM
      exact ⟨s, hd, Q, ⟨hQ, hsq, hsides⟩, rfl⟩
    · rintro ⟨s, hd, Q, ⟨hQ, hsq, hsides⟩, rfl⟩
      exact ⟨Q, ⟨hQ, (matches_iff_exists_displays G hT (mem_filter.1 hQ).2.2.1).2
        ⟨s, hd, hsq, hsides⟩⟩, rfl⟩
  -- a class determines the four species, on which `T` displays one quartet tree
  have hdisj : ((univ.filter fun s => Displays T s : Finset (QuartetTree X)) :
      Set (QuartetTree X)).PairwiseDisjoint (sqClassesOn G) := by
    intro s hs s' hs' hne
    refine disjoint_left.2 fun c hc hc' => hne ?_
    obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hc
    obtain ⟨Q', hQ', he⟩ := mem_image.1 hc'
    have h1 := (mem_filter.1 hQ).2.1
    have h2 := (mem_filter.1 hQ').2.1
    have ht : s.taxa = s'.taxa := by
      rw [← h1, ← h2]
      exact (congrArg Prod.fst he).symm
    exact hU.displays_unique (mem_filter.1 (mem_coe.1 hs)).2 (mem_filter.1 (mem_coe.1 hs')).2 ht
  unfold AstralPro.GeneTree.plScore
  rw [himage, card_biUnion hdisj, Nat.cast_sum]

/-! ### ASTRAL-Pro's score is a score of ASTER -/

/-- **ASTRAL-Pro's objective is a score summed over the induced quartet trees** (`astralpro:aster`:
"Since ASTRAL-Pro2, the tool has been re-implemented using the ASTER algorithm"). For any gene
trees `𝒢` and every binary tree `T`, the per-locus quartet score of `T` is the score that the ASTER
search maximizes, `quartetSupport (astralProWeight 𝒢) T`: the weight of a quartet tree of species
is the number of classes of SQs whose tree on species it is. -/
theorem plScore_eq_quartetSupport {k : ℕ} (𝒢 : Fin k → AstralPro.GeneTree X)
    {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    (AstralPro.plScore 𝒢 T : ℝ) = quartetSupport (astralProWeight 𝒢) T := by
  unfold AstralPro.plScore quartetSupport astralProWeight
  rw [Nat.cast_sum, ← sum_filter]
  simp_rw [geneTree_plScore_eq_sum _ hT]
  exact sum_comm

/-- **The MLQST problem is weighted quartet consensus** (`astralpro:aster`). A tree is an optimal
solution of ASTRAL-Pro's MLQST problem exactly when it is a binary tree of largest score
`quartetSupport (astralProWeight 𝒢)`. -/
theorem isMLQSTOptimal_iff_isWQCOptimal {k : ℕ} (𝒢 : Fin k → AstralPro.GeneTree X)
    (T : Finset (Finset X)) :
    AstralPro.IsMLQSTOptimal 𝒢 T ↔ IsWQCOptimal (astralProWeight 𝒢) T := by
  constructor
  · rintro ⟨hT, hle⟩
    refine ⟨hT, fun T' hT' => ?_⟩
    rw [← plScore_eq_quartetSupport 𝒢 hT, ← plScore_eq_quartetSupport 𝒢 hT']
    exact_mod_cast hle T' hT'
  · rintro ⟨hT, hle⟩
    refine ⟨hT, fun T' hT' => ?_⟩
    have h := hle T' hT'
    rw [← plScore_eq_quartetSupport 𝒢 hT, ← plScore_eq_quartetSupport 𝒢 hT'] at h
    exact_mod_cast h

/-- **The ASTER search on ASTRAL-Pro's weights** (`astralpro:aster`, with `aster:dp`). For initial
trees `𝒮 0, …, 𝒮 (r-1)` built by placement and improved by moves on the weights `astralProWeight 𝒢`,
the tree that the dynamic program over their tripartitions produces, under any rule for breaking
ties, is a binary tree drawing its tripartitions from the initial trees, of largest per-locus
quartet score among such trees, and its per-locus quartet score is at least that of each initial
tree. -/
theorem astralpro_aster_search {k : ℕ} (𝒢 : Fin k → AstralPro.GeneTree X) {r : ℕ}
    {𝒮 : Fin r → Finset (Finset X)} (h𝒮 : ∀ i, IsInitialTree (astralProWeight 𝒢) (𝒮 i))
    {R : Finset (Finset X)}
    (hR : IsTripTraceback (astralProWeight 𝒢) (initialTripartitions 𝒮) univ R) :
    IsBinaryTree (unroot R) ∧ tripartitions (unroot R) ⊆ initialTripartitions 𝒮 ∧
      (∀ T, IsBinaryTree T → tripartitions T ⊆ initialTripartitions 𝒮 →
        AstralPro.plScore 𝒢 T ≤ AstralPro.plScore 𝒢 (unroot R)) ∧
      ∀ i, AstralPro.plScore 𝒢 (𝒮 i) ≤ AstralPro.plScore 𝒢 (unroot R) := by
  obtain ⟨hopt, hinit⟩ := aster_search h𝒮 hR
  have hRb := hopt.isBinaryTree
  refine ⟨hRb, hopt.subset, fun T hT hsub => ?_, fun i => ?_⟩
  · have h := hopt.le T hT hsub
    rw [← plScore_eq_quartetSupport 𝒢 hT, ← plScore_eq_quartetSupport 𝒢 hRb] at h
    exact_mod_cast h
  · have h := hinit i
    rw [← plScore_eq_quartetSupport 𝒢 (h𝒮 i).isBinaryTree,
      ← plScore_eq_quartetSupport 𝒢 hRb] at h
    exact_mod_cast h

/-! ### The tags and the classes -/

omit [Fintype X] in
/-- **A class of SQs counts toward one quartet tree** (`astralpro:score`: ASTRAL-Pro "avoids
double-counting multiple quartets that originated from the same speciation event, followed by
subsequent duplications"). In a tagged gene tree, equivalent SQs (same species, same anchor LCA)
have the same tree on species (Proposition 1, `External.ZhangEtAl2020.prop1_unrooted`), so the
classes counted for distinct quartet trees are distinct: each class adds one to the weight of a
single quartet tree, however many SQs it holds. -/
theorem sqClassesOn_disjoint {G : AstralPro.GeneTree X} (hG : G.IsTagged) {s s' : QuartetTree X}
    (hne : s ≠ s') : Disjoint (sqClassesOn G s) (sqClassesOn G s') := by
  refine disjoint_left.2 fun c hc hc' => hne ?_
  obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hc
  obtain ⟨Q', hQ', he⟩ := mem_image.1 hc'
  obtain ⟨hQs, -, hQt⟩ := mem_filter.1 hQ
  obtain ⟨hQs', -, hQt'⟩ := mem_filter.1 hQ'
  have heq : G.Equivalent Q' Q := ⟨(Prod.ext_iff.1 he).1, (Prod.ext_iff.1 he).2⟩
  have h := External.ZhangEtAl2020.prop1_unrooted hG (mem_filter.1 hQs').2 (mem_filter.1 hQs).2 heq
  rw [hQt, hQt'] at h
  exact (quartetTreeSides_injective h).symm

/-- **ASTRAL-Pro's score from the nodes** (`astralpro:score`, and `intro:no-enumeration` for
ASTRAL-Pro: "they optimize this sum without ever listing or enumerating all quartets"). For tagged
gene trees, the score `quartetSupport (astralProWeight 𝒢)` of a binary tree is the sum of the
weights `w_pro` of its nodes (Lemma 4, `External.ZhangEtAl2020.lemma4`); at a node with parts `P₁`,
`P₂`, `P₃`, `w_pro` is the sum, over the internal nodes `w` of the gene trees tagged as speciations,
of `QI_pro(P, M_w)`, a polynomial in the sizes of the intersections of the parts with the species
below the two children of `w` and the species `M₃` of the genes outside `w` whose last common
ancestor with `w` is a speciation (formula (3), which Lemma 2 counts). The duplication nodes
contribute nothing. -/
theorem astralpro_score_from_nodes {k : ℕ} (𝒢 : Fin k → AstralPro.GeneTree X)
    (h𝒢 : ∀ i, (𝒢 i).IsTagged) :
    (∀ T, IsBinaryTree T →
      quartetSupport (astralProWeight 𝒢) T = ∑ P ∈ tripartitions T, AstralPro.wProNode 𝒢 P) ∧
    ∀ P₁ P₂ P₃ : Finset X, P₁ ≠ P₂ → P₁ ≠ P₃ → P₂ ≠ P₃ →
      AstralPro.wProNode 𝒢 {P₁, P₂, P₃} =
        ∑ i, ∑ w ∈ (𝒢 i).internal with (𝒢 i).spec w = true,
          AstralPro.qiPro P₁ P₂ P₃ ((𝒢 i).species ((𝒢 i).left w))
            ((𝒢 i).species ((𝒢 i).right w)) ((𝒢 i).outerSpecies w) := by
  refine ⟨fun T hT => ?_, fun P₁ P₂ P₃ h₁₂ h₁₃ h₂₃ => ?_⟩
  · rw [← plScore_eq_quartetSupport 𝒢 hT, External.ZhangEtAl2020.lemma4 𝒢 h𝒢 hT]
  · rw [External.ZhangEtAl2020.wProNode_eq 𝒢 h₁₂ h₁₃ h₂₃]
    unfold AstralPro.wPro
    refine sum_congr rfl fun i _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun w _ => ?_
    by_cases hs : (𝒢 i).spec w = true
    · simp [hs, AstralPro.GeneTree.qiProNode]
    · simp [hs]

/-! ### Single-copy gene trees -/

/-- **On single-copy gene trees, ASTRAL-Pro is ASTRAL** (`astralpro:single-copy`: "for single-copy
inputs with no support, while ASTRAL-Pro can be run if the input trees are fully resolved, we
recommend that users continue to use ASTRAL-IV"). For tagged gene trees with only speciation nodes
in which every species has a gene, so that each species has exactly one gene:
* the score of ASTRAL-Pro of every binary tree is that of ASTRAL-IV, `quartetSupport` of the
  gene-tree counts of the unrooted gene trees on species
  (`External.ZhangEtAl2020.plScore_eq_score`);
* so the dynamic program of ASTER has the same optimal trees with both weights, on every table of
  tripartitions;
* and ASTRAL-Pro and ASTRAL return the same trees on every set of bipartitions (Claim 2,
  `External.ZhangEtAl2020.claim2`). -/
theorem astralpro_single_copy {k : ℕ} (𝒢 : Fin k → AstralPro.GeneTree X)
    (h𝒢 : ∀ i, (𝒢 i).IsTagged) (hS : ∀ i, (𝒢 i).OnlySpeciations)
    (hb : ∀ i, Function.Surjective (𝒢 i).label) :
    (∀ T, IsBinaryTree T → quartetSupport (astralProWeight 𝒢) T =
        quartetSupport (Astral.geneWeight fun i => (𝒢 i).speciesTree) T) ∧
      (∀ (𝔗 : Finset (Finset (Finset X))) T, IsTripOptimal (astralProWeight 𝒢) 𝔗 T ↔
        IsTripOptimal (Astral.geneWeight fun i => (𝒢 i).speciesTree) 𝔗 T) ∧
      ∀ (𝒳 : Finset (Finset (Finset X))) T, AstralPro.IsProOutput 𝒢 𝒳 T ↔
        Astral.IsAstralOutput (fun i => (𝒢 i).speciesTree) 𝒳 T := by
  have hw : ∀ T, IsBinaryTree T → quartetSupport (astralProWeight 𝒢) T =
      quartetSupport (Astral.geneWeight fun i => (𝒢 i).speciesTree) T := fun T hT => by
    rw [← plScore_eq_quartetSupport 𝒢 hT, External.ZhangEtAl2020.plScore_eq_score 𝒢 h𝒢 hS hb hT]
    rfl
  refine ⟨hw, fun 𝔗 T => ⟨fun h => ⟨h.isBinaryTree, h.subset, fun T' hT' hs => ?_⟩,
    fun h => ⟨h.isBinaryTree, h.subset, fun T' hT' hs => ?_⟩⟩,
    fun 𝒳 T => External.ZhangEtAl2020.claim2 𝒢 h𝒢 hS hb T⟩
  · rw [← hw T' hT', ← hw T h.isBinaryTree]
    exact h.le T' hT' hs
  · rw [hw T' hT', hw T h.isBinaryTree]
    exact h.le T' hT' hs

/-! ### Statistical consistency -/

/-- **ASTRAL-Pro is consistent under gene duplication and loss** (`intro:consistent-sum`, for
ASTRAL-Pro: ASTER says that every tool optimizes "a score that is proved to be statistically
consistent under the multi-species coalescent"; what Zhang et al. 2020 prove for ASTRAL-Pro, Theorem
2, is consistency under the model of gene duplication and loss, which has no incomplete lineage
sorting). Under the GDL model, with correctly rooted and tagged gene trees, the probability that the
unrooted species tree is the only binary tree of largest score `quartetSupport (astralProWeight 𝒢)`
tends to `1` (`External.ZhangEtAl2020.thm2`, through `isMLQSTOptimal_iff_isWQCOptimal`), and so does
the probability that ASTRAL-Pro with all bipartitions returns it
(`External.ZhangEtAl2020.thm2_returns`). -/
theorem astralpro_consistency_gdl (M : AstralPro.GDLModel X) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : ℕ → Ω → AstralPro.History}
    (hH : AstralProChallenge.IsGDLSample M P H) :
    Tendsto (fun k => P {ω | ∀ T, IsWQCOptimal (astralProWeight (AstralPro.gdlTrees M H k ω)) T ↔
      T = unroot M.σ.clusters}) atTop (𝓝 1) ∧
    Tendsto (fun k => P {ω | AstralPro.ProReturns (AstralPro.gdlTrees M H k ω)
      Astral.allBipartitions (unroot M.σ.clusters)}) atTop (𝓝 1) := by
  refine ⟨?_, External.ZhangEtAl2020.thm2_returns M hH⟩
  simp_rw [← isMLQSTOptimal_iff_isWQCOptimal]
  exact External.ZhangEtAl2020.thm2 M hH

/-- **ASTRAL-Pro under the multispecies coalescent** (`intro:consistent-sum`, for ASTRAL-Pro). Zhang
et al. 2020 prove ASTRAL-Pro consistent under the multispecies coalescent only for single-copy gene
trees, where it is ASTRAL: for independent gene trees under the multispecies coalescent on a binary
species tree, each given with one gene per species and every node tagged as a speciation, the
probability that ASTRAL-Pro with all bipartitions returns the unrooted species tree tends to `1`
(`External.ZhangEtAl2020.consistent_msc`). -/
theorem astralpro_consistency_msc {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : Astral.IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | AstralPro.ProReturns
      (fun i : Fin k => AstralPro.GeneTree.ofSpeciesTree (G i ω)) Astral.allBipartitions
      (unroot σ.clusters)}) atTop (𝓝 1) :=
  External.ZhangEtAl2020.consistent_msc hσ hG

end Aster
