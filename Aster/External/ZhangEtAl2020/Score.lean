module

public import AstralPro.Score.Lemmas
public import AstralPro.Algorithm.Theorem1
public import AstralPro.Algorithm.Claim2

/-!
# ASTRAL-Pro (Zhang et al. 2020): the score and the algorithm that ASTER restates

C. Zhang, C. Scornavacca, E. K. Molloy, S. Mirarab, *ASTRAL-Pro: Quartet-Based Species-Tree
Inference despite Paralogy*, Mol. Biol. Evol. 37(11) (2020) 3292–3307, Materials and Methods, with
its Supplementary Material and the corrigendum of 2021. Formalized in lean4-astral-pro (namespace
`AstralPro`), which this repository requires; each statement below is proved from its theorem
there.

A gene tree (`AstralPro.GeneTree`) is a rooted binary tree on the genes `Fin m`, each labelled by
its species, with its internal nodes tagged as speciations or duplications
(`AstralPro.GeneTree.IsTagged`). Its speciation-driven quartets (SQs, `AstralPro.GeneTree.IsSQ`)
are the quartets of genes on four species in which the least common ancestor of any three genes is
a speciation; two SQs are equivalent when they have the same species and the same anchor LCA
(`AstralPro.GeneTree.Equivalent`). The per-locus quartet score `q(S, 𝒢)` of a species tree
(`AstralPro.plScore`) counts, in each gene tree, the equivalence classes of SQs whose tree on
species matches the species tree.

* `prop1` (`astral-pro:prop1`), `prop1_unrooted` (`astral-pro:prop1:unrooted`): equivalent SQs
  have the same tree on species, rooted and unrooted;
* `lemma2` (`astral-pro:lemma2`): at a speciation node `w`, the number of classes of SQs mapped from
  left to a tripartition `P` is `QI_pro(P, M_w)`, formula (3);
* `lemma4` (`astral-pro:lemma4`): the per-locus quartet score of a binary species tree is the sum of
  the weights `w_pro` of its nodes; `wProNode_eq` (`astral-pro:lemma4`): the weight of a node is
  `w_pro` of its tripartition, in any numbering of the parts;
* `thm1` (`astral-pro:thm1`): with all bipartitions, ASTRAL-Pro returns a tree, and every tree it
  can return solves the MLQST problem;
* `plScore_eq_score` (`astral-pro:sc:reduce`): on gene trees with only speciations in which every
  species has a gene, the per-locus quartet score is ASTRAL's quartet score;
* `claim2` (`astral-pro:claim2`): on such gene trees, ASTRAL-Pro and ASTRAL return the same trees.
-/

@[expose] public noncomputable section

namespace External.ZhangEtAl2020

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- **Proposition 1** (`astral-pro:prop1`). Equivalent SQs `Q₁`, `Q₂` of a tagged gene tree have the
same tree on species: the rooted trees `Ω(G|Q₁)` and `Ω(G|Q₂)`, genes replaced by their species,
have the same clusters. `AstralPro.GeneTree.prop1`. -/
theorem prop1 {G : AstralPro.GeneTree X} (hG : G.IsTagged) {Q₁ Q₂ : Finset (Fin G.m)}
    (h₁ : G.IsSQ Q₁) (h₂ : G.IsSQ Q₂) (h : G.Equivalent Q₁ Q₂) :
    G.speciesClusters Q₁ = G.speciesClusters Q₂ :=
  AstralPro.GeneTree.prop1 hG h₁ h₂ h

omit [Fintype X] in
/-- **Proposition 1, unrooted** (`astral-pro:prop1:unrooted`). Equivalent SQs of a tagged gene tree
have the same unrooted tree on species: the sides of the splits of `Ω(G|Q₁)` and `Ω(G|Q₂)`, as sets
of species, are the same, so that one matches a species tree exactly when the other does.
`AstralPro.GeneTree.geneSides_eq_of_equivalent`. -/
theorem prop1_unrooted {G : AstralPro.GeneTree X} (hG : G.IsTagged) {Q₁ Q₂ : Finset (Fin G.m)}
    (h₁ : G.IsSQ Q₁) (h₂ : G.IsSQ Q₂) (h : G.Equivalent Q₁ Q₂) :
    G.geneSides Q₁ = G.geneSides Q₂ :=
  AstralPro.GeneTree.geneSides_eq_of_equivalent hG h₁ h₂ h

/-- **Lemma 2** (`astral-pro:lemma2`, formula (3)). At a speciation node `w` of a tagged gene tree
`G`, with left child `w₁` and right child `w₂`, and for a tripartition `P = (P₁|P₂|P₃)` of the
species, the number of classes of SQs with anchor LCA `w` mapped from left to `P`, counted by their
sets of species, is `QI_pro(P, M_w)`, a polynomial in the sizes of the intersections of the parts
of `P` with `M_w = (α_G(w₁)|α_G(w₂)|M₃)`. `AstralPro.GeneTree.lemma2`. -/
theorem lemma2 {G : AstralPro.GeneTree X} (hG : G.IsTagged) {w : Finset (Fin G.m)}
    (hw : w ∈ G.internal) (hs : G.spec w = true) {P₁ P₂ P₃ : Finset X}
    (hP : AstralPro.IsTripartition P₁ P₂ P₃) :
    (#((univ.filter (G.MapsLeft w {P₁, P₂, P₃})).image G.species) : ℝ) =
      G.qiProNode P₁ P₂ P₃ w :=
  AstralPro.GeneTree.lemma2 hG hw hs hP

/-- **Lemma 4** (`astral-pro:lemma4`). For tagged gene trees `𝒢`, the per-locus quartet score of a
binary species tree `T` is the sum of the weights `w_pro` of its nodes:
`q(S, 𝒢) = Σ_{P ∈ P(S)} w_pro(P)`, where `w_pro(P)` sums `QI_pro(P, M_w)` over the speciation nodes
`w` of the gene trees. `AstralPro.lemma4`. -/
theorem lemma4 {k : ℕ} (𝒢 : Fin k → AstralPro.GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged)
    {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    (AstralPro.plScore 𝒢 T : ℝ) = ∑ P ∈ Astral.vertices T, AstralPro.wProNode 𝒢 P :=
  AstralPro.lemma4 𝒢 h𝒢 hT

omit [Fintype X] in
/-- **The weight of a node in Lemma 4** (`astral-pro:lemma4`). On a node with three distinct parts
`P₁`, `P₂`, `P₃`, the weight `w_pro` of the node (the average over the six numberings of its parts)
is `w_pro(P₁|P₂|P₃)`, which does not depend on the numbering. `AstralPro.wProNode_eq`. -/
theorem wProNode_eq {k : ℕ} (𝒢 : Fin k → AstralPro.GeneTree X) {P₁ P₂ P₃ : Finset X}
    (h₁₂ : P₁ ≠ P₂) (h₁₃ : P₁ ≠ P₃) (h₂₃ : P₂ ≠ P₃) :
    AstralPro.wProNode 𝒢 {P₁, P₂, P₃} = AstralPro.wPro 𝒢 P₁ P₂ P₃ :=
  AstralPro.wProNode_eq 𝒢 h₁₂ h₁₃ h₂₃

/-- **Theorem 1** (`astral-pro:thm1`). With all the bipartitions of the species, ASTRAL-Pro
(ASTRAL's dynamic program with the weights `w_pro`) returns a tree, and every tree it can return,
whatever the rule for breaking ties, is an optimal solution of the MLQST problem: a binary tree with
the largest per-locus quartet score. `AstralPro.theorem1`. -/
theorem thm1 [Nonempty X] {k : ℕ} (𝒢 : Fin k → AstralPro.GeneTree X)
    (h𝒢 : ∀ i, (𝒢 i).IsTagged) :
    (∃ T, AstralPro.IsProOutput 𝒢 Astral.allBipartitions T) ∧
      ∀ T, AstralPro.IsProOutput 𝒢 Astral.allBipartitions T → AstralPro.IsMLQSTOptimal 𝒢 T :=
  AstralPro.theorem1 𝒢 h𝒢

/-- **The MQSST objective** (`astral-pro:sc:reduce`, with Claim 2). For tagged gene trees with only
speciation nodes in which every species has a gene, the per-locus quartet score of a binary tree is
ASTRAL's quartet score of it with respect to the unrooted gene trees on species.
`AstralPro.plScore_eq_score`. -/
theorem plScore_eq_score {k : ℕ} (𝒢 : Fin k → AstralPro.GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged)
    (hS : ∀ i, (𝒢 i).OnlySpeciations) (hb : ∀ i, Function.Surjective (𝒢 i).label)
    {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    (AstralPro.plScore 𝒢 T : ℝ) = Astral.score (fun i => (𝒢 i).speciesTree) T :=
  AstralPro.plScore_eq_score 𝒢 h𝒢 hS hb hT

/-- **Claim 2** (`astral-pro:claim2`). For tagged gene trees with only speciation nodes in which
every species has a gene, ASTRAL-Pro and ASTRAL, run on the same bipartitions `𝒳`, return the same
trees: a tree is an output of one, under some rule for breaking ties, exactly when it is an output
of the other. `AstralPro.claim2`. -/
theorem claim2 {k : ℕ} (𝒢 : Fin k → AstralPro.GeneTree X) (h𝒢 : ∀ i, (𝒢 i).IsTagged)
    (hS : ∀ i, (𝒢 i).OnlySpeciations) (hb : ∀ i, Function.Surjective (𝒢 i).label)
    {𝒳 : Finset (Finset (Finset X))} (T : Finset (Finset X)) :
    AstralPro.IsProOutput 𝒢 𝒳 T ↔ Astral.IsAstralOutput (fun i => (𝒢 i).speciesTree) 𝒳 T :=
  AstralPro.claim2 𝒢 h𝒢 hS hb T

end External.ZhangEtAl2020
