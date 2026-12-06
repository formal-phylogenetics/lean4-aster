module

public import AstralII.Method.Polytomies

/-!
# ASTRAL-II (Mirarab, Warnow 2015): the score of gene trees with polytomies

S. Mirarab, T. Warnow, *ASTRAL-II: coalescent-based species tree estimation with many hundreds of
taxa and thousands of genes*, Bioinformatics 31(12) (2015) i44–i52, Section 3.3, "Multifurcating
input gene trees", and Eq. (3). Formalized in lean4-astral-ii (namespace `AstralII`), which this
repository requires; the statement below is proved from its theorem there.

A node `M` of degree `d` of a gene tree divides the taxa into `d` parts; ASTRAL-II treats it as the
`C(d, 3)` tripartitions formed by three of its parts, and `QI(N, M)` of Eq. (3) sums ASTRAL's
polynomial in the sizes of the intersections over the ordered triples of distinct parts of `M`
(`Astral.qiNode`). The weight of a tripartition `N = (A₁|A₂|A₃)` is the number of quartet trees of
the gene trees associated with `N`, each counted as many times as the gene trees induce it
(`Phylogenetics.tripartitionWeight` of `Astral.geneWeight`).

* `poly_weight` (`astral-ii:poly:intact`): for unrooted gene trees, binary or not, the weight of a
  tripartition is the sum of `QI(N, M)` over the nodes `M` of the gene trees.

lean4-astral-iii, which this repository requires, states the same result as
`External.MirarabWarnow2015.weight_formula`.
-/

@[expose] public noncomputable section

namespace External.MirarabWarnow2015

open Finset Phylogenetics

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The weights with polytomies in the gene trees** (`astral-ii:poly:intact`, Mirarab, Warnow
2015, Section 3.3: "all the algorithmic assumptions of ASTRAL remain intact, as long as for each
degree `d` node in an input gene tree, we treat it as a collection of `C(d, 3)` tripartitions").
For `k` unrooted gene trees `𝒯`, binary or not, and three pairwise disjoint sets of taxa
`A₁, A₂, A₃`, the quartet trees of the gene trees associated with the tripartition `(A₁|A₂|A₃)`,
each counted with the number of gene trees that induce it, number the sum over the gene trees and
their nodes `M` of `QI((A₁|A₂|A₃), M)` of Eq. (3). `AstralII.poly_intact`. -/
theorem poly_weight {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsUnrootedTree (𝒯 i))
    {A₁ A₂ A₃ : Finset X} (h₁₂ : Disjoint A₁ A₂) (h₁₃ : Disjoint A₁ A₃) (h₂₃ : Disjoint A₂ A₃) :
    tripartitionWeight (Astral.geneWeight 𝒯) A₁ A₂ A₃ =
      ∑ i, ∑ P ∈ Astral.vertices (𝒯 i), (Astral.qiNode A₁ A₂ A₃ P : ℝ) :=
  AstralII.poly_intact 𝒯 h𝒯 h₁₂ h₁₃ h₂₃

end External.MirarabWarnow2015
