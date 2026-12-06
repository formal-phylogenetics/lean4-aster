module

public import Astral.Approach.Theorem2
public import Astral.Approach.Weights

/-!
# ASTRAL (Mirarab et al. 2014): the results that ASTER restates

S. Mirarab, R. Reaz, Md. S. Bayzid, T. Zimmermann, M. S. Swenson, T. Warnow, *ASTRAL: genome-scale
coalescent-based species tree estimation*, Bioinformatics 30(17) (2014) i541–i548, Section 2 and its
Supplementary Material, Section 1. Formalized in lean4-astral (namespace `Astral`), which this
repository requires; each statement below is proved from its theorem there.

* `thm2_quartet` (`astral:thm2:quartet`): under the multispecies coalescent on a binary species
  tree, each quartet tree of the species tree is strictly more probable, as the quartet tree of a
  gene tree, than either alternative (Degnan 2013, through Allman, Degnan, Rhodes 2011). This is
  "the central theorem underpinning" the ASTER tools;
* `thm2_margin` (`astral:thm2:quartet`): almost surely, for all large `k`, each quartet tree of the
  species tree is displayed by more of the first `k` gene trees than either alternative;
* `thm2_exact`, `thm2_default` (`astral:thm2`): ASTRAL, run exactly or in default mode, is a
  statistically consistent estimator of the unrooted species tree;
* `supp_W` (`astral:supp:W`): the weight of a tripartition, from the nodes of the gene trees,
  without listing quartets.
-/

@[expose] public noncomputable section

namespace External.Mirarab2014

open Finset Phylogenetics MeasureTheory Filter Topology
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **The four-taxon theorem behind ASTRAL** (`astral:thm2:quartet`, Mirarab et al. 2014, proof of
Theorem 2). Under the multispecies coalescent on a binary species tree `σ`, each quartet tree `s`
of `σ` has a larger probability, as the quartet tree of a gene tree, than either alternative `r`.
`Astral.quartet_prob_lt`. -/
theorem thm2_quartet {σ : SpeciesTree X} (hσ : σ.IsBinary) {s r : QuartetTree X}
    (hs : Displays (unroot σ.clusters) s) (hr : r ∈ s.alternatives) :
    displayCF (σ.rootedDist id) unroot r < displayCF (σ.rootedDist id) unroot s :=
  Astral.quartet_prob_lt hσ hs hr

/-- **The margins of the gene-tree counts** (`astral:thm2:quartet`, Mirarab et al. 2014, proof of
Theorem 2: each quartet topology of the species tree will "appear with greater frequency"). Almost
surely, for all large `k`, each quartet tree of the binary species tree is displayed by more of the
first `k` gene trees than either alternative. `Astral.ae_eventually_margin`. -/
theorem thm2_margin {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : Astral.IsMSCSample σ P G) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ s r : QuartetTree X, Displays (unroot σ.clusters) s →
      r ∈ s.alternatives →
        Astral.geneWeight (Astral.geneTrees G k ω) r <
          Astral.geneWeight (Astral.geneTrees G k ω) s :=
  Astral.ae_eventually_margin hσ hG

/-- **Theorem 2 of ASTRAL, the exact version** (`astral:thm2`). ASTRAL run exactly is a
statistically consistent estimator of the unrooted species tree topology under the multispecies
coalescent. `Astral.theorem2_exact`. -/
theorem thm2_exact {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : Astral.IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | Astral.Returns (Astral.geneTrees G k ω) Astral.allBipartitions
      (unroot σ.clusters)}) atTop (𝓝 1) :=
  Astral.theorem2_exact hσ hG

/-- **Theorem 2 of ASTRAL, the default mode** (`astral:thm2`). ASTRAL run with the bipartitions of
the input gene trees is a statistically consistent estimator of the unrooted species tree topology
under the multispecies coalescent. `Astral.theorem2_default`. -/
theorem thm2_default {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : Astral.IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | Astral.Returns (Astral.geneTrees G k ω)
      (Astral.defaultBipartitions (Astral.geneTrees G k ω)) (unroot σ.clusters)}) atTop (𝓝 1) :=
  Astral.theorem2_default hσ hG

/-- **The weight of a tripartition, from the nodes of the gene trees** (`astral:supp:W`, Mirarab et
al. 2014, Supplement, Section 1). For binary gene trees and pairwise disjoint sets `A₁, A₂, A₃` of
species, the total weight of the quartet trees associated with `(A₁|A₂|A₃)`, each counted by the
gene trees that display it, is the sum over the nodes `M` of the gene trees of `QI(N, M)`, a
polynomial in the sizes of the intersections of the parts. `Astral.supp_W`. -/
theorem supp_W {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (h𝒯 : ∀ i, IsBinaryTree (𝒯 i))
    {A₁ A₂ A₃ : Finset X} (h₁₂ : Disjoint A₁ A₂) (h₁₃ : Disjoint A₁ A₃) (h₂₃ : Disjoint A₂ A₃) :
    tripartitionWeight (Astral.geneWeight 𝒯) A₁ A₂ A₃ =
      ∑ i, ∑ P ∈ Astral.vertices (𝒯 i), (Astral.qiNode A₁ A₂ A₃ P : ℝ) :=
  Astral.supp_W 𝒯 h𝒯 h₁₂ h₁₃ h₂₃

end External.Mirarab2014
