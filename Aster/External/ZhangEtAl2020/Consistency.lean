module

public import AstralPro.GDL.Theorem2
public import AstralPro.Consistency.MSC

/-!
# ASTRAL-Pro (Zhang et al. 2020): the statistical consistency that ASTER restates

C. Zhang, C. Scornavacca, E. K. Molloy, S. Mirarab, *ASTRAL-Pro: Quartet-Based Species-Tree
Inference despite Paralogy*, Mol. Biol. Evol. 37(11) (2020) 3292–3307, section "Statistical
Consistency", with its Supplementary Material. Formalized in lean4-astral-pro (namespace
`AstralPro`), which this repository requires; each statement below is proved from its theorem
there.

The model of gene duplication and loss (GDL, Arvestad et al. 2009) is a birth-death process of the
genes of a family along the edges of a rooted binary species tree (`AstralPro.GDLModel`); its
input to the method is the observed gene tree of each family, correctly rooted and tagged
(`AstralPro.GDLModel.obs`), for independent families conditioned on survival
(`AstralProChallenge.IsGDLSample`, `AstralPro.gdlTrees`). The model has no incomplete lineage
sorting.

* `prop3` (`astral-pro:prop3`): under GDL, every SQ of an observed gene tree has the topology of the
  species tree;
* `thm2` (`astral-pro:thm2`): under GDL, the solution of the MLQST problem is a statistically
  consistent estimator of the unrooted species tree;
* `thm2_returns` (`astral-pro:thm2:returns`): under GDL, the probability that ASTRAL-Pro with all
  bipartitions returns the unrooted species tree tends to `1`;
* `consistent_msc` (`astral-pro:sc:msc`): under the multispecies coalescent, for single-copy gene
  trees tagged as speciations, the same holds: ASTRAL-Pro is then ASTRAL (Claim 2), which is
  consistent (Mirarab et al. 2014).
-/

@[expose] public noncomputable section

namespace External.ZhangEtAl2020

open Finset Phylogenetics MeasureTheory Filter Topology

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Proposition 3** (`astral-pro:prop3`). Under the GDL model `M`, the observed gene tree of every
history `h` of positive conditional probability is a tagged tree, and each of its SQs has the
topology of the species tree: its tree on species matches the unrooted species tree.
`AstralPro.GDLModel.prop3`. -/
theorem prop3 (M : AstralPro.GDLModel X) {h : AstralPro.History} (hh : M.condLaw h ≠ 0) :
    (M.obs h).IsTagged ∧
      ∀ Q ∈ (M.obs h).sqs, (M.obs h).Matches (unroot M.σ.clusters) Q :=
  M.prop3 hh

/-- **Theorem 2** (`astral-pro:thm2`). Under the GDL model, the solution of the MLQST problem is a
statistically consistent estimator of the species tree for correctly rooted and tagged gene trees:
the probability that the unrooted species tree is the only optimal solution for the first `k` gene
families tends to `1`. `AstralPro.theorem2`. -/
theorem thm2 (M : AstralPro.GDLModel X) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℕ → Ω → AstralPro.History}
    (hH : AstralProChallenge.IsGDLSample M P H) :
    Tendsto (fun k => P {ω | ∀ T, AstralPro.IsMLQSTOptimal (AstralPro.gdlTrees M H k ω) T ↔
      T = unroot M.σ.clusters}) atTop (𝓝 1) :=
  AstralPro.theorem2 M hH

/-- **Theorem 2, ASTRAL-Pro** (`astral-pro:thm2:returns`, with Theorem 1). Under the GDL model, the
probability that ASTRAL-Pro with all bipartitions returns the unrooted species tree, whatever its
rule for breaking ties, tends to `1`. `AstralPro.theorem2_returns`. -/
theorem thm2_returns (M : AstralPro.GDLModel X) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℕ → Ω → AstralPro.History}
    (hH : AstralProChallenge.IsGDLSample M P H) :
    Tendsto (fun k => P {ω | AstralPro.ProReturns (AstralPro.gdlTrees M H k ω)
      Astral.allBipartitions (unroot M.σ.clusters)}) atTop (𝓝 1) :=
  AstralPro.theorem2_returns M hH

/-- **Consistency under the multispecies coalescent** (`astral-pro:sc:msc`). For independent gene
trees under the multispecies coalescent on a binary species tree `σ`, each given to ASTRAL-Pro with
one gene per species and every node tagged as a speciation (`AstralPro.GeneTree.ofSpeciesTree`), the
probability that ASTRAL-Pro with all bipartitions returns the unrooted species tree tends to `1`.
`AstralPro.consistent_msc`. -/
theorem consistent_msc {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : Astral.IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | AstralPro.ProReturns
      (fun i : Fin k => AstralPro.GeneTree.ofSpeciesTree (G i ω)) Astral.allBipartitions
      (unroot σ.clusters)}) atTop (𝓝 1) :=
  AstralPro.consistent_msc hσ hG

end External.ZhangEtAl2020
