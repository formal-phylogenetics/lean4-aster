module

public import Aster.Framework.Consistency
public import Aster.Search.Placement
public import Aster.External.ZhangMirarab2022b.Weights
public import Aster.External.ZhangMirarab2022b.Search
public import Aster.External.ZhangMirarab2022b.Consistency

/-!
# wASTRAL and the ASTER search, in the framework of ASTER

Zhang, Nielsen, Mirarab 2025. Introduction: "What connects these methods is that they all optimize
a score that is proved to be statistically consistent under the multi-species coalescent (MSC)
model of incomplete lineage sorting (ILS) for a quartet and is then summed over all quartets".
Section "ASTER": "The underlying search algorithm, called ASTER hereafter and first introduced by
Zhang and Mirarab (2022b) for weighted ASTRAL, ... is comprised of (i) the greedy inference of a set
of initial trees using the sequential placement of species into a growing tree, ...; in addition, a
divide-and-conquer strategy is used to further improve the speed". Section "ASTRAL-IV": "ASTRAL-IV
scales linearly with the number of genes k". Section "Weighted ASTRAL (wASTRAL)": "Zhang and Mirarab
(2022b) introduced the alternative approach of weighting gene trees based on their branch lengths
and/or support values (wASTRAL). By default, wASTRAL utilizes both branch lengths and branch
supports, though it can use each individually".

These claims rest on wASTRAL (Zhang and Mirarab 2022b), whose results are restated in
`Aster.External.ZhangMirarab2022b` from lean4-wastral. A gene tree of wASTRAL
(`Wastral.GeneTreeData`) carries branch lengths and supports. The algorithms `Place`
(`Wastral.placeSpecies`), `NaivePlacement` (`Wastral.naivePlacement`, Algorithm S2) and
`TwoStepPlacement` (`Wastral.twoStepPlacement`, Algorithm S3, the divide-and-conquer) compute the
hybrid weights (5) of the gene trees and return a tree and their number of operations.

* `wastral_score_eq` (`aster:same-strategy`): wASTRAL's score (1) is ASTER's score
  `quartetSupport` for the weights `Σ_G w_G` of the quartet trees;
* `wastral_weights` (`sec-wastral:weights`): the default hybrid weighting uses lengths and supports;
  with the lengths set to `0` it is the weighting by support, with the supports set to `1` the
  weighting by length, and with both ASTRAL's count; `astraliv_score_eq`: on gene trees with all
  the species, the last is ASTRAL's score;
* `wastral_support_isQuartetConsistent`, `wastral_length_isQuartetConsistent`,
  `wastral_length_variable_isQuartetConsistent` (`intro:consistent-sum`): weighting by support,
  under the support model of wASTRAL's Theorem 1, and weighting by length, under the naive and the
  variable-rate models, give scores consistent for each quartet (`Aster.IsQuartetConsistent`);
* `wastral_consistent_support`, `wastral_consistent_length`, `wastral_consistent_length_variable`
  (`intro:consistent-sum`, `sec-wastral:weights`): so, with probability tending to `1`, the species
  tree is the only binary tree of largest score (`Aster.IsQuartetConsistent.tendsto_optimal`), and
  Algorithms S2 and S3 return it (wASTRAL's Remarks 1 and 2). wASTRAL only conjectures the
  consistency of its default, hybrid, weighting (its Remark 1); nothing about it is stated here;
* `aster_placement_optimal`, `aster_placement_round` (`aster:placement`): `Place` is a greedy
  placement (`Aster.IsGreedyPlacement`, by wASTRAL's Theorem 3), and each round of Algorithm S2 is
  greedy sequential placement of its species (`Aster.IsGreedyTree`);
* `aster_search_eq` (`aster:same-strategy`): for each weighting, when the quartet trees of a binary
  tree `S*` outweigh their alternatives, Algorithm S2 returns `S*` (wASTRAL's Theorem 4);
* `astraliv_linear_in_genes` (`astraliv:linear`): the number of operations of Algorithm S2 is at
  most a constant times `k`, the constant depending on the number of rounds, the number of species
  and the height of the gene trees (wASTRAL's Proposition 4);
* `aster_dac` (`aster:dac`): under the same condition, Algorithm S3 returns `S*` and takes
  `O(n^{1.5+ε} k H)` operations with probability at least `1 - δ` (wASTRAL's Theorems 5 and 6).
-/

@[expose] public noncomputable section

namespace Aster

open Finset Phylogenetics MeasureTheory Filter Topology
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### wASTRAL's score and its weights -/

/-- **wASTRAL's objective is a score summed over the induced quartet trees**
(`aster:same-strategy`): "ASTER leverages the same underlying strategy to find the optimal species
tree topology for all these methods". For every weighting `w`, wASTRAL's score (1) of a tree,
`Σ_G Σ_{q ∈ Q(T)} w_G(q)`, is ASTER's score of the tree for the weights `Σ_G w_G(q)` of the quartet
trees: lean4-wastral's `Wastral.score_eq_quartetSupport`, with the weights restricted to all the
species (`PhyloAstral.restrictWeight_univ`). -/
theorem wastral_score_eq (w : Wastral.GeneTreeData X → QuartetTree X → ℝ) {k : ℕ}
    (𝒢 : Fin k → Wastral.GeneTreeData X) (T : Finset (Finset X)) :
    Wastral.score w 𝒢 T = quartetSupport (fun s => ∑ g, w (𝒢 g) s) T := by
  rw [Wastral.score_eq_quartetSupport, PhyloAstral.restrictWeight_univ]

/-- **wASTRAL weights gene trees by their branch lengths and supports** (`sec-wastral:weights`):
"Zhang and Mirarab (2022b) introduced the alternative approach of weighting gene trees based on
their branch lengths and/or support values (wASTRAL). By default, wASTRAL utilizes both branch
lengths and branch supports, though it can use each individually". The default weighting, the
hybrid weights (5), uses both. On the gene trees with all lengths set to `0` its score is the score
weighted by support (3); with all supports set to `1`, the score weighted by length (4); with both,
the unweighted score (2) of ASTRAL (`External.ZhangMirarab2022b.hybrid_special`). -/
theorem wastral_weights {k : ℕ} (𝒢 : Fin k → Wastral.GeneTreeData X) (T : Finset (Finset X)) :
    Wastral.score Wastral.GeneTreeData.weightHybrid (fun g => (𝒢 g).withLengthZero) T =
        Wastral.score Wastral.GeneTreeData.weightSupport 𝒢 T ∧
      Wastral.score Wastral.GeneTreeData.weightHybrid (fun g => (𝒢 g).withSupportOne) T =
        Wastral.score Wastral.GeneTreeData.weightLength 𝒢 T ∧
      Wastral.score Wastral.GeneTreeData.weightHybrid
          (fun g => (𝒢 g).withLengthZero.withSupportOne) T =
        Wastral.score Wastral.GeneTreeData.weightUnweighted 𝒢 T := by
  unfold Wastral.score
  refine ⟨sum_congr rfl fun g _ => ?_, sum_congr rfl fun g _ => ?_, sum_congr rfl fun g _ => ?_⟩
  · rw [(External.ZhangMirarab2022b.hybrid_special (𝒢 g)).1]
  · rw [(External.ZhangMirarab2022b.hybrid_special (𝒢 g)).2.1]
  · rw [(External.ZhangMirarab2022b.hybrid_special (𝒢 g)).2.2]

/-- **ASTRAL-IV's score is the score that the search computes** (`aster:same-strategy`): "ASTER
leverages the same underlying strategy to find the optimal species tree topology for all these
methods", here for ASTRAL-IV, "a re-implementation of ASTRAL that adopts the ASTER algorithm". On
gene trees with all the species, the score (1) for the hybrid weights of the gene trees with all
lengths set to `0` and all supports set to `1`, which the algorithms compute, is ASTRAL's score:
the sum, over the quartet trees of the tree, of the number of gene trees that display them
(`External.ZhangMirarab2022b.hybrid_special`, `External.ZhangMirarab2022b.score_unweighted`). -/
theorem astraliv_score_eq {k : ℕ} (𝒢 : Fin k → Wastral.GeneTreeData X)
    (h𝒢 : ∀ g, (𝒢 g).leafSet = univ) (T : Finset (Finset X)) :
    Wastral.score Wastral.GeneTreeData.weightHybrid
        (fun g => (𝒢 g).withLengthZero.withSupportOne) T =
      Astral.score (fun g => unroot (𝒢 g).tree.clusters) T := by
  rw [(wastral_weights 𝒢 T).2.2]
  exact External.ZhangMirarab2022b.score_unweighted 𝒢 h𝒢 T

/-! ### Consistency for each quartet, and of the scores -/

section Support

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {lab : QuartetTree X → Fin 3 → QuartetTree X} {μ : QuartetTree X → Measure ℝ}
  {θ β : QuartetTree X → ℝ} {p : QuartetTree X → Fin 3 → ℝ}

/-- **wASTRAL-s's score is consistent for each quartet** (`intro:consistent-sum`, for weighting by
support): "a score that is proved to be statistically consistent under the multi-species coalescent
(MSC) model ... for a quartet". Let `S*` be a binary tree, and let the random gene trees `𝒢 ω g`
have support weights (3) that are independent, identically distributed and follow, on every quartet
of `S*`, the MSC+Error+Support model of wASTRAL's Theorem 1 (the multispecies coalescent, then
gene tree error and supports), with parameters in the strict `D`. Then the total support weights of
the quartet trees in the first `k` gene trees are consistent for each quartet: each quartet tree of
`S*` outweighs each alternative with probability tending to `1`
(`External.ZhangMirarab2022b.consistent_DStrict`). -/
theorem wastral_support_isQuartetConsistent (𝒢 : Ω → ℕ → Wastral.GeneTreeData X)
    {S : Finset (Finset X)} (hS : IsBinaryTree S)
    (hw : Wastral.IsIIDWeightSample P fun i ω => (𝒢 ω i).weightSupport)
    (hmodel : Wastral.FollowsSupportModel P (fun i ω => (𝒢 ω i).weightSupport) S lab μ θ β p)
    (hD : (fun s : {s // Displays S s} => Wastral.quartetParams μ θ β s) ∈ Wastral.DStrict _) :
    IsQuartetConsistent P (fun k ω s => ∑ g : Fin k, (𝒢 ω g).weightSupport s) S := by
  have h6 := (External.ZhangMirarab2022b.consistent_DStrict hS hw hmodel hD).2
  refine ⟨fun k s => ?_, fun s hs r hr => ?_⟩
  · exact Finset.measurable_sum _ fun g _ => (measurable_pi_apply s).comp (hw.measurable g)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le h6 tendsto_const_nhds
      (fun k => measure_mono fun ω hω => ?_) fun k => prob_le_one
    have h := hω s hs r hr
    simp only [Wastral.sampleScore] at h
    show ∑ g : Fin k, (𝒢 ω g).weightSupport r < ∑ g : Fin k, (𝒢 ω g).weightSupport s
    rwa [Fin.sum_univ_eq_sum_range (fun i => (𝒢 ω i).weightSupport r),
      Fin.sum_univ_eq_sum_range (fun i => (𝒢 ω i).weightSupport s)]

/-- **wASTRAL-s is statistically consistent** (`intro:consistent-sum`, `sec-wastral:weights`, for
weighting by support): "they all optimize a score that is proved to be statistically consistent
under the multi-species coalescent (MSC) model ... for a quartet and is then summed over all
quartets". Under the hypotheses of `wastral_support_isQuartetConsistent`, on at least four taxa and
gene trees with distinct leaf labels, with probability tending to `1` as the number `k` of genes
grows: the binary tree `S*` is the only binary tree of largest score weighted by support (its score
is wASTRAL's, `wastral_score_eq`), by the framework (`Aster.IsQuartetConsistent.tendsto_optimal`);
Algorithm S2 returns `S*` (`External.ZhangMirarab2022b.rem1_support`); and Algorithm S3 returns
`S*` whenever its subsamples have at least four species
(`External.ZhangMirarab2022b.rem2_support`). The algorithms run on the gene trees with lengths set
to `0`, whose hybrid weights are the support weights. -/
theorem wastral_consistent_support (𝒢 : Ω → ℕ → Wastral.GeneTreeData X)
    (hG : ∀ ω g, (𝒢 ω g).tree.leaves.Nodup) {S : Finset (Finset X)} (hS : IsBinaryTree S)
    (hX : 4 ≤ Fintype.card X)
    (hw : Wastral.IsIIDWeightSample P fun i ω => (𝒢 ω i).weightSupport)
    (hmodel : Wastral.FollowsSupportModel P (fun i ω => (𝒢 ω i).weightSupport) S lab μ θ β p)
    (hD : (fun s : {s // Displays S s} => Wastral.quartetParams μ θ β s) ∈ Wastral.DStrict _) :
    Tendsto (fun k => P {ω | ∀ T, IsWQCOptimal (fun s => ∑ g : Fin k, (𝒢 ω g).weightSupport s) T ↔
        T = S}) atTop (𝓝 1) ∧
      Tendsto (fun k => P {ω | ∀ r, 0 < r → ∀ π : Fin r → List X,
        (∀ i, (π i).Nodup ∧ (π i).toFinset = univ) →
          unroot (Wastral.naivePlacement (fun g : Fin k => (𝒢 ω g).withLengthZero) univ r π).1 =
            S}) atTop (𝓝 1) ∧
      Tendsto (fun k => P {ω | ∀ r, 0 < r → ∀ Ti : Fin r → Finset X, (∀ i, 4 ≤ (Ti i).card) →
        ∀ π : Fin r → ℕ → List X, (∀ i j, (π i j).Nodup ∧ (π i j).toFinset = Ti i) →
          unroot (Wastral.twoStepPlacement (fun g : Fin k => (𝒢 ω g).withLengthZero) univ r Ti
            π).1 = S}) atTop (𝓝 1) :=
  ⟨(wastral_support_isQuartetConsistent 𝒢 hS hw hmodel hD).tendsto_optimal hS,
    (External.ZhangMirarab2022b.rem1_support 𝒢 hG hS hX hw hmodel hD).2,
    External.ZhangMirarab2022b.rem2_support 𝒢 hG hS hw hmodel hD⟩

end Support

section Length

/-- **wASTRAL-bl's score is consistent for each quartet, under the naive model**
(`intro:consistent-sum`, for weighting by length): "a score that is proved to be statistically
consistent under the multi-species coalescent (MSC) model ... for a quartet". Let `σ` be a binary
species tree on at least four taxa, `λ ≥ 0`, and the genes independent with the law of the naive
model on `σ` (the multispecies coalescent, with the coalescent-unit lengths of the gene tree
multiplied by `λ`).
Then the total length weights (4) of the quartet trees in the first `k` gene trees are consistent
for each quartet (`External.ZhangMirarab2022b.rem1_mscNaive`). -/
theorem wastral_length_isQuartetConsistent {lam : ℝ} (hlam : 0 ≤ lam) (σ : SpeciesTree X)
    (hσ : σ.IsBinary) (hX : 4 ≤ Fintype.card X) :
    IsQuartetConsistent (Measure.infinitePi fun _ : ℕ => mscSourcesLaw X)
      (fun k ω s => ∑ g : Fin k, (Wastral.mscNaiveGeneTree lam σ (ω g)).weightLength s)
      (unroot σ.clusters) := by
  have h6 := (External.ZhangMirarab2022b.rem1_mscNaive hlam σ hσ hX).1
  refine ⟨fun k s => ?_, fun s hs r hr => ?_⟩
  · exact Finset.measurable_sum _ fun g _ =>
      (Wastral.measurable_mscNaiveWeight lam σ s).comp (measurable_pi_apply (g : ℕ))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le h6 tendsto_const_nhds
      (fun k => measure_mono fun ω hω => hω s hs r hr) fun k => prob_le_one

/-- **wASTRAL-bl is statistically consistent under the naive model** (`intro:consistent-sum`,
`sec-wastral:weights`, for weighting by length): "they all optimize a score that is proved to be
statistically consistent under the multi-species coalescent (MSC) model ... for a quartet and is
then summed over all quartets". Under the hypotheses of
`wastral_length_isQuartetConsistent`, with probability tending to `1` as the number `k` of genes
grows: the unrooted species tree is the only binary tree of largest score weighted by length, by
the framework (`Aster.IsQuartetConsistent.tendsto_optimal`); Algorithm S2 returns it
(`External.ZhangMirarab2022b.rem1_mscNaive`); and Algorithm S3 returns it whenever its subsamples
have at least four species (`External.ZhangMirarab2022b.rem2_mscNaive`). The algorithms run on the
gene trees with supports set to `1`, whose hybrid weights are the length weights. -/
theorem wastral_consistent_length {lam : ℝ} (hlam : 0 ≤ lam) (σ : SpeciesTree X)
    (hσ : σ.IsBinary) (hX : 4 ≤ Fintype.card X) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => mscSourcesLaw X)
        {ω | ∀ T, IsWQCOptimal
          (fun s => ∑ g : Fin k, (Wastral.mscNaiveGeneTree lam σ (ω g)).weightLength s) T ↔
            T = unroot σ.clusters}) atTop (𝓝 1) ∧
      Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => mscSourcesLaw X)
        {ω | ∀ r, 0 < r → ∀ π : Fin r → List X,
          (∀ i, (π i).Nodup ∧ (π i).toFinset = univ) →
            unroot (Wastral.naivePlacement
              (fun g : Fin k => (Wastral.mscNaiveGeneTree lam σ (ω g)).withSupportOne) univ r
                π).1 = unroot σ.clusters}) atTop (𝓝 1) ∧
      Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => mscSourcesLaw X)
        {ω | ∀ r, 0 < r → ∀ Ti : Fin r → Finset X, (∀ i, 4 ≤ (Ti i).card) →
          ∀ π : Fin r → ℕ → List X, (∀ i j, (π i j).Nodup ∧ (π i j).toFinset = Ti i) →
            unroot (Wastral.twoStepPlacement
              (fun g : Fin k => (Wastral.mscNaiveGeneTree lam σ (ω g)).withSupportOne) univ r Ti
                π).1 = unroot σ.clusters}) atTop (𝓝 1) :=
  ⟨(wastral_length_isQuartetConsistent hlam σ hσ hX).tendsto_optimal
      (SpeciesTree.isBinaryTree_unroot hσ),
    (External.ZhangMirarab2022b.rem1_mscNaive hlam σ hσ hX).2,
    External.ZhangMirarab2022b.rem2_mscNaive hlam σ hσ⟩

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {ρ : Ω' → Wastral.MSCRateField X} {lam ε : ℝ}

/-- **wASTRAL-bl's score is consistent for each quartet, under the variable-rate model**
(`intro:consistent-sum`, for weighting by length): "a score that is proved to be statistically
consistent under the multi-species coalescent (MSC) model ... for a quartet". Let `σ` be a binary
species tree on at least four taxa, and the genes independent, each with its own coalescent and its
own rate field drawn from a law `ν` with mean `λ ≥ 0` and variances at most `ε²`. Then the total
length weights (4) of the quartet trees in the first `k` gene trees are consistent for each quartet
(`External.ZhangMirarab2022b.rem1_mscVariable`). -/
theorem wastral_length_variable_isQuartetConsistent (hlam : 0 ≤ lam) (σ : SpeciesTree X)
    (hσ : σ.IsBinary) (hX : 4 ≤ Fintype.card X) (hρ : Wastral.IsMSCRateLaw ν ρ lam ε) :
    IsQuartetConsistent (Measure.infinitePi fun _ : ℕ => (mscSourcesLaw X).prod ν)
      (fun k ω s => ∑ g : Fin k, (Wastral.mscVariableGeneTree σ ρ (ω g)).weightLength s)
      (unroot σ.clusters) := by
  have h6 := (External.ZhangMirarab2022b.rem1_mscVariable hlam σ hσ hX hρ).1
  refine ⟨fun k s => ?_, fun s hs r hr => ?_⟩
  · exact Finset.measurable_sum _ fun g _ =>
      (Wastral.measurable_mscVariableWeight σ s hρ.measurable).comp (measurable_pi_apply (g : ℕ))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le h6 tendsto_const_nhds
      (fun k => measure_mono fun ω hω => hω s hs r hr) fun k => prob_le_one

/-- **wASTRAL-bl is statistically consistent under the variable-rate model**
(`intro:consistent-sum`, `sec-wastral:weights`, for weighting by length): "they all optimize a score
that is proved to be statistically consistent under the multi-species coalescent (MSC) model ...
for a quartet and is then summed over all quartets". Under the hypotheses of
`wastral_length_variable_isQuartetConsistent`, with probability tending to `1` as the number `k` of
genes grows: the unrooted species tree is the only binary tree of largest score weighted by length,
by the framework (`Aster.IsQuartetConsistent.tendsto_optimal`); Algorithm S2 returns it
(`External.ZhangMirarab2022b.rem1_mscVariable`); and Algorithm S3 returns it whenever its
subsamples have at least four species (`External.ZhangMirarab2022b.rem2_mscVariable`). -/
theorem wastral_consistent_length_variable (hlam : 0 ≤ lam) (σ : SpeciesTree X)
    (hσ : σ.IsBinary) (hX : 4 ≤ Fintype.card X) (hρ : Wastral.IsMSCRateLaw ν ρ lam ε) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => (mscSourcesLaw X).prod ν)
        {ω | ∀ T, IsWQCOptimal
          (fun s => ∑ g : Fin k, (Wastral.mscVariableGeneTree σ ρ (ω g)).weightLength s) T ↔
            T = unroot σ.clusters}) atTop (𝓝 1) ∧
      Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => (mscSourcesLaw X).prod ν)
        {ω | ∀ r, 0 < r → ∀ π : Fin r → List X,
          (∀ i, (π i).Nodup ∧ (π i).toFinset = univ) →
            unroot (Wastral.naivePlacement
              (fun g : Fin k => (Wastral.mscVariableGeneTree σ ρ (ω g)).withSupportOne) univ r
                π).1 = unroot σ.clusters}) atTop (𝓝 1) ∧
      Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => (mscSourcesLaw X).prod ν)
        {ω | ∀ r, 0 < r → ∀ Ti : Fin r → Finset X, (∀ i, 4 ≤ (Ti i).card) →
          ∀ π : Fin r → ℕ → List X, (∀ i j, (π i j).Nodup ∧ (π i j).toFinset = Ti i) →
            unroot (Wastral.twoStepPlacement
              (fun g : Fin k => (Wastral.mscVariableGeneTree σ ρ (ω g)).withSupportOne) univ r Ti
                π).1 = unroot σ.clusters}) atTop (𝓝 1) :=
  ⟨(wastral_length_variable_isQuartetConsistent hlam σ hσ hX hρ).tendsto_optimal
      (SpeciesTree.isBinaryTree_unroot hσ),
    (External.ZhangMirarab2022b.rem1_mscVariable hlam σ hσ hX hρ).2,
    External.ZhangMirarab2022b.rem2_mscVariable hlam σ hσ hρ⟩

end Length

/-! ### The search -/

/-- The score of ASTER for the total hybrid weights, on the species `L`, is wASTRAL's score of a
tree on the species `L`. -/
theorem subScore_eq_treeScore {k : ℕ} (𝒢 : Fin k → Wastral.GeneTreeData X) (L : Finset X)
    (R : Finset (Finset X)) :
    subScore (fun s => ∑ g, (𝒢 g).weightHybrid s) L R = Wastral.treeScore 𝒢 L R := by
  rw [Wastral.treeScore_eq_quartetSupport]
  unfold subScore quartetSupport PhyloAstral.restrictWeight Displays
  refine sum_congr rfl fun s _ => ?_
  by_cases h1 : s.taxa ⊆ L <;> by_cases h2 : ∃ V ∈ R, V ∩ s.taxa ∈ s.val <;> simp [h1, h2]

/-- **`Place` is a greedy placement** (`aster:placement`): "(i) the greedy inference of a set of
initial trees using the sequential placement of species into a growing tree". Let `R` be a rooted
binary tree on the species `L_S`, `i ∉ L_S` a new species, and the gene trees have distinct leaf
labels, every species of `L_S` and `i` being a leaf of some gene tree. The tree that `Place`
(wASTRAL's Algorithm S1) returns is `R` with `i` placed on an edge where the score of the new tree
is the largest, for the total hybrid weights of the gene trees (wASTRAL's Theorem 3,
`External.ZhangMirarab2022b.thm3`). The other weightings are hybrid weights of modified gene trees
(`wastral_weights`). -/
theorem aster_placement_optimal {k : ℕ} {𝒢 : Fin k → Wastral.GeneTreeData X}
    (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) {LS : Finset X} {R : Finset (Finset X)} {i : X}
    (hR : IsBinaryClusterTree univ LS R) (hi : i ∉ LS)
    (hcov : ∀ j ∈ insert i LS, ∃ g, j ∈ (𝒢 g).leafSet) :
    IsGreedyPlacement (fun s => ∑ g, (𝒢 g).weightHybrid s) LS R i
      (Wastral.placeSpecies 𝒢 R LS i).tree := by
  have hL : LS ∪ {i} = insert i LS := by rw [Finset.insert_eq, Finset.union_comm]
  obtain ⟨hmem, -, hopt⟩ := External.ZhangMirarab2022b.thm3 hG hR hi (hL ▸ hcov)
  obtain ⟨U, hU, he⟩ := Finset.mem_image.1 hmem
  refine ⟨U, hU, he.symm, fun U' hU' => ?_⟩
  rw [subScore_eq_treeScore, subScore_eq_treeScore, ← hL]
  exact hopt _ (Finset.mem_image_of_mem (fun U => PhyloAstral.place R U i) hU')

/-- On fewer than four species every tree has score `0`. -/
theorem subScore_eq_zero_of_card_lt (w : QuartetTree X → ℝ) {Y : Finset X}
    (R : Finset (Finset X)) (hY : Y.card < 4) : subScore w Y R = 0 := by
  refine sum_eq_zero fun s _ => ite_eq_right fun h => ?_
  have := card_le_card h.1
  rw [s.card_taxa] at this
  omega

/-- The first three placements of a round: the tree `((a, b), c)` on three species is greedy. -/
theorem isGreedyTree_threeLeafTree (w : QuartetTree X → ℝ) {a b c : X} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    IsGreedyTree w [c, b, a] {a, b, c} (Wastral.threeLeafTree a b c) := by
  have h1 : IsGreedyTree w [b, a] (insert b {a}) (PhyloAstral.place {{a}} {a} b) :=
    .step (.single a) (by simpa using hab.symm)
      ⟨{a}, mem_singleton_self _, rfl, fun U' hU' => by rw [mem_singleton.1 hU']⟩
  have hU : insert b {a} ∈ PhyloAstral.place {{a}} {a} b := by simp [PhyloAstral.place]
  have hc : c ∉ insert b ({a} : Finset X) := by simp [hac.symm, hbc.symm]
  have h3 : (insert c (insert b ({a} : Finset X))).card < 4 :=
    Finset.card_le_three.trans_lt (by norm_num)
  have h2 := IsGreedyTree.step h1 hc
    ⟨insert b {a}, hU, rfl, fun U' _ => by
      rw [subScore_eq_zero_of_card_lt w _ h3, subScore_eq_zero_of_card_lt w _ h3]⟩
  have eY : insert c (insert b ({a} : Finset X)) = {a, b, c} := by
    rw [pair_comm b a, insert_comm c a, pair_comm c b]
  have eR : PhyloAstral.place (PhyloAstral.place {{a}} {a} b) (insert b {a}) c =
      Wastral.threeLeafTree a b c := by
    have hba : ¬ insert b ({a} : Finset X) ⊆ {b} := fun h => hab (mem_singleton.1 (h (by simp)))
    have hab' : ¬ insert b ({a} : Finset X) ⊆ {a} :=
      fun h => hab (mem_singleton.1 (h (by simp))).symm
    simp only [PhyloAstral.place, image_singleton, subset_refl, ite_true, image_insert, hba, hab',
      ite_false, eY]
    unfold Wastral.threeLeafTree
    rw [pair_comm b a]
    ext V
    simp only [mem_insert, mem_singleton]
    constructor <;> rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true]
  rwa [eY, eR] at h2

/-- Lines 6-7 of Algorithm S2 are greedy placements, one after the other. -/
theorem isGreedyTree_placeAll {k : ℕ} {𝒢 : Fin k → Wastral.GeneTreeData X}
    (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) :
    ∀ (rest : List X) (ρ : Wastral.RoundState X) (l : List X),
      IsGreedyTree (fun s => ∑ g, (𝒢 g).weightHybrid s) l ρ.taxa ρ.tree →
      (∀ x ∈ ρ.taxa, ∃ g, x ∈ (𝒢 g).leafSet) → (∀ x ∈ rest, ∃ g, x ∈ (𝒢 g).leafSet) →
      rest.Nodup → (∀ x ∈ rest, x ∉ ρ.taxa) →
      IsGreedyTree (fun s => ∑ g, (𝒢 g).weightHybrid s) (rest.reverse ++ l)
        (Wastral.placeAll 𝒢 ρ rest).taxa (Wastral.placeAll 𝒢 ρ rest).tree
  | [], ρ, l, h, _, _, _, _ => h
  | j :: rest, ρ, l, h, hρ, hcov, hnd, hdis => by
    obtain ⟨hj, hnd'⟩ := List.nodup_cons.1 hnd
    have hjρ : j ∉ ρ.taxa := hdis j List.mem_cons_self
    have hcov' : ∀ x ∈ insert j ρ.taxa, ∃ g, x ∈ (𝒢 g).leafSet := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact hcov x List.mem_cons_self
      · exact hρ x hx
    have hstep := IsGreedyTree.step h hjρ
      (aster_placement_optimal hG h.isBinaryClusterTree hjρ hcov')
    have ih := isGreedyTree_placeAll hG rest
      ⟨(Wastral.placeSpecies 𝒢 ρ.tree ρ.taxa j).tree, insert j ρ.taxa,
        (Wastral.placeSpecies 𝒢 ρ.tree ρ.taxa j).table,
        ρ.cost + (Wastral.placeSpecies 𝒢 ρ.tree ρ.taxa j).cost⟩ (j :: l) hstep hcov'
      (fun x hx => hcov x (List.mem_cons_of_mem j hx)) hnd' (fun x hx hx' => by
        rcases mem_insert.1 hx' with rfl | hx'
        · exact hj hx
        · exact hdis x (List.mem_cons_of_mem j hx) hx')
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih

/-- **Each round of Algorithm S2 is greedy sequential placement** (`aster:placement`): "(i) the
greedy inference of a set of initial trees using the sequential placement of species into a
growing tree". For an order `π` of at least three distinct species, each a leaf of some gene tree
(the gene trees having distinct leaf labels), the tree of the round of Algorithm S2 in the order `π`
(the tree on the first three species, then `Place` for each of the others) is a greedy tree of ASTER
(`Aster.IsGreedyTree`) on the species of `π`, placed in the order of `π`, for the total hybrid
weights of the gene trees: each species is placed where the score of the new tree is the largest
(`aster_placement_optimal`; on three species every tree has score `0`). -/
theorem aster_placement_round {k : ℕ} {𝒢 : Fin k → Wastral.GeneTreeData X}
    (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) {π : List X} (hπ : 3 ≤ π.length) (hnd : π.Nodup)
    (hcov : ∀ j ∈ π, ∃ g, j ∈ (𝒢 g).leafSet) :
    IsGreedyTree (fun s => ∑ g, (𝒢 g).weightHybrid s) π.reverse π.toFinset
      (Wastral.naiveRound 𝒢 π).tree := by
  rcases π with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp at hπ
  · simp at hπ
  · simp at hπ
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hab, hac, har⟩, ⟨hbc, hbr⟩, hcr, hnd⟩ := hnd
  have h0 := isGreedyTree_threeLeafTree (fun s => ∑ g, (𝒢 g).weightHybrid s) hab hac hbc
  have h := isGreedyTree_placeAll hG rest ⟨Wastral.threeLeafTree a b c, {a, b, c}, fun _ => none, 0⟩
    [c, b, a] h0
    (fun x hx => hcov x (by
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp))
    (fun x hx => hcov x (by simp [hx]))
    hnd (fun x hx hx' => by
      simp only [mem_insert, mem_singleton] at hx'
      rcases hx' with rfl | rfl | rfl
      · exact har hx
      · exact hbr hx
      · exact hcr hx)
  have e := h.toFinset_eq.1
  rw [← e] at h
  have hl : rest.reverse ++ [c, b, a] = (a :: b :: c :: rest).reverse := by simp
  rw [hl, List.toFinset_reverse] at h
  exact h

/-- **The search returns the species tree under dominance, for each weighting**
(`aster:same-strategy`): "The underlying search algorithm, called ASTER hereafter and first
introduced by Zhang and Mirarab (2022b) for weighted ASTRAL", and "ASTER leverages the same
underlying strategy to find the optimal species tree topology for all these methods". Let the gene
trees have distinct leaf labels, and `S*` be a binary tree on at least four species. For the hybrid
weights, the support weights, the length weights and ASTRAL's unweighted count, if the total weights
of the quartet trees of `S*` exceed those of their alternatives (`Aster.Dominates`, wASTRAL's
condition (6)), then Algorithm S2, on the gene trees with lengths set to `0`, supports set to `1`,
or both, returns `S*`, for every number `r ≥ 1` of rounds and all shuffles (wASTRAL's Theorem 4,
`External.ZhangMirarab2022b.thm4`, `External.ZhangMirarab2022b.thm4_weighting`). -/
theorem aster_search_eq {k : ℕ} {𝒢 : Fin k → Wastral.GeneTreeData X}
    (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) {Sstar : Finset (Finset X)} (hS : IsBinaryTree Sstar)
    (hX : 4 ≤ Fintype.card X) {r : ℕ} (hr : 0 < r) (π : Fin r → List X)
    (hπ : ∀ i, (π i).Nodup ∧ (π i).toFinset = univ) :
    (Dominates (fun s => ∑ g, (𝒢 g).weightHybrid s) Sstar →
        unroot (Wastral.naivePlacement 𝒢 univ r π).1 = Sstar) ∧
      (Dominates (fun s => ∑ g, (𝒢 g).weightSupport s) Sstar →
        unroot (Wastral.naivePlacement (fun g => (𝒢 g).withLengthZero) univ r π).1 = Sstar) ∧
      (Dominates (fun s => ∑ g, (𝒢 g).weightLength s) Sstar →
        unroot (Wastral.naivePlacement (fun g => (𝒢 g).withSupportOne) univ r π).1 = Sstar) ∧
      (Dominates (fun s => ∑ g, (𝒢 g).weightUnweighted s) Sstar →
        unroot (Wastral.naivePlacement (fun g => (𝒢 g).withLengthZero.withSupportOne) univ r
          π).1 = Sstar) :=
  ⟨fun h6 => External.ZhangMirarab2022b.thm4 hG hS h6 hX hr π hπ,
    fun h6 => External.ZhangMirarab2022b.thm4_weighting _ _
      (fun G => ⟨(External.ZhangMirarab2022b.hybrid_special G).1, rfl⟩) hG hS h6 hX hr π hπ,
    fun h6 => External.ZhangMirarab2022b.thm4_weighting _ _
      (fun G => ⟨(External.ZhangMirarab2022b.hybrid_special G).2.1, rfl⟩) hG hS h6 hX hr π hπ,
    fun h6 => External.ZhangMirarab2022b.thm4_weighting _ _
      (fun G => ⟨(External.ZhangMirarab2022b.hybrid_special G).2.2, rfl⟩) hG hS h6 hX hr π hπ⟩

/-- **The search scales linearly with the number of genes** (`astraliv:linear`): "ASTRAL-IV scales
linearly with the number of genes k". On the species `T`, each of them a leaf of some of the `k`
gene trees, all of height at most `H`, Algorithm S2 with `r` rounds takes at most
`C k` operations, with `C = r |T|² (log |T| + 1) (11 (H + 1) + 16)` independent of `k` and of the
gene trees (wASTRAL's Proposition 4, `External.ZhangMirarab2022b.prop4`: at most
`r |T|² (log |T| + 1) (11 Σ_G (H_G + 1) + 16)`). The bound holds for any lengths and supports of
the gene trees, so for those of ASTRAL-IV, with lengths `0` and supports `1`
(`astraliv_score_eq`). It counts placement and the dynamic program; the NNI step of the ASTER
search, which comes from ASTRAL-Pro 2, is not counted (the report, E2 and E3). -/
theorem astraliv_linear_in_genes {k : ℕ} (𝒢 : Fin k → Wastral.GeneTreeData X) {T : Finset X}
    (hcov : ∀ j ∈ T, ∃ g, j ∈ (𝒢 g).leafSet) {H : ℕ}
    (hH : ∀ g, Wastral.treeHeight (𝒢 g).tree ≤ H) (r : ℕ) (π : Fin r → List X)
    (hπ : ∀ i, (π i).Nodup ∧ (π i).toFinset = T) :
    ((Wastral.naivePlacement 𝒢 T r π).2 : ℝ) ≤
      (r * T.card ^ 2 * (Real.log T.card + 1) * (11 * (H + 1) + 16)) * k := by
  have h := External.ZhangMirarab2022b.prop4 𝒢 hcov r π hπ
  set A : ℝ := r * T.card ^ 2 * (Real.log T.card + 1) with hA
  have hA0 : 0 ≤ A := by
    have := Real.log_natCast_nonneg T.card
    positivity
  have hS : ∑ g, ((Wastral.treeHeight (𝒢 g).tree : ℝ) + 1) ≤ k * (H + 1) := by
    have := sum_le_sum fun g (_ : g ∈ univ) =>
      (by exact_mod_cast Nat.add_le_add_right (hH g) 1 :
        (Wastral.treeHeight (𝒢 g).tree : ℝ) + 1 ≤ H + 1)
    rwa [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rcases T.eq_empty_or_nonempty with hT | ⟨j, hj⟩
  · have hA' : A = 0 := by simp [hA, hT]
    rw [hA'] at h ⊢
    simpa using h
  · obtain ⟨g, -⟩ := hcov j hj
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fin.pos g).ne'
    calc ((Wastral.naivePlacement 𝒢 T r π).2 : ℝ)
        ≤ A * (11 * ∑ g, ((Wastral.treeHeight (𝒢 g).tree : ℝ) + 1) + 16) := h
      _ ≤ A * (11 * (k * (H + 1)) + 16 * k) := by
          apply mul_le_mul_of_nonneg_left _ hA0
          linarith
      _ = A * (11 * (H + 1) + 16) * k := by ring

/-- **The divide-and-conquer strategy** (`aster:dac`): "in addition, a divide-and-conquer strategy
is used to further improve the speed". For all `ε > 0`, `δ > 0` and numbers `r ≥ 1` of rounds,
there are `C` and `N` such that for every instance on `n ≥ N` species whose gene trees have distinct
leaf labels and in which the total hybrid weights of the quartet trees of a binary tree `S*` exceed
those of their alternatives (`Aster.Dominates`, wASTRAL's condition (6)): Algorithm S3 returns `S*`
for all subsamples with at least four species and all shuffles (wASTRAL's Theorem 6,
`External.ZhangMirarab2022b.thm6`), and with probability at least `1 - δ` over the subsamples it
takes at most `C r n^{1.5+ε} Σ_G (H_G + 1)` operations, so `O(n^{1.5+ε} k H)` for `k` gene trees of
height at most `H` (wASTRAL's Theorem 5, `External.ZhangMirarab2022b.thm5`). Algorithm S2 has the
bound `O(r k H n² log n)` (`astraliv_linear_in_genes`). -/
theorem aster_dac {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {r : ℕ} (hr : 0 < r) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ (k : ℕ) (𝒢 : Fin k → Wastral.GeneTreeData (Fin n))
      (Sstar : Finset (Finset (Fin n))), (∀ g, (𝒢 g).tree.leaves.Nodup) → IsBinaryTree Sstar →
        Dominates (fun s => ∑ g, (𝒢 g).weightHybrid s) Sstar →
        (∀ Ti : Fin r → Finset (Fin n), (∀ i, 4 ≤ (Ti i).card) →
          ∀ π : Fin r → ℕ → List (Fin n), (∀ i j, (π i j).Nodup ∧ (π i j).toFinset = Ti i) →
            unroot (Wastral.twoStepPlacement 𝒢 univ r Ti π).1 = Sstar) ∧
        1 - δ ≤ Wastral.roundsProb n r (fun Ti => ∀ π : Fin r → ℕ → List (Fin n),
          (∀ i j, (π i j).Nodup ∧ (π i j).toFinset = Ti i) →
          ((Wastral.twoStepPlacement 𝒢 univ r Ti π).2 : ℝ) ≤
            C * r * (n : ℝ) ^ ((3 : ℝ) / 2 + ε) *
              ∑ g, ((Wastral.treeHeight (𝒢 g).tree : ℝ) + 1)) := by
  obtain ⟨C, N, h⟩ := External.ZhangMirarab2022b.thm5 hε hδ r
  exact ⟨C, N, fun n hn k 𝒢 Sstar hG hS h6 =>
    ⟨fun Ti hTi π hπ => External.ZhangMirarab2022b.thm6 hG hS h6 hr Ti hTi π hπ,
      h n hn k 𝒢 Sstar hG hS h6⟩⟩

end Aster
