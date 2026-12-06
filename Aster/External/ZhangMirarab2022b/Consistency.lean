module

public import Wastral.Support.Remark1
public import Wastral.Length.MSCTimes.Remark1

/-!
# wASTRAL (Zhang, Mirarab 2022b): the consistency of the weighted scores and of the search

C. Zhang, S. Mirarab, *Weighting by Gene Tree Uncertainty Improves Accuracy of Quartet-based Species
Trees*, Molecular Biology and Evolution 39(12) (2022) msac215,
[doi:10.1093/molbev/msac215](https://doi.org/10.1093/molbev/msac215), Theorem 1 and its proof in
the supplement, Remarks 1 and 2. Formalized in lean4-wastral (namespace `Wastral`), which this
repository requires; each statement below is proved from its theorem there.

Weighting by support (wASTRAL-s) is consistent under the MSC+Error+Support model
(`Wastral.FollowsSupportModel`): independent, identically distributed genes whose support weights
follow, on every quartet of the species tree, the multispecies coalescent with gene tree error and
supports, with parameters `(θ, ᾱ, σ_α, β)` for which Proposition 1 guarantees a positive expected
gap (the strict set `D`, `Wastral.DStrict`). Weighting by length (wASTRAL-bl) is consistent under
the naive model (`Wastral.mscNaiveGeneTree`: the coalescent-unit lengths of the true gene tree
multiplied by `λ`) and under the variable-rate model (`Wastral.mscVariableGeneTree`: rates drawn
from a law with mean `λ`), on any number of taxa. The paper only conjectures the consistency of the
hybrid weighting (wASTRAL-h, Remark 1); nothing about it is stated here.

* `thm1_consistency` (`wastral:thm:1`): on the strict `D'`, the parameters are in the strict `D`,
  and with probability tending to `1` the species tree is the unique optimum of the score and
  satisfies condition (6); `consistent_DStrict` (`wastral:thm:1`, `wastral:rem:1`): the same on the
  strict `D`;
* `rem1_support`, `rem2_support` (`wastral:rem:1`, `wastral:rem:2`): for wASTRAL-s on gene trees,
  condition (6) holds, and Algorithms S2 and S3 return the species tree, with probability tending
  to `1`;
* `rem1_mscNaive`, `rem2_mscNaive`, `rem1_mscVariable`, `rem2_mscVariable` (`wastral:rem:1`,
  `wastral:rem:2`): the same for wASTRAL-bl under the naive and the variable-rate models.
-/

@[expose] public noncomputable section

namespace External.ZhangMirarab2022b

open Finset Phylogenetics Filter Topology MeasureTheory
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Weighting by support -/

section Support

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Theorem 1, consistency** (`wastral:thm:1`). Let `S*` be a binary tree and let the weights `w`
of independent, identically distributed genes follow the support model on every quartet of `S*`.
If the parameters of every quartet are in the strict `D'` (Proposition 1 guarantees unweighted
ASTRAL a positive expected gap), then they are in the strict `D`, and with probability tending to
`1` as the number `k` of genes grows, `S*` is the unique optimum of the score weighted by support
(3) and satisfies condition (6). `Wastral.theorem1_consistency`. -/
theorem thm1_consistency {P : Measure Ω} [IsProbabilityMeasure P] {S : Finset (Finset X)}
    (hS : IsBinaryTree S) {w : ℕ → Ω → QuartetTree X → ℝ} (hw : Wastral.IsIIDWeightSample P w)
    {lab : QuartetTree X → Fin 3 → QuartetTree X} {μ : QuartetTree X → Measure ℝ}
    {θ β : QuartetTree X → ℝ} {p : QuartetTree X → Fin 3 → ℝ}
    (hmodel : Wastral.FollowsSupportModel P w S lab μ θ β p)
    (hD' : (fun s : {s // Displays S s} => Wastral.quartetParams μ θ β s) ∈
      Wastral.DprimeStrict _) :
    (fun s : {s // Displays S s} => Wastral.quartetParams μ θ β s) ∈ Wastral.DStrict _ ∧
      Tendsto (fun k => P {ω | Wastral.IsUniqueOptimum (Wastral.sampleScore w k ω) S}) atTop
        (𝓝 1) ∧
      Tendsto (fun k => P {ω | Wastral.Condition6 (Wastral.sampleScore w k ω) S}) atTop (𝓝 1) :=
  Wastral.theorem1_consistency hS hw hmodel hD'

/-- **wASTRAL-s is consistent on the strict `D`** (`wastral:thm:1`, `wastral:rem:1`). Let `S*` be a
binary tree and let the weights `w` of independent, identically distributed genes follow the
support model on every quartet of `S*`. If the parameters of every quartet are in the strict `D`
(Proposition 1 guarantees wASTRAL-s a positive expected gap), then with probability tending to `1`
as the number `k` of genes grows, `S*` is the unique optimum of the score weighted by support (3)
and satisfies condition (6). `Wastral.consistent_of_DStrict`. -/
theorem consistent_DStrict {P : Measure Ω} [IsProbabilityMeasure P] {S : Finset (Finset X)}
    (hS : IsBinaryTree S) {w : ℕ → Ω → QuartetTree X → ℝ} (hw : Wastral.IsIIDWeightSample P w)
    {lab : QuartetTree X → Fin 3 → QuartetTree X} {μ : QuartetTree X → Measure ℝ}
    {θ β : QuartetTree X → ℝ} {p : QuartetTree X → Fin 3 → ℝ}
    (hmodel : Wastral.FollowsSupportModel P w S lab μ θ β p)
    (hD : (fun s : {s // Displays S s} => Wastral.quartetParams μ θ β s) ∈ Wastral.DStrict _) :
    Tendsto (fun k => P {ω | Wastral.IsUniqueOptimum (Wastral.sampleScore w k ω) S}) atTop
        (𝓝 1) ∧
      Tendsto (fun k => P {ω | Wastral.Condition6 (Wastral.sampleScore w k ω) S}) atTop (𝓝 1) :=
  Wastral.consistent_of_DStrict hS hw hmodel hD

/-- **Remark 1 for wASTRAL-s** (`wastral:rem:1`). Let `S*` be a binary tree on at least four taxa,
and let the random gene trees `𝒢 ω g` have distinct leaf labels and support weights (3) that are
independent, identically distributed and follow the support model on every quartet of `S*` with
parameters in the strict `D`. As the number `k` of genes grows, the probability that the support
weights of the first `k` gene trees satisfy condition (6) tends to `1`, and so does the probability
that Algorithm S2, run on these gene trees with lengths set to `0`, returns `S*` for every number
of rounds and all shuffles. `Wastral.remark1_support`. -/
theorem rem1_support {P : Measure Ω} [IsProbabilityMeasure P]
    (𝒢 : Ω → ℕ → Wastral.GeneTreeData X) (hG : ∀ ω g, (𝒢 ω g).tree.leaves.Nodup)
    {S : Finset (Finset X)} (hS : IsBinaryTree S) (hX : 4 ≤ Fintype.card X)
    (hw : Wastral.IsIIDWeightSample P fun i ω => (𝒢 ω i).weightSupport)
    {lab : QuartetTree X → Fin 3 → QuartetTree X} {μ : QuartetTree X → Measure ℝ}
    {θ β : QuartetTree X → ℝ} {p : QuartetTree X → Fin 3 → ℝ}
    (hmodel : Wastral.FollowsSupportModel P (fun i ω => (𝒢 ω i).weightSupport) S lab μ θ β p)
    (hD : (fun s : {s // Displays S s} => Wastral.quartetParams μ θ β s) ∈ Wastral.DStrict _) :
    Tendsto (fun k => P {ω | Wastral.GeneCondition6 Wastral.GeneTreeData.weightSupport
        (fun g : Fin k => 𝒢 ω g) S}) atTop (𝓝 1) ∧
      Tendsto (fun k => P {ω | ∀ r, 0 < r → ∀ π : Fin r → List X,
        (∀ i, (π i).Nodup ∧ (π i).toFinset = univ) →
          unroot (Wastral.naivePlacement (fun g : Fin k => (𝒢 ω g).withLengthZero) univ r π).1 =
            S}) atTop (𝓝 1) :=
  Wastral.remark1_support 𝒢 hG hS hX hw hmodel hD

/-- **Remark 2 for wASTRAL-s** (`wastral:rem:2`). Under the hypotheses of `rem1_support`, without
the bound on the number of taxa, the probability that Algorithm S3, run on the gene trees with
lengths set to `0`, returns `S*` for every number of rounds, all subsamples with at least four
species and all shuffles, tends to `1`. `Wastral.remark2_support`. -/
theorem rem2_support {P : Measure Ω} [IsProbabilityMeasure P]
    (𝒢 : Ω → ℕ → Wastral.GeneTreeData X) (hG : ∀ ω g, (𝒢 ω g).tree.leaves.Nodup)
    {S : Finset (Finset X)} (hS : IsBinaryTree S)
    (hw : Wastral.IsIIDWeightSample P fun i ω => (𝒢 ω i).weightSupport)
    {lab : QuartetTree X → Fin 3 → QuartetTree X} {μ : QuartetTree X → Measure ℝ}
    {θ β : QuartetTree X → ℝ} {p : QuartetTree X → Fin 3 → ℝ}
    (hmodel : Wastral.FollowsSupportModel P (fun i ω => (𝒢 ω i).weightSupport) S lab μ θ β p)
    (hD : (fun s : {s // Displays S s} => Wastral.quartetParams μ θ β s) ∈ Wastral.DStrict _) :
    Tendsto (fun k => P {ω | ∀ r, 0 < r → ∀ Ti : Fin r → Finset X, (∀ i, 4 ≤ (Ti i).card) →
      ∀ π : Fin r → ℕ → List X, (∀ i j, (π i j).Nodup ∧ (π i j).toFinset = Ti i) →
        unroot (Wastral.twoStepPlacement (fun g : Fin k => (𝒢 ω g).withLengthZero) univ r Ti
          π).1 = S}) atTop (𝓝 1) :=
  Wastral.remark2_support 𝒢 hG hS hw hmodel hD

end Support

/-! ### Weighting by length -/

/-- **Remark 1 for wASTRAL-bl under the naive model** (`wastral:rem:1`). Let `σ` be a binary species
tree on at least four taxa, `λ ≥ 0`, and the genes independent with the law of the naive model on
`σ`. As the number `k` of genes grows, the probability that their length weights (4) satisfy
condition (6) for the unrooted species tree tends to `1`, and so does the probability that
Algorithm S2, on the gene trees with supports set to `1`, returns the unrooted species tree for
every number of rounds and all shuffles. `Wastral.remark1_mscNaive`. -/
theorem rem1_mscNaive {lam : ℝ} (hlam : 0 ≤ lam) (σ : SpeciesTree X) (hσ : σ.IsBinary)
    (hX : 4 ≤ Fintype.card X) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => Wastral.mscSourcesLaw X)
        {ω | Wastral.GeneCondition6 Wastral.GeneTreeData.weightLength
          (fun g : Fin k => Wastral.mscNaiveGeneTree lam σ (ω g)) (unroot σ.clusters)})
        atTop (𝓝 1) ∧
      Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => Wastral.mscSourcesLaw X)
        {ω | ∀ r, 0 < r → ∀ π : Fin r → List X,
          (∀ i, (π i).Nodup ∧ (π i).toFinset = univ) →
            unroot (Wastral.naivePlacement
              (fun g : Fin k => (Wastral.mscNaiveGeneTree lam σ (ω g)).withSupportOne) univ r
                π).1 = unroot σ.clusters}) atTop (𝓝 1) :=
  Wastral.remark1_mscNaive hlam σ hσ hX

/-- **Remark 2 for wASTRAL-bl under the naive model** (`wastral:rem:2`). Under the hypotheses of
`rem1_mscNaive`, without the bound on the number of taxa, the probability that Algorithm S3, on the
gene trees with supports set to `1`, returns the unrooted species tree for every number of rounds,
all subsamples with at least four species and all shuffles, tends to `1`.
`Wastral.remark2_mscNaive`. -/
theorem rem2_mscNaive {lam : ℝ} (hlam : 0 ≤ lam) (σ : SpeciesTree X) (hσ : σ.IsBinary) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => Wastral.mscSourcesLaw X)
        {ω | ∀ r, 0 < r → ∀ Ti : Fin r → Finset X, (∀ i, 4 ≤ (Ti i).card) →
          ∀ π : Fin r → ℕ → List X, (∀ i j, (π i j).Nodup ∧ (π i j).toFinset = Ti i) →
            unroot (Wastral.twoStepPlacement
              (fun g : Fin k => (Wastral.mscNaiveGeneTree lam σ (ω g)).withSupportOne) univ r Ti
                π).1 = unroot σ.clusters}) atTop (𝓝 1) :=
  Wastral.remark2_mscNaive hlam σ hσ

section Variable

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν]
  {ρ : Ω' → Wastral.MSCRateField X} {lam ε : ℝ}

/-- **Remark 1 for wASTRAL-bl under the variable-rate model** (`wastral:rem:1`). Let `σ` be a
binary species tree on at least four taxa, and the genes independent, each with its own coalescent
and its own rate field drawn from a law `ν` with mean `λ ≥ 0` and variances at most `ε²`. As the
number of genes grows, the probability that their length weights (4) satisfy condition (6) for the
unrooted species tree tends to `1`, and so does the probability that Algorithm S2, on the gene
trees with supports set to `1`, returns the unrooted species tree for every number of rounds and
all shuffles. `Wastral.remark1_mscVariable`. -/
theorem rem1_mscVariable (hlam : 0 ≤ lam) (σ : SpeciesTree X) (hσ : σ.IsBinary)
    (hX : 4 ≤ Fintype.card X) (hρ : Wastral.IsMSCRateLaw ν ρ lam ε) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => (Wastral.mscSourcesLaw X).prod ν)
        {ω | Wastral.GeneCondition6 Wastral.GeneTreeData.weightLength
          (fun g : Fin k => Wastral.mscVariableGeneTree σ ρ (ω g)) (unroot σ.clusters)})
        atTop (𝓝 1) ∧
      Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => (Wastral.mscSourcesLaw X).prod ν)
        {ω | ∀ r, 0 < r → ∀ π : Fin r → List X,
          (∀ i, (π i).Nodup ∧ (π i).toFinset = univ) →
            unroot (Wastral.naivePlacement
              (fun g : Fin k => (Wastral.mscVariableGeneTree σ ρ (ω g)).withSupportOne) univ r
                π).1 = unroot σ.clusters}) atTop (𝓝 1) :=
  Wastral.remark1_mscVariable hlam σ hσ hX hρ

/-- **Remark 2 for wASTRAL-bl under the variable-rate model** (`wastral:rem:2`). Under the
hypotheses of `rem1_mscVariable`, without the bound on the number of taxa, the probability that
Algorithm S3, on the gene trees with supports set to `1`, returns the unrooted species tree for
every number of rounds, all subsamples with at least four species and all shuffles, tends to `1`.
`Wastral.remark2_mscVariable`. -/
theorem rem2_mscVariable (hlam : 0 ≤ lam) (σ : SpeciesTree X) (hσ : σ.IsBinary)
    (hρ : Wastral.IsMSCRateLaw ν ρ lam ε) :
    Tendsto (fun k => (Measure.infinitePi fun _ : ℕ => (Wastral.mscSourcesLaw X).prod ν)
        {ω | ∀ r, 0 < r → ∀ Ti : Fin r → Finset X, (∀ i, 4 ≤ (Ti i).card) →
          ∀ π : Fin r → ℕ → List X, (∀ i j, (π i j).Nodup ∧ (π i j).toFinset = Ti i) →
            unroot (Wastral.twoStepPlacement
              (fun g : Fin k => (Wastral.mscVariableGeneTree σ ρ (ω g)).withSupportOne) univ r Ti
                π).1 = unroot σ.clusters}) atTop (𝓝 1) :=
  Wastral.remark2_mscVariable hlam σ hσ hρ

end Variable

end External.ZhangMirarab2022b
