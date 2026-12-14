module

public import Caster.Models

/-!
# The parameters of CASTER's LM models

C. Zhang, R. Nielsen, S. Mirarab, *CASTER: Direct species tree inference from whole-genome
alignments*, Science 387 (2025) eadk9688, Materials and methods: "Each LM model is a
seven-parameter special case of the nine-parameter General Time Reversible (GTR) model", and its
supplementary material, p. S3: "the LM1 model has 7 free parameters ..., which would reduce by one
if we force the expected number of substitutions per site per unit branch length to 1".
Formalized in lean4-caster (namespace `Caster`), which this repository requires; each statement
below is written in lean4-caster's definitions and proved from its theorem there.

lean4-caster writes the rate matrix of LM1 as in Eq. S1 (`Caster.lm1Rate π α β γ δ`, the bases in
the order `A, G, C, T`), from the frequencies `π` (three free values, `π_A, π_C, π_G`, since they
sum to one) and the rates `α, β, γ, δ`; LM2 and LM3 exchange `G` with `T` and with `C`
(`Caster.lm2Rate`, `Caster.lm3Rate`). `Caster.IsLM1Param π α β γ δ` asks for positive frequencies
summing to one and positive off-diagonal rates.

* `caster_lm1_params` (`caster:supp:lm1-params`, `caster:main:lm-seven`): the seven parameters of
  LM1 are determined by its rate matrix, and scaling `α, β, γ, δ` scales the matrix;
* `caster_lm23_params` (`caster:main:lm-seven`): the parameters of LM2 and LM3 are determined by
  their rate matrices.

CASTER's seven parameters include the overall rate: by the scaling identity of
`caster_lm1_params`, a common factor of `α, β, γ, δ` is a factor of the whole matrix, and fixing the
expected number of substitutions per unit length leaves six, the "6-parameter" models of ASTER,
Section "CASTER".
-/

@[expose] public noncomputable section

namespace External.Zhang2025

open Phylogenetics

/-- **The seven parameters of LM1** (`caster:supp:lm1-params`, `caster:main:lm-seven`). For
admissible parameters, the rate matrix of LM1 determines its frequencies `π` and its rates
`α, β, γ, δ`: the parametrization is injective. Multiplying `α, β, γ, δ` by `c` multiplies the
matrix by `c`, so that fixing the overall rate removes one parameter. `Caster.lm1_params`. -/
theorem caster_lm1_params :
    (∀ π π' : Nucleotide → ℝ, ∀ α β γ δ α' β' γ' δ' : ℝ,
      Caster.IsLM1Param π α β γ δ → Caster.IsLM1Param π' α' β' γ' δ' →
      Caster.lm1Rate π α β γ δ = Caster.lm1Rate π' α' β' γ' δ' →
        π = π' ∧ α = α' ∧ β = β' ∧ γ = γ' ∧ δ = δ') ∧
    ∀ (π : Nucleotide → ℝ) (α β γ δ c : ℝ),
      Caster.lm1Rate π (c * α) (c * β) (c * γ) (c * δ) = c • Caster.lm1Rate π α β γ δ :=
  Caster.lm1_params

/-- **The seven parameters of LM2 and LM3** (`caster:main:lm-seven`). For admissible parameters
(those of LM1 after exchanging `G` with `T`, for LM2, or with `C`, for LM3), the rate matrix of LM2,
and that of LM3, determines its frequencies `π` and its rates `α, β, γ, δ`.
`Caster.lm23_params`. -/
theorem caster_lm23_params :
    (∀ π π' : Nucleotide → ℝ, ∀ α β γ δ α' β' γ' δ' : ℝ,
      Caster.IsLM1Param (π ∘ Caster.swapGT) α β γ δ →
      Caster.IsLM1Param (π' ∘ Caster.swapGT) α' β' γ' δ' →
      Caster.lm2Rate π α β γ δ = Caster.lm2Rate π' α' β' γ' δ' →
        π = π' ∧ α = α' ∧ β = β' ∧ γ = γ' ∧ δ = δ') ∧
    (∀ π π' : Nucleotide → ℝ, ∀ α β γ δ α' β' γ' δ' : ℝ,
      Caster.IsLM1Param (π ∘ Caster.swapGC) α β γ δ →
      Caster.IsLM1Param (π' ∘ Caster.swapGC) α' β' γ' δ' →
      Caster.lm3Rate π α β γ δ = Caster.lm3Rate π' α' β' γ' δ' →
        π = π' ∧ α = α' ∧ β = β' ∧ γ = γ' ∧ δ = δ') :=
  Caster.lm23_params

end External.Zhang2025
