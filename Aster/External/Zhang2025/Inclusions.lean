module

public import Aster.External.Zhang2025.Bridge

/-!
# The inclusions between the substitution models of CASTER, from lean4-caster

Zhang, Nielsen, Mirarab 2025 (CASTER), Materials and methods: "Each LM model is a seven-parameter
special case of the nine-parameter General Time Reversible (GTR) model (42) and is strongly
two-lumpable ... Specifically, LM1 pairs the pyrimidine (Y) and purine (R) and is a generalization
of TN93 with one more parameter. The four-parameter model F81 and three-parameter K81 are special
cases of all three LM models."

ASTER (Zhang, Nielsen, Mirarab 2025, Section "CASTER", `sec-caster:pair`, `sec-caster:general`):
"CASTER-pair models patterns across pairs of sites but assumes one of three 6-parameter 'lumpable'
sub-models of GTR (one is a generalization of TN93). While CASTER-pair allows a more general model
...".

The models are the predicates of `Aster/External/Zhang2025/Models.lean`. Each inclusion is proved
from lean4-caster's, which is stated for the rate matrices of lean4-phylogenetics and of
lean4-caster (LM1 written as in Eq. S1, LM2 and LM3 by exchanging `G` with `T` and `G` with `C`),
through the bridges of `Aster/External/Zhang2025/Bridge.lean` (`isTN93_iff`, `isF84_iff`,
`isF81_rateMatrix`, `isK81_rateMatrix`, `isJC69_rateMatrix`, and `isLM_RY_of_isLM1`,
`isLM_WS_of_isLM2`, `isLM_MK_of_isLM3` for the LM models).

* `isLM_RY_of_isTN93`, `exists_isLM_RY_not_isTN93` (`caster:main:lm1-tn93`): LM1 contains TN93,
  strictly;
* `isTN93_of_isF84`, `isLM_RY_of_isF84` (`sec-caster:general`, `caster:main:lm1-tn93`): F84 is a
  TN93 model, hence an LM1 model: the substitution models of CASTER-pair include that of
  CASTER-site;
* `isLM_of_isF81`, `isLM_of_isK81` (`caster:main:f81-k81`): F81 and K81 are LM models for each of
  the three lumpings;
* `isF84_of_isJC69`: JC69 is an F84 model.
-/

@[expose] public noncomputable section

namespace External.Zhang2025

open Finset Base

/-- **LM1 contains TN93** (`sec-caster:pair`: "one is a generalization of TN93";
`caster:main:lm1-tn93`). lean4-caster: `Caster.isLM1_of_isTN93`. -/
theorem isLM_RY_of_isTN93 {Q : Base → Base → ℝ} (h : IsTN93 Q) : IsLM .RY Q := by
  obtain ⟨π, hπ⟩ := isTN93_iff.1 h
  exact isLM_RY_of_isLM1 (Caster.isLM1_of_isTN93 hπ)

/-- The inclusion is strict: LM1 has a model that is not TN93 (`caster:main:lm1-tn93`).
lean4-caster: `Caster.exists_isLM1_not_isTN93`, which is not TN93 for its own frequencies; the
frequencies of a GTR rate matrix are determined by it (`eq_of_isGTR`), so it is TN93 for none. -/
theorem exists_isLM_RY_not_isTN93 : ∃ Q : Base → Base → ℝ, IsLM .RY Q ∧ ¬ IsTN93 Q := by
  obtain ⟨π', M, hLM, hnot⟩ := Caster.exists_isLM1_not_isTN93
  set Q : Base → Base → ℝ := fun x y => M (baseEquivNucleotide x) (baseEquivNucleotide y)
  have hM : rateMatrix Q = M := by
    obtain ⟨α, β, γ, δ, -, rfl⟩ := hLM
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp only [rateMatrix, Caster.lm1Rate, Phylogenetics.withDiagonal, ite_true]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun z hz => ?_)
      simp [Q, Caster.lm1Rate, Phylogenetics.withDiagonal, (Finset.ne_of_mem_erase hz).symm]
    · simp [rateMatrix, Q, Phylogenetics.withDiagonal, hxy]
  refine ⟨Q, isLM_RY_of_isLM1 (hM ▸ hLM), fun hT => hnot ?_⟩
  obtain ⟨π₂, hT⟩ := isTN93_iff.1 hT
  rw [hM] at hT
  rwa [eq_of_isGTR (Caster.isGTR_of_isLM1 (Caster.isLM1_of_isTN93 hT))
    (Caster.isGTR_of_isLM1 hLM)] at hT

/-- F84 is a TN93 model (`caster:main:lm1-tn93`). lean4-caster: `Caster.isTN93_of_isF84`. -/
theorem isTN93_of_isF84 {Q : Base → Base → ℝ} (h : IsF84 Q) : IsTN93 Q := by
  obtain ⟨π, hπ⟩ := isF84_iff.1 h
  exact isTN93_iff.2 ⟨π, Caster.isTN93_of_isF84 hπ⟩

/-- **The model of CASTER-pair includes that of CASTER-site** (`sec-caster:general`,
`caster:main:lm1-tn93`): every F84 model is an LM1 model. -/
theorem isLM_RY_of_isF84 {Q : Base → Base → ℝ} (h : IsF84 Q) : IsLM .RY Q :=
  isLM_RY_of_isTN93 (isTN93_of_isF84 h)

/-- F81 is an LM model for each lumping (`caster:main:f81-k81`). lean4-caster:
`Caster.isLMi_of_isF81`. -/
theorem isLM_of_isF81 {Q : Base → Base → ℝ} (h : IsF81 Q) (L : Lumping) : IsLM L Q := by
  obtain ⟨π, hπ⟩ := isF81_rateMatrix h
  obtain ⟨h1, h2, h3⟩ := Caster.isLMi_of_isF81 hπ
  cases L
  · exact isLM_RY_of_isLM1 h1
  · exact isLM_MK_of_isLM3 h3
  · exact isLM_WS_of_isLM2 h2

/-- K81 is an LM model for each lumping (`caster:main:f81-k81`). lean4-caster:
`Caster.isLMi_of_isK81`. -/
theorem isLM_of_isK81 {Q : Base → Base → ℝ} (h : IsK81 Q) (L : Lumping) : IsLM L Q := by
  obtain ⟨h1, h2, h3⟩ := Caster.isLMi_of_isK81 (isK81_rateMatrix h)
  cases L
  · exact isLM_RY_of_isLM1 h1
  · exact isLM_MK_of_isLM3 h3
  · exact isLM_WS_of_isLM2 h2

/-- JC69 is an F84 model. lean4-caster: `Caster.isF84_of_isJC69`. -/
theorem isF84_of_isJC69 {Q : Base → Base → ℝ} (h : IsJC69 Q) : IsF84 Q :=
  isF84_iff.2 ⟨fun _ => 1 / 4, Caster.isF84_of_isJC69 (isJC69_rateMatrix h)⟩

end External.Zhang2025
