module

public import Aster.External.Zhang2025.Models
public import Caster.Prop2
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Bridge: CASTER's models and weights here and in lean4-caster

This repository and lean4-caster both define the models of CASTER and the weights of CASTER-site,
and the expected weights of a site on one gene tree (Proposition 2 of CASTER's supplementary
material). This file relates the two, so that the statements of
`Aster/External/Zhang2025/Prop2.lean` and `Aster/External/Zhang2025/Inclusions.lean`, in the
definitions here, are proved from lean4-caster's theorems.

* The bases. `baseEquivNucleotide`: the bases `A, C, G, T` here (`Base`) and the nucleotides
  `Phylogenetics.Nucleotide` of lean4-phylogenetics, which lean4-caster uses (in the order
  `A, G, C, T` of Eq. S1), matched by name; `toNucleotideFreq π`: the base frequencies `π` carried
  to the nucleotides, `isPosDist_toNucleotideFreq`.
* The weights. `siteWeight_eq_f84Weight`: under this equivalence, `siteWeight π` (the F84 weights
  of ASTER's implementation) is lean4-caster's `Caster.f84Weight` (Eqs. S9 and S31) for the same
  base frequencies; `jcWeight_eq_casterJcWeight`, `printedSiteWeight_eq_f84PrintedWeight`: the same
  for the JC69 weights of Fig. 1C and for the F84 weights of Fig. 1D as printed.
* The lengths. `f84_eq_transition`: the F84 transition probabilities `f84 π κ ℓ` here are those of
  the F84 rate matrix `Phylogenetics.f84Rate`, normalized to one expected substitution per unit
  length by `λ = Phylogenetics.f84Lambda` (Eq. S35), at the length `ℓ / λ`: a length here counts the
  expected redraws of a base from `π`, a length in lean4-caster the expected substitutions. Both
  models have the same transition parameter `κ`. `jc69_eq_transition`: the JC69 transition
  probabilities `jc69 ℓ` here are those of `Phylogenetics.jc69Rate` at the length `3ℓ/4`.
  `expectedWeight_f84_eq`, `expectedWeight_jc69_eq`: so the expected weight of a site on the gene
  tree `ab|cd` here is lean4-caster's `Caster.expectedSiteWeight` with every branch length divided
  by `λ` (times `3/4` for JC69).
* The models. A model here is a predicate on the rates `Q x y`, `x ≠ y`; lean4-phylogenetics and
  lean4-caster give rate matrices, with their frequencies. `rateMatrix Q` is the matrix of the
  rates `Q`; `isGTR_iff`, `isTN93_iff`, `isF84_iff` (the rate `μ` here is `μ λ` there),
  `isF81_rateMatrix`, `isK81_rateMatrix`, `isJC69_rateMatrix` (the rate `μ` here is `3μ` there)
  relate the predicates; `eq_of_isGTR`: the frequencies of a GTR rate matrix are determined by it.
  The LM models are a predicate here (`IsLM`: GTR and strongly lumpable for a lumping) and explicit
  matrices in lean4-caster (LM1 of Eq. S1, LM2 and LM3 by exchanging `G` with `T` and `G` with
  `C`): `isLM_RY_of_isLM1`, `isLM_WS_of_isLM2`, `isLM_MK_of_isLM3`, by CASTER's Lemma 1
  (`Caster.lemma1`) and the exchanges, which carry the lumpings `W/S` and `M/K` to `R/Y`.
-/

@[expose] public noncomputable section

namespace External.Zhang2025

open Finset Base

/-- **The bases here and the nucleotides `Phylogenetics.Nucleotide`**, matched by name. -/
def baseEquivNucleotide : Base ≃ Phylogenetics.Nucleotide where
  toFun
    | A => .A
    | C => .C
    | G => .G
    | T => .T
  invFun
    | .A => A
    | .G => G
    | .C => C
    | .T => T
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- The frequencies of the nucleotides given by the frequencies `π` of the bases. -/
abbrev toNucleotideFreq (π : Base → ℝ) : Phylogenetics.Nucleotide → ℝ :=
  π ∘ baseEquivNucleotide.symm

@[simp] theorem baseEquivNucleotide_A : baseEquivNucleotide A = .A := rfl
@[simp] theorem baseEquivNucleotide_C : baseEquivNucleotide C = .C := rfl
@[simp] theorem baseEquivNucleotide_G : baseEquivNucleotide G = .G := rfl
@[simp] theorem baseEquivNucleotide_T : baseEquivNucleotide T = .T := rfl
@[simp] theorem baseEquivNucleotide_symm_A : baseEquivNucleotide.symm .A = A := rfl
@[simp] theorem baseEquivNucleotide_symm_C : baseEquivNucleotide.symm .C = C := rfl
@[simp] theorem baseEquivNucleotide_symm_G : baseEquivNucleotide.symm .G = G := rfl
@[simp] theorem baseEquivNucleotide_symm_T : baseEquivNucleotide.symm .T = T := rfl

/-- The frequencies of the bases are positive and sum to one exactly when those of the nucleotides
are. -/
theorem isPosDist_toNucleotideFreq {π : Base → ℝ} :
    Phylogenetics.IsPosDist (toNucleotideFreq π) ↔ (∀ x, 0 < π x) ∧ ∑ x, π x = 1 := by
  have hs : ∑ x, toNucleotideFreq π x = ∑ x, π x := Equiv.sum_comp baseEquivNucleotide.symm π
  refine ⟨fun h => ⟨fun x => by simpa using h.1 (baseEquivNucleotide x), hs ▸ h.2⟩,
    fun h => ⟨fun x => h.1 _, hs.trans h.2⟩⟩

/-- A sum over the bases. -/
private theorem bridge_sum_base (f : Base → ℝ) : ∑ x, f x = f A + f C + f G + f T := by
  rw [show (univ : Finset Base) = {A, C, G, T} from rfl, sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc, add_assoc]

/-! ### The weights -/

/-- `φ_R` here is lean4-caster's `φ_R`. -/
theorem phiR_eq_casterPhiR (π : Base → ℝ) (x y : Base) :
    phiR π x y =
      Caster.phiR (toNucleotideFreq π) (baseEquivNucleotide x) (baseEquivNucleotide y) := by
  cases x <;> cases y <;>
    simp [phiR, Caster.phiR, Caster.isR, IsPurine, Phylogenetics.Nucleotide.IsPurine,
      baseEquivNucleotide]

/-- `φ_Y` here is lean4-caster's `φ_Y`. -/
theorem phiY_eq_casterPhiY (π : Base → ℝ) (x y : Base) :
    phiY π x y =
      Caster.phiY (toNucleotideFreq π) (baseEquivNucleotide x) (baseEquivNucleotide y) := by
  cases x <;> cases y <;>
    simp [phiY, Caster.phiY, Caster.isY, IsPurine, Phylogenetics.Nucleotide.IsPurine,
      baseEquivNucleotide]

/-- **The F84 weights here are lean4-caster's**: under `baseEquivNucleotide`, the weights of
CASTER-site for `ab|cd` as ASTER implements them (`siteWeight π`) are lean4-caster's weights of
Eqs. S9 and S31 (`Caster.f84Weight`) for the same base frequencies. -/
theorem siteWeight_eq_f84Weight (π : Base → ℝ) (xa xb xc xd : Base) :
    siteWeight π xa xb xc xd =
      Caster.f84Weight (toNucleotideFreq π) (baseEquivNucleotide xa) (baseEquivNucleotide xb)
        (baseEquivNucleotide xc) (baseEquivNucleotide xd) := by
  rw [Caster.f84Weight_eq_phi, siteWeight, phiR_eq_casterPhiR, phiR_eq_casterPhiR,
    phiY_eq_casterPhiY, phiY_eq_casterPhiY]

/-- **The JC69 weights here are lean4-caster's** (Fig. 1C), under `baseEquivNucleotide`. -/
theorem jcWeight_eq_casterJcWeight (xa xb xc xd : Base) :
    jcWeight xa xb xc xd =
      Caster.jcWeight (baseEquivNucleotide xa) (baseEquivNucleotide xb) (baseEquivNucleotide xc)
        (baseEquivNucleotide xd) := by
  cases xa <;> cases xb <;> cases xc <;> cases xd <;>
    simp [jcWeight, Caster.jcWeight, baseEquivNucleotide]

/-! ### The transition probabilities -/

/-- The normalization `λ` of lean4-caster's F84 (Eq. S35) is positive for positive frequencies
summing to one and `κ ≥ 0`. -/
theorem f84Lambda_toNucleotideFreq_pos {π : Base → ℝ} (hpos : ∀ x, 0 < π x)
    (hπ : ∑ x, π x = 1) {κ : ℝ} (hκ : 0 ≤ κ) :
    0 < Phylogenetics.f84Lambda (toNucleotideFreq π) κ := by
  rw [bridge_sum_base] at hπ
  have hA := hpos A
  have hC := hpos C
  have hG := hpos G
  have hT := hpos T
  have h1 : 0 < 1 - π A ^ 2 - π G ^ 2 - π C ^ 2 - π T ^ 2 := by
    have : 1 - π A ^ 2 - π G ^ 2 - π C ^ 2 - π T ^ 2 =
        2 * (π A * π C + π A * π G + π A * π T + π C * π G + π C * π T + π G * π T) := by
      rw [show (1 : ℝ) = (π A + π C + π G + π T) ^ 2 by rw [hπ]; norm_num]
      ring
    rw [this]
    positivity
  simp only [Phylogenetics.f84Lambda, Phylogenetics.piR, Phylogenetics.piY, toNucleotideFreq,
    Function.comp_apply]
  simp only [baseEquivNucleotide, Equiv.coe_fn_symm_mk]
  positivity

/-- The rates of lean4-caster's F84 are `λ` times the rates `f84Rate` here. -/
theorem casterF84Rate_eq_mul (π : Base → ℝ) (κ : ℝ) (x y : Base) :
    Phylogenetics.f84Rate (toNucleotideFreq π) κ (baseEquivNucleotide x) (baseEquivNucleotide y) =
      Phylogenetics.f84Lambda (toNucleotideFreq π) κ * f84Rate π κ x y := by
  rw [Phylogenetics.f84Rate, Matrix.smul_apply, smul_eq_mul]
  congr 1
  cases x <;> cases y <;>
    simp [Phylogenetics.withDiagonal, f84Rate, withinClass, classFreq, piR, piY,
      Phylogenetics.piR, Phylogenetics.piY, baseEquivNucleotide, sum_erase_eq_sub, bridge_sum_base,
      Phylogenetics.Nucleotide.sum_univ, IsPurine, Phylogenetics.Nucleotide.IsPurine] <;>
    ring

/-- **The F84 transition probabilities here are lean4-caster's.** For positive frequencies `π`
summing to one and `κ ≥ 0`, the probability `f84 π κ ℓ x y` of the base `y` after a branch of
length `ℓ` from `x` is the entry at `x, y` of the transition matrix `exp ((ℓ / λ) Q)` of the F84
rate matrix `Q = Phylogenetics.f84Rate` with the same frequencies and `κ`, normalized by `λ`. Both
are solutions of the forward equation from the identity (`hasDerivAt_f84`,
`Phylogenetics.transition_of_rate`). -/
theorem f84_eq_transition {π : Base → ℝ} (hpos : ∀ x, 0 < π x) (hπ : ∑ x, π x = 1) {κ : ℝ}
    (hκ : 0 ≤ κ) (ℓ : ℝ) (x y : Base) :
    f84 π κ ℓ x y =
      Phylogenetics.transition (Phylogenetics.f84Rate (toNucleotideFreq π) κ)
        (ℓ / Phylogenetics.f84Lambda (toNucleotideFreq π) κ) (baseEquivNucleotide x)
        (baseEquivNucleotide y) := by
  set e := baseEquivNucleotide
  set lam := Phylogenetics.f84Lambda (toNucleotideFreq π) κ with hlam_def
  set Q := Phylogenetics.f84Rate (toNucleotideFreq π) κ with hQ_def
  have hlam : 0 < lam := f84Lambda_toNucleotideFreq_pos hpos hπ hκ
  have hR : piR π ≠ 0 := (add_pos (hpos A) (hpos G)).ne'
  have hY : piY π ≠ 0 := (add_pos (hpos C) (hpos T)).ne'
  let P : ℝ → Matrix Phylogenetics.Nucleotide Phylogenetics.Nucleotide ℝ :=
    fun t => Matrix.of fun i j => f84 π κ t (e.symm i) (e.symm j)
  have h0 : P 0 = 1 := by
    ext i j
    simp only [P, Matrix.of_apply]
    rw [(hasDerivAt_f84 hπ hR hY κ 0 (e.symm i) (e.symm j)).2, Matrix.one_apply]
    simp [e.symm.injective.eq_iff]
  have hP : ∀ t, HasDerivAt P ((fun _ => lam⁻¹) t • (P t * Q)) t := by
    intro t
    have hentry : ∀ i j,
        HasDerivAt (fun s => P s i j) (((fun _ => lam⁻¹) t • (P t * Q)) i j) t := by
      intro i j
      refine (hasDerivAt_f84 hπ hR hY κ t (e.symm i) (e.symm j)).1.congr_deriv ?_
      simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, P, Matrix.of_apply,
        Finset.mul_sum]
      refine Fintype.sum_equiv e _ _ fun z => ?_
      rw [show Q (e z) j = Q (e z) (e (e.symm j)) by rw [e.apply_symm_apply], hQ_def,
        casterF84Rate_eq_mul, ← hlam_def, e.symm_apply_apply]
      field_simp
    have h : HasDerivAt (fun s => (P s : Phylogenetics.Nucleotide → Phylogenetics.Nucleotide → ℝ))
        (((fun _ => lam⁻¹) t • (P t * Q) : Matrix _ _ ℝ) :
          Phylogenetics.Nucleotide → Phylogenetics.Nucleotide → ℝ) t :=
      hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hentry i j
    exact h
  have h := Phylogenetics.transition_of_rate continuous_const h0 hP ℓ
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← div_eq_mul_inv] at h
  have := congrFun (congrFun h (e x)) (e y)
  simpa [P, e.symm_apply_apply] using this

/-- **The JC69 transition probabilities here are lean4-caster's**: `jc69 ℓ x y` is the entry at
`x, y` of `exp ((3ℓ/4) Q)` for lean4-caster's JC69 rate matrix `Q` (off-diagonal rates `1/3`). -/
theorem jc69_eq_transition (ℓ : ℝ) (x y : Base) :
    jc69 ℓ x y = Phylogenetics.transition Phylogenetics.jc69Rate (3 / 4 * ℓ)
      (baseEquivNucleotide x) (baseEquivNucleotide y) := by
  have hu : toNucleotideFreq (fun _ => (1 : ℝ) / 4) = Phylogenetics.uniformFreq := rfl
  have hlam : Phylogenetics.f84Lambda Phylogenetics.uniformFreq 0 = 4 / 3 := by
    norm_num [Phylogenetics.f84Lambda, Phylogenetics.uniformFreq, Phylogenetics.piR,
      Phylogenetics.piY]
  have hcard : Fintype.card Phylogenetics.Nucleotide = 4 := rfl
  have hrate : Phylogenetics.f84Rate Phylogenetics.uniformFreq 0 = Phylogenetics.jc69Rate := by
    ext i j
    cases i <;> cases j <;>
      norm_num [Phylogenetics.f84Rate, Phylogenetics.withDiagonal, Phylogenetics.jc69Rate, hlam,
        Phylogenetics.uniformFreq, sum_erase_eq_sub, Phylogenetics.Nucleotide.sum_univ, hcard,
        Phylogenetics.Nucleotide.IsPurine]
  rw [jc69_eq_f84, f84_eq_transition (fun _ => by norm_num) (by rw [bridge_sum_base]; norm_num)
    le_rfl, hu, hlam, hrate]
  ring_nf

/-! ### The expected weights on one gene tree -/

/-- **The expected weights here are lean4-caster's.** For positive frequencies `π` summing to one
and `κ ≥ 0`, the expected weight `expectedWeight π (f84 π κ) ℓa ℓb ℓc ℓd ℓe w` of a site on the
gene tree `ab|cd` (pendant lengths `ℓa, ℓb, ℓc, ℓd`, internal length `ℓe`) is lean4-caster's
expected weight `Caster.expectedSiteWeight` under its F84 rate matrix with the same frequencies
and `κ`, with every length divided by `λ`, for the weights `w` carried to the nucleotides. -/
theorem expectedWeight_f84_eq {π : Base → ℝ} (hpos : ∀ x, 0 < π x) (hπ : ∑ x, π x = 1) {κ : ℝ}
    (hκ : 0 ≤ κ) (ℓa ℓb ℓc ℓd ℓe : ℝ) (w : Base → Base → Base → Base → ℝ) :
    expectedWeight π (f84 π κ) ℓa ℓb ℓc ℓd ℓe w =
      Caster.expectedSiteWeight (toNucleotideFreq π)
        (Phylogenetics.f84Rate (toNucleotideFreq π) κ)
        (ℓa / Phylogenetics.f84Lambda (toNucleotideFreq π) κ)
        (ℓb / Phylogenetics.f84Lambda (toNucleotideFreq π) κ)
        (ℓc / Phylogenetics.f84Lambda (toNucleotideFreq π) κ)
        (ℓd / Phylogenetics.f84Lambda (toNucleotideFreq π) κ)
        (ℓe / Phylogenetics.f84Lambda (toNucleotideFreq π) κ)
        (fun xa xb xc xd => w (baseEquivNucleotide.symm xa) (baseEquivNucleotide.symm xb)
          (baseEquivNucleotide.symm xc) (baseEquivNucleotide.symm xd)) := by
  simp only [expectedWeight, patternProb, Caster.expectedSiteWeight,
    Phylogenetics.quartetPatternProb]
  refine Fintype.sum_equiv baseEquivNucleotide _ _ fun xa =>
    Fintype.sum_equiv baseEquivNucleotide _ _ fun xb =>
    Fintype.sum_equiv baseEquivNucleotide _ _ fun xc =>
    Fintype.sum_equiv baseEquivNucleotide _ _ fun xd => ?_
  simp only [Equiv.symm_apply_apply]
  congr 1
  refine Fintype.sum_equiv baseEquivNucleotide _ _ fun u =>
    Fintype.sum_equiv baseEquivNucleotide _ _ fun v => ?_
  simp only [f84_eq_transition hpos hπ hκ, toNucleotideFreq, Function.comp_apply,
    Equiv.symm_apply_apply]
  ring

/-- **The expected JC69 weights here are lean4-caster's.** The expected weight
`expectedWeight (1/4) jc69 ℓa ℓb ℓc ℓd ℓe w` of a site on the gene tree `ab|cd` is lean4-caster's
`Caster.expectedSiteWeight` under its JC69 rate matrix, with every length times `3/4`, for the
weights `w` carried to the nucleotides. -/
theorem expectedWeight_jc69_eq (ℓa ℓb ℓc ℓd ℓe : ℝ) (w : Base → Base → Base → Base → ℝ) :
    expectedWeight (fun _ => 1 / 4) (fun ℓ => jc69 ℓ) ℓa ℓb ℓc ℓd ℓe w =
      Caster.expectedSiteWeight Phylogenetics.uniformFreq Phylogenetics.jc69Rate
        (3 / 4 * ℓa) (3 / 4 * ℓb) (3 / 4 * ℓc) (3 / 4 * ℓd) (3 / 4 * ℓe)
        (fun xa xb xc xd => w (baseEquivNucleotide.symm xa) (baseEquivNucleotide.symm xb)
          (baseEquivNucleotide.symm xc) (baseEquivNucleotide.symm xd)) := by
  simp only [expectedWeight, patternProb, Caster.expectedSiteWeight,
    Phylogenetics.quartetPatternProb]
  refine Fintype.sum_equiv baseEquivNucleotide _ _ fun xa =>
    Fintype.sum_equiv baseEquivNucleotide _ _ fun xb =>
    Fintype.sum_equiv baseEquivNucleotide _ _ fun xc =>
    Fintype.sum_equiv baseEquivNucleotide _ _ fun xd => ?_
  simp only [Equiv.symm_apply_apply]
  congr 1
  refine Fintype.sum_equiv baseEquivNucleotide _ _ fun u =>
    Fintype.sum_equiv baseEquivNucleotide _ _ fun v => ?_
  simp only [jc69_eq_transition, Phylogenetics.uniformFreq]
  ring

/-! ### The printed weights -/

/-- **The weights of Fig. 1D as printed, here and in lean4-caster**: under `baseEquivNucleotide`,
`printedSiteWeight π` is `Caster.f84PrintedWeight` for the same base frequencies. -/
theorem printedSiteWeight_eq_f84PrintedWeight (π : Base → ℝ) (xa xb xc xd : Base) :
    printedSiteWeight π xa xb xc xd =
      Caster.f84PrintedWeight (toNucleotideFreq π) (baseEquivNucleotide xa)
        (baseEquivNucleotide xb) (baseEquivNucleotide xc) (baseEquivNucleotide xd) := by
  cases xa <;> cases xb <;> cases xc <;> cases xd <;>
    simp [printedSiteWeight, Caster.f84PrintedWeight, Caster.isR, Caster.isY, IsPurine,
      Phylogenetics.Nucleotide.IsPurine]

/-! ### The models: predicates here, rate matrices in lean4-caster

A model here is given by its rates of substitution `Q x y` for `x ≠ y`; lean4-caster's models are
rate matrices on the nucleotides, with the diagonal that makes each row sum to zero
(`Phylogenetics.withDiagonal`), and name their frequencies. `rateMatrix Q` is the matrix of the
rates `Q`, and each predicate here holds of `Q` when lean4-caster's holds of `rateMatrix Q` for some
frequencies (for the LM models, in one direction). The lumpings `W/S` and `M/K` are those of LM2 and
LM3, which lean4-caster obtains from LM1 by exchanging `G` with `T` and `G` with `C`. -/

/-- **The rate matrix of the rates `Q`**: the rates carried to the nucleotides, with the diagonal
that makes each row sum to zero. -/
def rateMatrix (Q : Base → Base → ℝ) : Matrix Phylogenetics.Nucleotide Phylogenetics.Nucleotide ℝ :=
  Phylogenetics.withDiagonal fun x y => Q (baseEquivNucleotide.symm x) (baseEquivNucleotide.symm y)

theorem rateMatrix_apply (Q : Base → Base → ℝ) {x y : Base} (h : x ≠ y) :
    rateMatrix Q (baseEquivNucleotide x) (baseEquivNucleotide y) = Q x y := by
  simp [rateMatrix, Phylogenetics.withDiagonal, h]

/-- Two matrices with the diagonal that makes each row sum to zero are equal when their entries off
the diagonal are. -/
private theorem withDiagonal_eq_iff
    {q q' : Phylogenetics.Nucleotide → Phylogenetics.Nucleotide → ℝ} :
    Phylogenetics.withDiagonal q = Phylogenetics.withDiagonal q' ↔
      ∀ x y, x ≠ y → q x y = q' x y := by
  constructor
  · intro h x y hxy
    simpa [Phylogenetics.withDiagonal, hxy] using congrFun (congrFun h x) y
  · intro h
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp only [Phylogenetics.withDiagonal, ite_true]
      exact congrArg Neg.neg
        (Finset.sum_congr rfl fun z hz => h x z (Finset.ne_of_mem_erase hz).symm)
    · simp [Phylogenetics.withDiagonal, hxy, h x y hxy]

/-- A multiple of a matrix with the diagonal that makes each row sum to zero is one. -/
private theorem smul_withDiagonal (c : ℝ)
    (q : Phylogenetics.Nucleotide → Phylogenetics.Nucleotide → ℝ) :
    c • Phylogenetics.withDiagonal q = Phylogenetics.withDiagonal fun x y => c * q x y := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.smul_apply, Phylogenetics.withDiagonal, ite_true,
      smul_eq_mul, mul_neg, Finset.mul_sum]
  · simp [Phylogenetics.withDiagonal, hxy]

/-- **GTR**: the rates `Q` are a GTR model when `rateMatrix Q` is a GTR rate matrix of
lean4-phylogenetics for some frequencies. -/
theorem isGTR_iff {Q : Base → Base → ℝ} :
    IsGTR Q ↔ ∃ π : Base → ℝ, Phylogenetics.IsGTR (toNucleotideFreq π) (rateMatrix Q) := by
  constructor
  · rintro ⟨r, π, hr, hrpos, hpos, hπ, hQ⟩
    refine ⟨π, isPosDist_toNucleotideFreq.2 ⟨hpos, hπ⟩,
      fun x y => r (baseEquivNucleotide.symm x) (baseEquivNucleotide.symm y),
      fun x y => hr _ _, fun x y hxy => hrpos _ _ (baseEquivNucleotide.symm.injective.ne hxy), ?_⟩
    refine withDiagonal_eq_iff.2 fun x y hxy => ?_
    rw [hQ _ _ (baseEquivNucleotide.symm.injective.ne hxy), mul_comm]
    rfl
  · rintro ⟨π, hπ, s, hs, hspos, hM⟩
    obtain ⟨hpos, hsum⟩ := isPosDist_toNucleotideFreq.1 hπ
    refine ⟨fun x y => s (baseEquivNucleotide x) (baseEquivNucleotide y), π, fun x y => hs _ _,
      fun x y hxy => hspos _ _ (baseEquivNucleotide.injective.ne hxy), hpos, hsum,
      fun x y hxy => ?_⟩
    rw [← rateMatrix_apply Q hxy, hM]
    simp [Phylogenetics.gtrRate, Phylogenetics.withDiagonal,
      baseEquivNucleotide.injective.ne hxy, mul_comm]

/-- **The frequencies of a GTR rate matrix are determined by it.** For distinct `x`, `y`, the rates
`Q x y = π_y s_xy` and `Q y x = π_x s_xy` give `π_y / π_x`, and the frequencies sum to one. -/
theorem eq_of_isGTR {π π' : Phylogenetics.Nucleotide → ℝ}
    {M : Matrix Phylogenetics.Nucleotide Phylogenetics.Nucleotide ℝ}
    (h : Phylogenetics.IsGTR π M) (h' : Phylogenetics.IsGTR π' M) : π = π' := by
  obtain ⟨hπ, s, hs, hspos, rfl⟩ := h
  obtain ⟨hπ', s', hs', -, hM⟩ := h'
  have key : ∀ x y, π y * π' x = π x * π' y := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      ring
    have a := congrFun (congrFun hM x) y
    have b := congrFun (congrFun hM y) x
    simp only [Phylogenetics.gtrRate, Phylogenetics.withDiagonal, hxy, Ne.symm hxy,
      ite_false] at a b
    rw [hs y x, hs' y x] at b
    have hpos := hspos x y hxy
    refine mul_right_cancel₀ hpos.ne' ?_
    linear_combination π' x * a - π' y * b
  funext x
  have := Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) => key x y
  rw [← Finset.sum_mul, ← Finset.mul_sum, hπ.2, hπ'.2] at this
  linarith

/-- **TN93**: the rates `Q` are a TN93 model when `rateMatrix Q` is a TN93 rate matrix of
lean4-phylogenetics for some frequencies. TN93 here gives `α_R`, `α_Y` and `β` to the transitions
between purines, between pyrimidines and to the transversions; lean4-phylogenetics names them `γ`,
`δ` and `α`. -/
theorem isTN93_iff {Q : Base → Base → ℝ} :
    IsTN93 Q ↔ ∃ π : Base → ℝ, Phylogenetics.IsTN93 (toNucleotideFreq π) (rateMatrix Q) := by
  constructor
  · rintro ⟨π, αR, αY, β, hR, hY, hβ, hpos, hπ, hQ⟩
    refine ⟨π, isPosDist_toNucleotideFreq.2 ⟨hpos, hπ⟩, β, αR, αY, hβ, hR, hY, ?_⟩
    refine withDiagonal_eq_iff.2 fun x y hxy => ?_
    rw [hQ _ _ (baseEquivNucleotide.symm.injective.ne hxy)]
    cases x <;> cases y <;>
      simp_all [IsPurine, Phylogenetics.Nucleotide.IsPurine, mul_comm]
  · rintro ⟨π, hπ, α, γ, δ, hα, hγ, hδ, hM⟩
    obtain ⟨hpos, hsum⟩ := isPosDist_toNucleotideFreq.1 hπ
    refine ⟨π, γ, δ, α, hγ, hδ, hα, hpos, hsum, fun x y hxy => ?_⟩
    rw [← rateMatrix_apply Q hxy, hM]
    cases x <;> cases y <;>
      simp_all [Phylogenetics.tn93Rate, Phylogenetics.withDiagonal, IsPurine,
        Phylogenetics.Nucleotide.IsPurine, mul_comm]

/-- The F84 rates off the diagonal, here and in lean4-phylogenetics (before its normalization by
`λ`): `π_y + κ B x y` is `κ π_y / Π_R + π_y` between distinct purines, `κ π_y / Π_Y + π_y` between
distinct pyrimidines and `π_y` for a transversion. -/
private theorem f84_off_eq (π : Base → ℝ) (κ : ℝ) (x y : Phylogenetics.Nucleotide) :
    π (baseEquivNucleotide.symm y) +
        κ * withinClass π (baseEquivNucleotide.symm x) (baseEquivNucleotide.symm y) =
      (if x.IsPurine = y.IsPurine then
          (if y.IsPurine then κ * toNucleotideFreq π y / Phylogenetics.piR (toNucleotideFreq π)
            else κ * toNucleotideFreq π y / Phylogenetics.piY (toNucleotideFreq π)) +
            toNucleotideFreq π y
        else toNucleotideFreq π y) := by
  cases x <;> cases y <;>
    simp [withinClass, classFreq, piR, piY, Phylogenetics.piR, Phylogenetics.piY, IsPurine,
      Phylogenetics.Nucleotide.IsPurine] <;> ring

/-- **F84**: the rates `Q` are an F84 model when `rateMatrix Q` is an F84 rate matrix of
lean4-phylogenetics for some frequencies. The rate `μ` here is `μ λ` there: lean4-phylogenetics
normalizes F84 by `λ` (Eq. S35). -/
theorem isF84_iff {Q : Base → Base → ℝ} :
    IsF84 Q ↔ ∃ π : Base → ℝ, Phylogenetics.IsF84 (toNucleotideFreq π) (rateMatrix Q) := by
  constructor
  · rintro ⟨π, μ, κ, hμ, hκ, hpos, hπ, hQ⟩
    have hlam := f84Lambda_toNucleotideFreq_pos hpos hπ hκ
    refine ⟨π, isPosDist_toNucleotideFreq.2 ⟨hpos, hπ⟩, κ,
      μ / Phylogenetics.f84Lambda (toNucleotideFreq π) κ, hκ, div_pos hμ hlam, ?_⟩
    rw [Phylogenetics.f84Rate, smul_smul, smul_withDiagonal, div_mul_cancel₀ _ hlam.ne']
    refine withDiagonal_eq_iff.2 fun x y hxy => ?_
    rw [hQ _ _ (baseEquivNucleotide.symm.injective.ne hxy), f84_off_eq]
  · rintro ⟨π, hπ, κ, μ, hκ, hμ, hM⟩
    obtain ⟨hpos, hsum⟩ := isPosDist_toNucleotideFreq.1 hπ
    have hlam := f84Lambda_toNucleotideFreq_pos hpos hsum hκ
    refine ⟨π, μ * Phylogenetics.f84Lambda (toNucleotideFreq π) κ, κ, mul_pos hμ hlam, hκ, hpos,
      hsum, fun x y hxy => ?_⟩
    have h := f84_off_eq π κ (baseEquivNucleotide x) (baseEquivNucleotide y)
    simp only [Equiv.symm_apply_apply] at h
    rw [← rateMatrix_apply Q hxy, hM, Phylogenetics.f84Rate, smul_smul, smul_withDiagonal]
    simp only [Phylogenetics.withDiagonal, baseEquivNucleotide.injective.ne hxy, ite_false]
    rw [← h]

/-- **F81**: an F81 model here has an F81 rate matrix of lean4-phylogenetics. -/
theorem isF81_rateMatrix {Q : Base → Base → ℝ} (h : IsF81 Q) :
    ∃ π : Base → ℝ, Phylogenetics.IsF81 (toNucleotideFreq π) (rateMatrix Q) := by
  obtain ⟨π, μ, hμ, hpos, hπ, hQ⟩ := h
  refine ⟨π, isPosDist_toNucleotideFreq.2 ⟨hpos, hπ⟩, μ, hμ,
    withDiagonal_eq_iff.2 fun x y hxy => ?_⟩
  rw [hQ _ _ (baseEquivNucleotide.symm.injective.ne hxy)]
  rfl

/-- **K81**: a K81 model here has a K81 rate matrix of lean4-phylogenetics, with the rates `a`,
`b`, `c` of the three kinds of substitution. -/
theorem isK81_rateMatrix {Q : Base → Base → ℝ} (h : IsK81 Q) :
    Phylogenetics.IsK81 (rateMatrix Q) := by
  obtain ⟨α, hα, hQ⟩ := h
  refine ⟨α 0, α 1, α 2, hα 0, hα 1, hα 2, withDiagonal_eq_iff.2 fun x y hxy => ?_⟩
  rw [hQ _ _ (baseEquivNucleotide.symm.injective.ne hxy)]
  cases x <;> cases y <;> simp_all [k81Kind, IsPurine]

/-- **JC69**: a JC69 model here, with rate `μ`, has the JC69 rate matrix of lean4-phylogenetics at
the rate `3μ` (off-diagonal rates `1/3` there). -/
theorem isJC69_rateMatrix {Q : Base → Base → ℝ} (h : IsJC69 Q) :
    Phylogenetics.IsJC69 (rateMatrix Q) := by
  obtain ⟨μ, hμ, hQ⟩ := h
  refine ⟨3 * μ, by positivity, ?_⟩
  ext x y
  by_cases hxy : x = y
  · subst hxy
    have h' : ∀ z ∈ Finset.univ.erase x,
        Q (baseEquivNucleotide.symm x) (baseEquivNucleotide.symm z) = μ := fun z hz =>
      hQ _ _ (baseEquivNucleotide.symm.injective.ne (Finset.ne_of_mem_erase hz).symm)
    simp only [rateMatrix, Phylogenetics.withDiagonal, ite_true,
      Finset.sum_congr rfl h', Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ]
    simp [Phylogenetics.jc69Rate]
    norm_num [show Fintype.card Phylogenetics.Nucleotide = 4 from rfl]
  · simp [rateMatrix, Phylogenetics.withDiagonal, Phylogenetics.jc69Rate, hxy,
      hQ _ _ (baseEquivNucleotide.symm.injective.ne hxy)]
    ring

/-- The rates from `A` and from `G` into the pyrimidines, and from `C` and from `T` into the
purines, as `Caster.lemma1` states their equality. -/
private theorem rateToClass_RY (M : Matrix Phylogenetics.Nucleotide Phylogenetics.Nucleotide ℝ) :
    (Caster.rateToClass M Caster.classRY .A false = M .A .C + M .A .T ∧
      Caster.rateToClass M Caster.classRY .G false = M .G .C + M .G .T) ∧
    (Caster.rateToClass M Caster.classRY .C true = M .C .A + M .C .G ∧
      Caster.rateToClass M Caster.classRY .T true = M .T .A + M .T .G) := by
  simp only [Caster.rateToClass]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    rw [Finset.sum_filter, Phylogenetics.Nucleotide.sum_univ] <;>
    simp [Caster.classRY, Phylogenetics.Nucleotide.IsPurine]

/-- The rates of LM1 between the classes `R` and `Y` (`Caster.lemma1`), for a matrix whose
relabelling by `σ` has the rates `Q`. -/
private theorem lemma1_relabel {Q : Base → Base → ℝ} {π : Phylogenetics.Nucleotide → ℝ}
    {α β γ δ : ℝ} (hp : Caster.IsLM1Param π α β γ δ) {σ : Phylogenetics.Nucleotide →
      Phylogenetics.Nucleotide}
    (hQ : ∀ x y : Base, x ≠ y → Q x y =
      Caster.lm1Rate π α β γ δ (σ (baseEquivNucleotide x)) (σ (baseEquivNucleotide y))) :
    ∃ M : Matrix Phylogenetics.Nucleotide Phylogenetics.Nucleotide ℝ,
      (∀ x y : Base, x ≠ y → Q x y = M (σ (baseEquivNucleotide x)) (σ (baseEquivNucleotide y))) ∧
      M .A .C + M .A .T = M .G .C + M .G .T ∧ M .C .A + M .C .G = M .T .A + M .T .G := by
  obtain ⟨⟨h1, h2⟩, -⟩ := Caster.lemma1 (α := α) (β := β) (γ := γ) (δ := δ) hp.1
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := rateToClass_RY (Caster.lm1Rate π α β γ δ)
  exact ⟨_, hQ, e1 ▸ e2 ▸ h1, e3 ▸ e4 ▸ h2⟩

/-- **LM1 is the lumpable model of `R/Y`**: if `rateMatrix Q` is an LM1 rate matrix of lean4-caster
(Eq. S1), the rates `Q` are an LM model for `R/Y`. GTR by `Caster.isGTR_of_isLM1`; lumpable by
CASTER's Lemma 1 (`Caster.lemma1`): the rates from `A` and from `G` into the pyrimidines agree, as
do those from `C` and from `T` into the purines. -/
theorem isLM_RY_of_isLM1 {Q : Base → Base → ℝ} {π : Phylogenetics.Nucleotide → ℝ}
    (h : Caster.IsLM1 π (rateMatrix Q)) : IsLM .RY Q := by
  have hπ : toNucleotideFreq (π ∘ baseEquivNucleotide) = π :=
    funext fun x => by simp [toNucleotideFreq]
  refine ⟨isGTR_iff.2 ⟨π ∘ baseEquivNucleotide, by rw [hπ]; exact Caster.isGTR_of_isLM1 h⟩, ?_⟩
  obtain ⟨α, β, γ, δ, hp, hM⟩ := h
  obtain ⟨M, hQ, h1, h2⟩ := lemma1_relabel (Q := Q) (σ := id) hp fun x y hxy => by
    rw [← rateMatrix_apply Q hxy, hM]; rfl
  intro x y hxy
  simp only [Finset.sum_filter, bridge_sum_base]
  cases x <;> cases y <;> simp [Lumping.side, IsPurine] at hxy ⊢ <;> simp [hQ] <;> linarith

/-- **LM2 is the lumpable model of `W/S`**: if `rateMatrix Q` is an LM2 rate matrix of lean4-caster
(LM1 with `G` and `T` exchanged), the rates `Q` are an LM model for `W/S`. The exchange carries the
classes `W = {A, T}`, `S = {C, G}` to the purines and the pyrimidines, and CASTER's Lemma 1 applies
to LM1. -/
theorem isLM_WS_of_isLM2 {Q : Base → Base → ℝ} {π : Phylogenetics.Nucleotide → ℝ}
    (h : Caster.IsLM2 π (rateMatrix Q)) : IsLM .WS Q := by
  have hπ : toNucleotideFreq (π ∘ baseEquivNucleotide) = π :=
    funext fun x => by simp [toNucleotideFreq]
  refine ⟨isGTR_iff.2 ⟨π ∘ baseEquivNucleotide, by rw [hπ]; exact Caster.isGTR_of_isLM2 h⟩, ?_⟩
  obtain ⟨α, β, γ, δ, hp, hM⟩ := h
  obtain ⟨M, hQ, h1, h2⟩ := lemma1_relabel (Q := Q) (σ := Caster.swapGT) hp fun x y hxy => by
    rw [← rateMatrix_apply Q hxy, hM]; rfl
  intro x y hxy
  simp only [Finset.sum_filter, bridge_sum_base]
  cases x <;> cases y <;> simp [Lumping.side] at hxy ⊢ <;> simp [hQ, Caster.swapGT] <;> linarith

/-- **LM3 is the lumpable model of `M/K`**: if `rateMatrix Q` is an LM3 rate matrix of lean4-caster
(LM1 with `G` and `C` exchanged), the rates `Q` are an LM model for `M/K`. -/
theorem isLM_MK_of_isLM3 {Q : Base → Base → ℝ} {π : Phylogenetics.Nucleotide → ℝ}
    (h : Caster.IsLM3 π (rateMatrix Q)) : IsLM .MK Q := by
  have hπ : toNucleotideFreq (π ∘ baseEquivNucleotide) = π :=
    funext fun x => by simp [toNucleotideFreq]
  refine ⟨isGTR_iff.2 ⟨π ∘ baseEquivNucleotide, by rw [hπ]; exact Caster.isGTR_of_isLM3 h⟩, ?_⟩
  obtain ⟨α, β, γ, δ, hp, hM⟩ := h
  obtain ⟨M, hQ, h1, h2⟩ := lemma1_relabel (Q := Q) (σ := Caster.swapGC) hp fun x y hxy => by
    rw [← rateMatrix_apply Q hxy, hM]; rfl
  intro x y hxy
  simp only [Finset.sum_filter, bridge_sum_base]
  cases x <;> cases y <;> simp [Lumping.side] at hxy ⊢ <;> simp [hQ, Caster.swapGC] <;> linarith

end External.Zhang2025
