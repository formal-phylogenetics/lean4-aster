module

public import Aster.External.Zhang2025.Models
public import Caster.Prop2
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Bridge: CASTER's F84 site weights here and in lean4-caster

This repository (`Aster/External/Zhang2025/Site.lean`) and lean4-caster both formalize the weights
of CASTER-site and the expected weights of a site on one gene tree (Proposition 2 of CASTER's
supplementary material). This file relates the two.

* `baseEquivNucleotide`: the bases `A, C, G, T` here (`Base`) and the nucleotides
  `Phylogenetics.Nucleotide` of lean4-phylogenetics, which lean4-caster uses (in the order
  `A, G, C, T` of Eq. S1), matched by name; `toNucleotideFreq π`: the base frequencies `π` carried
  to the nucleotides;
* `siteWeight_eq_f84Weight`: under this equivalence, `siteWeight π` (the F84 weights of ASTER's
  implementation) is lean4-caster's `Caster.f84Weight` (Eqs. S9 and S31) for the same base
  frequencies; `jcWeight_eq_casterJcWeight`: the same for the JC69 weights of Fig. 1C;
* `f84_eq_transition`: the F84 transition probabilities `f84 π κ ℓ` here are those of the F84
  rate matrix `Phylogenetics.f84Rate`, normalized to one expected substitution per unit length by
  `λ = Phylogenetics.f84Lambda` (Eq. S35), at the length `ℓ / λ`: a length here counts the expected
  redraws of a base from `π`, a length in lean4-caster the expected substitutions. Both models have
  the same transition parameter `κ`. `jc69_eq_transition`: the JC69 transition probabilities
  `jc69 ℓ` here are those of `Phylogenetics.jc69Rate` at the length `3ℓ/4`;
* `expectedWeight_f84_eq`: the expected weight of a site on the gene tree `ab|cd` here is
  lean4-caster's `Caster.expectedSiteWeight` with every branch length divided by `λ`.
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

/-- A sum over the bases. -/
private theorem bridge_sum_base (f : Base → ℝ) : ∑ x, f x = f A + f C + f G + f T := by
  rw [show (univ : Finset Base) = {A, C, G, T} from rfl, sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc, add_assoc]

/-- A sum over the nucleotides. -/
private theorem bridge_sum_nucleotide (f : Phylogenetics.Nucleotide → ℝ) :
    ∑ x, f x = f .A + f .G + f .C + f .T := by
  rw [show (univ : Finset Phylogenetics.Nucleotide) = {.A, .G, .C, .T} from rfl,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
    add_assoc, add_assoc]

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
      bridge_sum_nucleotide, IsPurine, Phylogenetics.Nucleotide.IsPurine] <;>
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
        Phylogenetics.uniformFreq, sum_erase_eq_sub, bridge_sum_nucleotide, hcard,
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

end External.Zhang2025
