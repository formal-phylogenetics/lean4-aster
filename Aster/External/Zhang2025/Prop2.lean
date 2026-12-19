module

public import Aster.External.Zhang2025.Bridge

/-!
# CASTER's Proposition 2 for CASTER-site, from lean4-caster

C. Zhang, R. Nielsen, S. Mirarab, *CASTER: Direct species tree inference from whole-genome
alignments*, Science 387 (2025) eadk9688, supplementary material, Proposition 2 (Eq. S21): on a gene
tree with the unrooted topology `ab|cd`, pendant lengths `ℓ_a, ℓ_b, ℓ_c, ℓ_d` and internal length
`ℓ_e`, the expected weight of `ab|cd` exceeds those of `ac|bd` and `ad|bc`, which are equal, by
`γ e^{-α(ℓ_a + ℓ_b + ℓ_c + ℓ_d)} (1 - e^{-β ℓ_e})` for constants `α, β, γ > 0` of the model. The
main text sums it up: "Without deep coalescence, the gene tree topology matches `S` and site
patterns have a higher expected weight for `S` than the alternatives."

The model, the weights and the expected weights are those of `Aster/External/Zhang2025/Site.lean`:
the bases `A, C, G, T`, and lengths counting the expected redraws of a base from `π`. Each statement
is proved from lean4-caster's, through the bridges of `Aster/External/Zhang2025/Bridge.lean`: the
bases and the nucleotides of lean4-phylogenetics matched by name, the lengths in expected
substitutions (F84 normalized by `λ` of Eq. S35, JC69 by `4/3`), and the weights.

* `f84_expected_gap` (`caster:prop2`): under F84 the gap is
  `8 π_A π_G π_C π_T Π_R Π_Y e^{-(1+κ)(ℓ_a + ℓ_b + ℓ_c + ℓ_d)} (1 - e^{-ℓ_e})` and the alternatives
  have equal expected weights (`Caster.prop2_f84`: `α = λ(1 + κ)`, `β = λ` in substitutions), for
  positive frequencies summing to one and `κ ≥ 0`. The expected weights themselves, the
  alternatives' `0`, are computed in `Aster/External/Zhang2025/Site.lean` (`f84_expected_true`,
  `f84_expected_alt`);
* `printed_not_consistent`: with the weights of Fig. 1D and of the supplementary table as printed,
  an alternative can have the larger expected weight, already under F81 (`κ = 0`) and without
  incomplete lineage sorting (`Caster.printed_not_prop2`);
* `jc69_expected_gap` (`caster:prop2`, Fig. 1C): under JC69 the gap is
  `(3/4) e^{-(ℓ_a + ℓ_b + ℓ_c + ℓ_d)} (1 - e^{-ℓ_e})` and the alternatives have equal expected
  weights (`Caster.prop2_jc69`: `α = β = 4/3`, `γ = 3/4` in substitutions).
-/

@[expose] public noncomputable section

namespace External.Zhang2025

open Finset Base

/-- The F84 weights of `ab|cd`, `ac|bd` and `ad|bc` carried to the nucleotides are lean4-caster's.
-/
private theorem siteWeight_carry (π : Base → ℝ) :
    (fun xa xb xc xd => siteWeight π (baseEquivNucleotide.symm xa)
        (baseEquivNucleotide.symm xb) (baseEquivNucleotide.symm xc)
        (baseEquivNucleotide.symm xd)) = Caster.f84Weight (toNucleotideFreq π) ∧
    (fun xa xb xc xd => toACBD (siteWeight π) (baseEquivNucleotide.symm xa)
        (baseEquivNucleotide.symm xb) (baseEquivNucleotide.symm xc)
        (baseEquivNucleotide.symm xd)) = Caster.toACBD (Caster.f84Weight (toNucleotideFreq π)) ∧
    (fun xa xb xc xd => toADBC (siteWeight π) (baseEquivNucleotide.symm xa)
        (baseEquivNucleotide.symm xb) (baseEquivNucleotide.symm xc)
        (baseEquivNucleotide.symm xd)) = Caster.toADBC (Caster.f84Weight (toNucleotideFreq π)) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext xa xb xc xd <;>
    simp only [toACBD, toADBC, Caster.toACBD, Caster.toADBC, siteWeight_eq_f84Weight,
      Equiv.apply_symm_apply]

/-- **CASTER-site under F84** (`caster:prop2`, Eq. S21 with the constants of Eq. S33). For positive
base frequencies `π` summing to one and `κ ≥ 0`, on the gene tree `ab|cd`, the expected weight of
`ab|cd` exceeds that of `ac|bd` by `8 π_A π_G π_C π_T Π_R Π_Y e^{-(1+κ)(ℓ_a + ℓ_b + ℓ_c + ℓ_d)}
(1 - e^{-ℓ_e})`, and `ac|bd` and `ad|bc` have equal expected weights. lean4-caster:
`Caster.prop2_f84`, in lengths of expected substitutions (`ℓ / λ`). -/
theorem f84_expected_gap {π : Base → ℝ} (hpos : ∀ x, 0 < π x) (hπ : ∑ x, π x = 1) {κ : ℝ}
    (hκ : 0 ≤ κ) (ℓa ℓb ℓc ℓd ℓe : ℝ) :
    expectedWeight π (f84 π κ) ℓa ℓb ℓc ℓd ℓe (siteWeight π) -
        8 * π A * π G * π C * π T * piR π * piY π *
          Real.exp (-((1 + κ) * (ℓa + ℓb + ℓc + ℓd))) * (1 - Real.exp (-ℓe)) =
      expectedWeight π (f84 π κ) ℓa ℓb ℓc ℓd ℓe (toACBD (siteWeight π)) ∧
    expectedWeight π (f84 π κ) ℓa ℓb ℓc ℓd ℓe (toACBD (siteWeight π)) =
      expectedWeight π (f84 π κ) ℓa ℓb ℓc ℓd ℓe (toADBC (siteWeight π)) := by
  have hπ' := isPosDist_toNucleotideFreq.2 ⟨hpos, hπ⟩
  have hlam := f84Lambda_toNucleotideFreq_pos hpos hπ hκ
  obtain ⟨hw, hw1, hw2⟩ := siteWeight_carry π
  rw [expectedWeight_f84_eq hpos hπ hκ, expectedWeight_f84_eq hpos hπ hκ,
    expectedWeight_f84_eq hpos hπ hκ, hw, hw1, hw2]
  set lam := Phylogenetics.f84Lambda (toNucleotideFreq π) κ
  obtain ⟨h1, h2⟩ := Caster.prop2_f84 hπ' (κ := κ) (ℓa / lam) (ℓb / lam) (ℓc / lam) (ℓd / lam)
    (ℓe / lam)
  refine ⟨?_, h2⟩
  rw [← h1]
  have e1 : -(lam * (1 + κ)) * (ℓa / lam + ℓb / lam + ℓc / lam + ℓd / lam) =
      -((1 + κ) * (ℓa + ℓb + ℓc + ℓd)) := by
    field_simp
  have e2 : -lam * (ℓe / lam) = -ℓe := by
    field_simp
  rw [e1, e2]
  simp only [toNucleotideFreq, Function.comp_apply, Phylogenetics.piR, Phylogenetics.piY, piR,
    piY, baseEquivNucleotide_symm_A, baseEquivNucleotide_symm_C, baseEquivNucleotide_symm_G,
    baseEquivNucleotide_symm_T]
  ring

/-- **The weights of Fig. 1D and of the supplementary table, as printed, are not consistent.**
With some positive base frequencies summing to one, under F81 (`κ = 0`), on a gene tree `ab|cd` with
positive branch lengths, the expected printed weight of `ab|cd` is smaller than that of `ac|bd`.
lean4-caster: `Caster.printed_not_prop2`, with the frequencies `(π_A, π_C, π_G, π_T) =
(2/5, 1/5, 1/10, 3/10)`. -/
theorem printed_not_consistent :
    ∃ (π : Base → ℝ) (ℓa ℓb ℓc ℓd ℓe : ℝ), (∀ x, 0 < π x) ∧ ∑ x, π x = 1 ∧ 0 < ℓa ∧ 0 < ℓb ∧
      0 < ℓc ∧ 0 < ℓd ∧ 0 < ℓe ∧
      expectedWeight π (f84 π 0) ℓa ℓb ℓc ℓd ℓe (printedSiteWeight π) <
        expectedWeight π (f84 π 0) ℓa ℓb ℓc ℓd ℓe (toACBD (printedSiteWeight π)) := by
  obtain ⟨π', ℓa, ℓb, ℓc, ℓd, ℓe, hπ', ha, hb, hc, hd, he, hlt⟩ := Caster.printed_not_prop2
  set π : Base → ℝ := π' ∘ baseEquivNucleotide
  have hπ'eq : toNucleotideFreq π = π' := funext fun x => by simp [π, toNucleotideFreq]
  obtain ⟨hpos, hsum⟩ := isPosDist_toNucleotideFreq.1 (hπ'eq ▸ hπ')
  have hlam := f84Lambda_toNucleotideFreq_pos hpos hsum le_rfl
  have hw : (fun xa xb xc xd => printedSiteWeight π (baseEquivNucleotide.symm xa)
      (baseEquivNucleotide.symm xb) (baseEquivNucleotide.symm xc)
      (baseEquivNucleotide.symm xd)) = Caster.f84PrintedWeight π' := by
    funext xa xb xc xd
    rw [printedSiteWeight_eq_f84PrintedWeight, hπ'eq]
    simp only [Equiv.apply_symm_apply]
  have hw1 : (fun xa xb xc xd => toACBD (printedSiteWeight π) (baseEquivNucleotide.symm xa)
      (baseEquivNucleotide.symm xb) (baseEquivNucleotide.symm xc)
      (baseEquivNucleotide.symm xd)) = Caster.toACBD (Caster.f84PrintedWeight π') := by
    funext xa xb xc xd
    simp only [toACBD, Caster.toACBD]
    rw [printedSiteWeight_eq_f84PrintedWeight, hπ'eq]
    simp only [Equiv.apply_symm_apply]
  generalize hlam' : Phylogenetics.f84Lambda (toNucleotideFreq π) 0 = lam at hlam
  refine ⟨π, lam * ℓa, lam * ℓb, lam * ℓc, lam * ℓd, lam * ℓe, hpos, hsum,
    mul_pos hlam ha, mul_pos hlam hb, mul_pos hlam hc, mul_pos hlam hd, mul_pos hlam he, ?_⟩
  rw [expectedWeight_f84_eq hpos hsum le_rfl, expectedWeight_f84_eq hpos hsum le_rfl, hw, hw1,
    hlam']
  simp only [mul_div_cancel_left₀ _ hlam.ne']
  rw [hπ'eq]
  exact hlt

/-- The JC69 weights of `ab|cd`, `ac|bd` and `ad|bc` carried to the nucleotides are lean4-caster's.
-/
private theorem jcWeight_carry :
    (fun xa xb xc xd => jcWeight (baseEquivNucleotide.symm xa) (baseEquivNucleotide.symm xb)
        (baseEquivNucleotide.symm xc) (baseEquivNucleotide.symm xd)) = Caster.jcWeight ∧
    (fun xa xb xc xd => toACBD jcWeight (baseEquivNucleotide.symm xa)
        (baseEquivNucleotide.symm xb) (baseEquivNucleotide.symm xc)
        (baseEquivNucleotide.symm xd)) = Caster.toACBD Caster.jcWeight ∧
    (fun xa xb xc xd => toADBC jcWeight (baseEquivNucleotide.symm xa)
        (baseEquivNucleotide.symm xb) (baseEquivNucleotide.symm xc)
        (baseEquivNucleotide.symm xd)) = Caster.toADBC Caster.jcWeight := by
  refine ⟨?_, ?_, ?_⟩ <;> funext xa xb xc xd <;>
    simp only [toACBD, toADBC, Caster.toACBD, Caster.toADBC, jcWeight_eq_casterJcWeight,
      Equiv.apply_symm_apply]

/-- **CASTER-site under JC69** (`caster:prop2`, Eq. S21 with the constants of Eq. S30, Fig. 1C): the
alternatives have equal expected weights, and that of `ab|cd` exceeds them by
`(3/4) e^{-(ℓ_a + ℓ_b + ℓ_c + ℓ_d)} (1 - e^{-ℓ_e})`. lean4-caster: `Caster.prop2_jc69`, in lengths
of expected substitutions (`3/4` of the lengths here). -/
theorem jc69_expected_gap (ℓa ℓb ℓc ℓd ℓe : ℝ) :
    expectedWeight (fun _ => 1 / 4) (fun ℓ => jc69 ℓ) ℓa ℓb ℓc ℓd ℓe jcWeight -
        expectedWeight (fun _ => 1 / 4) (fun ℓ => jc69 ℓ) ℓa ℓb ℓc ℓd ℓe (toACBD jcWeight) =
      3 / 4 * Real.exp (-(ℓa + ℓb + ℓc + ℓd)) * (1 - Real.exp (-ℓe)) ∧
    expectedWeight (fun _ => 1 / 4) (fun ℓ => jc69 ℓ) ℓa ℓb ℓc ℓd ℓe (toACBD jcWeight) =
      expectedWeight (fun _ => 1 / 4) (fun ℓ => jc69 ℓ) ℓa ℓb ℓc ℓd ℓe (toADBC jcWeight) := by
  obtain ⟨hw, hw1, hw2⟩ := jcWeight_carry
  rw [expectedWeight_jc69_eq, expectedWeight_jc69_eq, expectedWeight_jc69_eq, hw, hw1, hw2]
  obtain ⟨h1, h2⟩ := Caster.prop2_jc69 (3 / 4 * ℓa) (3 / 4 * ℓb) (3 / 4 * ℓc) (3 / 4 * ℓd)
    (3 / 4 * ℓe)
  refine ⟨?_, h2⟩
  have e1 : -(4 / 3 : ℝ) * (3 / 4 * ℓa + 3 / 4 * ℓb + 3 / 4 * ℓc + 3 / 4 * ℓd) =
      -(ℓa + ℓb + ℓc + ℓd) := by ring
  have e2 : -(4 / 3 : ℝ) * (3 / 4 * ℓe) = -ℓe := by ring
  rw [e1, e2] at h1
  linarith

end External.Zhang2025
