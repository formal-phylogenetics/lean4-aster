module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Fin

/-!
# CASTER-site on one quartet gene tree

C. Zhang, R. Nielsen, S. Mirarab, *CASTER: Direct species tree inference from whole-genome
alignments*, Science 387 (2025) eadk9688, Materials and methods, Theorem 1 and Fig. 1, C and D, and
its supplementary material, Proposition 2.
CASTER scores a quartet topology by summing over the sites of an alignment a weight of the site
pattern `(x_a, x_b, x_c, x_d)`. Its proof of Theorem 1 shows that "for a quartet, the expected
weight of the topology matching `S` is greater than the alternatives in expectation for every gene":
"Without deep coalescence, the gene tree topology matches `S` and site patterns have a higher
expected weight for `S` than the alternatives."

This file is that step, for one gene tree on the four species with the topology `ab|cd`, pendant
branch lengths `ℓ_a, ℓ_b, ℓ_c, ℓ_d` and internal branch length `ℓ_e`, along which one site evolves
from the equilibrium distribution.

* `f84 π κ ℓ x y`: the probability of the base `y` after a branch of length `ℓ` from `x` under F84
  with base frequencies `π` and transition parameter `κ ≥ 0`: `p 1[x = y] + (q - p) B x y +
  (1 - q) π y`, with `q = e^{-ℓ}`, `p = e^{-(1+κ)ℓ}` and `B x y` the frequency of `y` within the
  class (purine or pyrimidine) of `x`, when `y` is in that class. The branch length is in units in
  which the rate of redrawing a base from `π` is one; a rate that varies along the branch, across
  branches or across sites changes only the lengths;
* `patternProb`: the distribution of the site pattern on the gene tree `ab|cd`;
* `siteWeight π`: the weights of CASTER-site for the topology `ab|cd`, as ASTER implements them:
  `φ_R(x_a, x_b) φ_Y(x_c, x_d) + φ_Y(x_a, x_b) φ_R(x_c, x_d)`, with `φ_R(x, y) = 2 π_A π_G` for two
  equal purines, `-(π_A² + π_G²)` for two distinct purines and `0` otherwise, and `φ_Y` the same for
  pyrimidines. These are the weights of the supplement's counting formula and proof (Eqs. S9 and
  S31); Fig. 1D and the supplementary table (p. S5) print the weights of the columns `R₁R₂Y₁Y₁`
  and `R₁R₁Y₁Y₂` (and their mirror images) exchanged;
* `f84_expected_true`, `f84_expected_alt` (`caster:prop2`): the expected weight of `ab|cd` is
  `8 π_A π_G π_C π_T Π_R Π_Y e^{-(1+κ)(ℓ_a + ℓ_b + ℓ_c + ℓ_d)} (1 - e^{-ℓ_e})`, and those of
  `ac|bd` and `ad|bc` are `0`; so `ab|cd` has the largest expected weight when `ℓ_e > 0`;
* `printedSiteWeight`, `printed_not_consistent`: with the weights of Fig. 1D and of the
  supplementary table as printed, the topology of the gene tree can have a smaller expected weight
  than an alternative, already under F81 (`κ = 0`) and without incomplete lineage sorting;
* `jc69`, `jcWeight`, `jc69_expected_gap` (`caster:prop2`, JC69,
  Fig. 1C): under JC69 the expected weight of `ab|cd` exceeds those of the alternatives, which are
  equal, by `(3/4) e^{-(ℓ_a + ℓ_b + ℓ_c + ℓ_d)} (1 - e^{-ℓ_e})`.

These are proved here. lean4-caster, which this repository requires, proves the same step in its
own terms, with F84 normalized to one expected substitution per unit length (Eq. S35):
`Caster.prop2_f84`, `Caster.prop2_jc69` and `Caster.prop2_site` for the gaps, and
`Caster.printed_not_prop2` for the printed weights. `Aster/External/Zhang2025/Bridge.lean` relates
the two formalizations (`siteWeight_eq_f84Weight`, `expectedWeight_f84_eq`).
-/

@[expose] public noncomputable section

namespace External.Zhang2025

open Finset Real

/-- The four nucleotides. -/
inductive Base | A | C | G | T
  deriving DecidableEq, Fintype

namespace Base

/-- The purines `A`, `G`; the others, `C`, `T`, are the pyrimidines. -/
def IsPurine : Base → Bool
  | A => true
  | G => true
  | _ => false

end Base

open Base

variable (π : Base → ℝ)

/-- The frequency of the purines, `Π_R = π_A + π_G`. -/
def piR : ℝ := π A + π G

/-- The frequency of the pyrimidines, `Π_Y = π_C + π_T`. -/
def piY : ℝ := π C + π T

/-- The frequency of the class (purine or pyrimidine) of `x`. -/
def classFreq (x : Base) : ℝ := if x.IsPurine then piR π else piY π

/-- `B x y`: the frequency of `y` within the class of `x`, when `y` is in that class. -/
def withinClass (x y : Base) : ℝ := if x.IsPurine = y.IsPurine then π y / classFreq π y else 0

/-- **The F84 transition probabilities** along a branch of length `ℓ`, with transition parameter
`κ`. -/
def f84 (κ ℓ : ℝ) (x y : Base) : ℝ :=
  exp (-((1 + κ) * ℓ)) * (if x = y then 1 else 0) +
    (exp (-ℓ) - exp (-((1 + κ) * ℓ))) * withinClass π x y + (1 - exp (-ℓ)) * π y

/-- The distribution of the site pattern `(x_a, x_b, x_c, x_d)` on the gene tree `ab|cd` with
transition probabilities `P` along its branches: the base at the node of `a`, `b` is drawn from
`π`, and each branch transforms it independently. -/
def patternProb (P : ℝ → Base → Base → ℝ) (ℓa ℓb ℓc ℓd ℓe : ℝ) (xa xb xc xd : Base) : ℝ :=
  ∑ u, ∑ v, π u * P ℓe u v * P ℓa u xa * P ℓb u xb * P ℓc v xc * P ℓd v xd

/-- The expected weight, for site-pattern weights `w`, of one site on the gene tree `ab|cd`. -/
def expectedWeight (P : ℝ → Base → Base → ℝ) (ℓa ℓb ℓc ℓd ℓe : ℝ)
    (w : Base → Base → Base → Base → ℝ) : ℝ :=
  ∑ xa, ∑ xb, ∑ xc, ∑ xd, patternProb π P ℓa ℓb ℓc ℓd ℓe xa xb xc xd * w xa xb xc xd

/-- The weights of a topology moved to `ac|bd`: `w_{ac|bd}(x_a, x_b, x_c, x_d) =
w_{ab|cd}(x_a, x_c, x_b, x_d)`. -/
def toACBD (w : Base → Base → Base → Base → ℝ) : Base → Base → Base → Base → ℝ :=
  fun xa xb xc xd => w xa xc xb xd

/-- The weights of a topology moved to `ad|bc`. -/
def toADBC (w : Base → Base → Base → Base → ℝ) : Base → Base → Base → Base → ℝ :=
  fun xa xb xc xd => w xa xd xb xc

/-! ### F84 -/

/-- `φ_R(x, y)`: `2 π_A π_G` for two equal purines, `-(π_A² + π_G²)` for two distinct purines, `0`
otherwise; its mean over two independent purines drawn from `π` is `0`. -/
def phiR (x y : Base) : ℝ :=
  if x.IsPurine ∧ y.IsPurine then (if x = y then 2 * π A * π G else -(π A ^ 2 + π G ^ 2)) else 0

/-- `φ_Y(x, y)`, the same for pyrimidines. -/
def phiY (x y : Base) : ℝ :=
  if ¬ x.IsPurine ∧ ¬ y.IsPurine then (if x = y then 2 * π C * π T else -(π C ^ 2 + π T ^ 2))
  else 0

/-- **The weights of CASTER-site for `ab|cd` under F84**, as ASTER implements them. -/
def siteWeight (xa xb xc xd : Base) : ℝ :=
  phiR π xa xb * phiY π xc xd + phiY π xa xb * phiR π xc xd

/-- **The weights of Fig. 1D and of the supplementary table (p. S5), as printed.** Two purines on
one side of `ab|cd` and two pyrimidines on the other: `4 π_A π_G π_C π_T` when both pairs are
equal, `-2 π_A π_G (π_C² + π_T²)` when the purines differ and the pyrimidines are equal,
`-2 π_C π_T (π_A² + π_G²)` when the purines are equal and the pyrimidines differ,
`(π_A² + π_G²)(π_C² + π_T²)` when both differ; `0` otherwise. -/
def printedSiteWeight (xa xb xc xd : Base) : ℝ :=
  let f : Base → Base → Base → Base → ℝ := fun r₁ r₂ y₁ y₂ =>
    if r₁.IsPurine ∧ r₂.IsPurine ∧ ¬ y₁.IsPurine ∧ ¬ y₂.IsPurine then
      (if r₁ = r₂ then (if y₁ = y₂ then 4 * π A * π G * π C * π T
          else -2 * π C * π T * (π A ^ 2 + π G ^ 2))
        else (if y₁ = y₂ then -2 * π A * π G * (π C ^ 2 + π T ^ 2)
          else (π A ^ 2 + π G ^ 2) * (π C ^ 2 + π T ^ 2)))
    else 0
  f xa xb xc xd + f xc xd xa xb

variable {π}

/-! ### The expected weight as a sum over the internal nodes -/

/-- A sum over the four bases. -/
private theorem sum_base {M : Type*} [AddCommMonoid M] (f : Base → M) :
    ∑ x, f x = f A + f C + f G + f T := by
  rw [show (univ : Finset Base) = {A, C, G, T} from rfl, sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc, add_assoc]

/-- Moving one sum inside two. -/
private theorem sum_comm_three (F : Base → Base → Base → ℝ) :
    ∑ d, ∑ u, ∑ v, F d u v = ∑ u, ∑ v, ∑ d, F d u v := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Moving two sums outside four. -/
private theorem sum_comm_six (F : Base → Base → Base → Base → Base → Base → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ u, ∑ v, F a b c d u v =
      ∑ u, ∑ v, ∑ a, ∑ b, ∑ c, ∑ d, F a b c d u v :=
  calc _ = ∑ a, ∑ b, ∑ c, ∑ u, ∑ v, ∑ d, F a b c d u v :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => sum_comm_three _
    _ = ∑ a, ∑ b, ∑ u, ∑ v, ∑ c, ∑ d, F a b c d u v :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sum_comm_three _
    _ = ∑ a, ∑ u, ∑ v, ∑ b, ∑ c, ∑ d, F a b c d u v :=
        Finset.sum_congr rfl fun _ _ => sum_comm_three _
    _ = _ := sum_comm_three _

/-- The expected weight as a sum over the bases `u` (the node of `a`, `b`) and `v` (the node of
`c`, `d`). -/
private theorem expectedWeight_eq_sum (P : ℝ → Base → Base → ℝ) (ℓa ℓb ℓc ℓd ℓe : ℝ)
    (w : Base → Base → Base → Base → ℝ) :
    expectedWeight π P ℓa ℓb ℓc ℓd ℓe w = ∑ u, ∑ v, π u * P ℓe u v *
      ∑ xa, ∑ xb, ∑ xc, ∑ xd,
        P ℓa u xa * P ℓb u xb * P ℓc v xc * P ℓd v xd * w xa xb xc xd := by
  unfold expectedWeight patternProb
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine (sum_comm_six _).trans ?_
  simp only [mul_assoc]

/-- The expected weight is additive in the weights. -/
private theorem expectedWeight_add (P : ℝ → Base → Base → ℝ) (ℓa ℓb ℓc ℓd ℓe : ℝ)
    (w₁ w₂ : Base → Base → Base → Base → ℝ) :
    expectedWeight π P ℓa ℓb ℓc ℓd ℓe (fun xa xb xc xd => w₁ xa xb xc xd + w₂ xa xb xc xd) =
      expectedWeight π P ℓa ℓb ℓc ℓd ℓe w₁ + expectedWeight π P ℓa ℓb ℓc ℓd ℓe w₂ := by
  simp only [expectedWeight, mul_add, Finset.sum_add_distrib]

/-- The expected weight of a product of weights on the pairs `a, b` and `c, d`. -/
private theorem expectedWeight_mul_ab (P : ℝ → Base → Base → ℝ) (ℓa ℓb ℓc ℓd ℓe : ℝ)
    (f g : Base → Base → ℝ) :
    expectedWeight π P ℓa ℓb ℓc ℓd ℓe (fun xa xb xc xd => f xa xb * g xc xd) =
      ∑ u, ∑ v, π u * P ℓe u v * ((∑ xa, ∑ xb, P ℓa u xa * P ℓb u xb * f xa xb) *
        ∑ xc, ∑ xd, P ℓc v xc * P ℓd v xd * g xc xd) := by
  rw [expectedWeight_eq_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  congr 1
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- The expected weight of a product of weights on the pairs `a, c` and `b, d`. -/
private theorem expectedWeight_mul_ac (P : ℝ → Base → Base → ℝ) (ℓa ℓb ℓc ℓd ℓe : ℝ)
    (f g : Base → Base → ℝ) :
    expectedWeight π P ℓa ℓb ℓc ℓd ℓe (fun xa xb xc xd => f xa xc * g xb xd) =
      ∑ u, ∑ v, π u * P ℓe u v * ((∑ xa, ∑ xc, P ℓa u xa * P ℓc v xc * f xa xc) *
        ∑ xb, ∑ xd, P ℓb u xb * P ℓd v xd * g xb xd) := by
  rw [expectedWeight_eq_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  congr 1
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_)
  ring

/-- The expected weight of a product of weights on the pairs `a, d` and `b, c`. -/
private theorem expectedWeight_mul_ad (P : ℝ → Base → Base → ℝ) (ℓa ℓb ℓc ℓd ℓe : ℝ)
    (f g : Base → Base → ℝ) :
    expectedWeight π P ℓa ℓb ℓc ℓd ℓe (fun xa xb xc xd => f xa xd * g xb xc) =
      ∑ u, ∑ v, π u * P ℓe u v * ((∑ xa, ∑ xd, P ℓa u xa * P ℓd v xd * f xa xd) *
        ∑ xb, ∑ xc, P ℓb u xb * P ℓc v xc * g xb xc) := by
  rw [expectedWeight_eq_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  congr 1
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => (sum_comm_three _).symm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => ?_)
  ring

/-! ### The F84 transition probabilities summed against `φ_R` and `φ_Y` -/

/-- From one class to the other, F84 redraws the base from `π`. -/
private theorem f84_off (κ ℓ : ℝ) {u v : Base} (h : u.IsPurine ≠ v.IsPurine) :
    f84 π κ ℓ u v = (1 - exp (-ℓ)) * π v := by
  have huv : u ≠ v := fun e => h (e ▸ rfl)
  simp [f84, withinClass, huv, h]

/-- From two pyrimidines, both purines are drawn from `π`, under which `φ_R` has mean `0`. -/
private theorem psiR_zero (κ ℓ₁ ℓ₂ : ℝ) {u v : Base} (hu : u.IsPurine = false)
    (hv : v.IsPurine = false) :
    ∑ x, ∑ y, f84 π κ ℓ₁ u x * f84 π κ ℓ₂ v y * phiR π x y = 0 := by
  cases u <;> cases v <;> simp_all [sum_base, phiR, f84, withinClass, classFreq, IsPurine] <;> ring

/-- From two purines, both pyrimidines are drawn from `π`, under which `φ_Y` has mean `0`. -/
private theorem psiY_zero (κ ℓ₁ ℓ₂ : ℝ) {u v : Base} (hu : u.IsPurine = true)
    (hv : v.IsPurine = true) :
    ∑ x, ∑ y, f84 π κ ℓ₁ u x * f84 π κ ℓ₂ v y * phiY π x y = 0 := by
  cases u <;> cases v <;> simp_all [sum_base, phiY, f84, withinClass, classFreq, IsPurine] <;> ring

/-- On the purines, F84 from `C` and from `T` agree. -/
private theorem psiR_indep (κ ℓ₁ ℓ₂ : ℝ) (v : Base) :
    ∑ x, ∑ y, f84 π κ ℓ₁ C x * f84 π κ ℓ₂ v y * phiR π x y =
      ∑ x, ∑ y, f84 π κ ℓ₁ T x * f84 π κ ℓ₂ v y * phiR π x y := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  cases x
  · rw [f84_off κ ℓ₁ (by decide : C.IsPurine ≠ A.IsPurine),
      f84_off κ ℓ₁ (by decide : T.IsPurine ≠ A.IsPurine)]
  · simp [phiR, IsPurine]
  · rw [f84_off κ ℓ₁ (by decide : C.IsPurine ≠ G.IsPurine),
      f84_off κ ℓ₁ (by decide : T.IsPurine ≠ G.IsPurine)]
  · simp [phiR, IsPurine]

/-- On the pyrimidines, F84 from `A` and from `G` agree. -/
private theorem psiY_indep (κ ℓ₁ ℓ₂ : ℝ) (v : Base) :
    ∑ x, ∑ y, f84 π κ ℓ₁ A x * f84 π κ ℓ₂ v y * phiY π x y =
      ∑ x, ∑ y, f84 π κ ℓ₁ G x * f84 π κ ℓ₂ v y * phiY π x y := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  cases x
  · simp [phiY, IsPurine]
  · rw [f84_off κ ℓ₁ (by decide : A.IsPurine ≠ C.IsPurine),
      f84_off κ ℓ₁ (by decide : G.IsPurine ≠ C.IsPurine)]
  · simp [phiY, IsPurine]
  · rw [f84_off κ ℓ₁ (by decide : A.IsPurine ≠ T.IsPurine),
      f84_off κ ℓ₁ (by decide : G.IsPurine ≠ T.IsPurine)]

/-- From a purine drawn from `π` on one branch and a pyrimidine on the other, the mean of `φ_R` is
`0`. -/
private theorem psiR_cancel (κ ℓ₁ ℓ₂ : ℝ) {v : Base} (hv : v.IsPurine = false) :
    π A * ∑ x, ∑ y, f84 π κ ℓ₁ A x * f84 π κ ℓ₂ v y * phiR π x y +
      π G * ∑ x, ∑ y, f84 π κ ℓ₁ G x * f84 π κ ℓ₂ v y * phiR π x y = 0 := by
  cases v <;> simp_all [sum_base, phiR, f84, withinClass, classFreq, IsPurine] <;> ring

/-- From a pyrimidine drawn from `π` on one branch and a purine on the other, the mean of `φ_Y` is
`0`. -/
private theorem psiY_cancel (κ ℓ₁ ℓ₂ : ℝ) {v : Base} (hv : v.IsPurine = true) :
    π C * ∑ x, ∑ y, f84 π κ ℓ₁ C x * f84 π κ ℓ₂ v y * phiY π x y +
      π T * ∑ x, ∑ y, f84 π κ ℓ₁ T x * f84 π κ ℓ₂ v y * phiY π x y = 0 := by
  cases v <;> simp_all [sum_base, phiY, f84, withinClass, classFreq, IsPurine] <;> ring

/-- From one purine drawn from `π` on two branches, the mean of `φ_R`. -/
private theorem phiR_diag (κ ℓ₁ ℓ₂ : ℝ) :
    π A * ∑ x, ∑ y, f84 π κ ℓ₁ A x * f84 π κ ℓ₂ A y * phiR π x y +
      π G * ∑ x, ∑ y, f84 π κ ℓ₁ G x * f84 π κ ℓ₂ G y * phiR π x y =
      2 * π A * π G * piR π * exp (-((1 + κ) * ℓ₁)) * exp (-((1 + κ) * ℓ₂)) := by
  simp [sum_base, phiR, f84, withinClass, classFreq, IsPurine, piR]
  ring

/-- From one pyrimidine drawn from `π` on two branches, the mean of `φ_Y`. -/
private theorem phiY_diag (κ ℓ₁ ℓ₂ : ℝ) :
    π C * ∑ x, ∑ y, f84 π κ ℓ₁ C x * f84 π κ ℓ₂ C y * phiY π x y +
      π T * ∑ x, ∑ y, f84 π κ ℓ₁ T x * f84 π κ ℓ₂ T y * phiY π x y =
      2 * π C * π T * piY π * exp (-((1 + κ) * ℓ₁)) * exp (-((1 + κ) * ℓ₂)) := by
  simp [sum_base, phiY, f84, withinClass, classFreq, IsPurine, piY]
  ring

/-! ### Assembling the sums over the internal nodes -/

/-- The expected weight of `ab|cd` from the sums of `Φ₁`, `Φ₂` over `u` and of `Ψ₁`, `Ψ₂` over `v`
within a class, when only the products `Φ₁ u Ψ₁ v` with `u` a purine and `v` a pyrimidine, and
`Φ₂ u Ψ₂ v` with `u` a pyrimidine and `v` a purine, are nonzero. -/
private theorem assemble_true (Pe : Base → Base → ℝ) (r : ℝ) (Φ₁ Ψ₁ Φ₂ Ψ₂ : Base → ℝ)
    (hPe : ∀ u v, u.IsPurine ≠ v.IsPurine → Pe u v = r * π v)
    (h₁ : Φ₁ C = 0 ∧ Φ₁ T = 0) (h₂ : Ψ₁ A = 0 ∧ Ψ₁ G = 0) (h₃ : Φ₂ A = 0 ∧ Φ₂ G = 0)
    (h₄ : Ψ₂ C = 0 ∧ Ψ₂ T = 0) :
    ∑ u, ∑ v, π u * Pe u v * (Φ₁ u * Ψ₁ v) + ∑ u, ∑ v, π u * Pe u v * (Φ₂ u * Ψ₂ v) =
      r * ((π A * Φ₁ A + π G * Φ₁ G) * (π C * Ψ₁ C + π T * Ψ₁ T) +
        (π C * Φ₂ C + π T * Φ₂ T) * (π A * Ψ₂ A + π G * Ψ₂ G)) := by
  simp only [sum_base, h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2, hPe A C (by decide),
    hPe A T (by decide), hPe G C (by decide), hPe G T (by decide), hPe C A (by decide),
    hPe C G (by decide), hPe T A (by decide), hPe T G (by decide)]
  ring

/-- The expected weight of an alternative is `0` when `Φ₁`, `Ψ₂` behave as the sums against `φ_R`
and `Ψ₁`, `Φ₂` as the sums against `φ_Y`. -/
private theorem assemble_alt (Pe : Base → Base → ℝ) (r : ℝ) (Φ₁ Ψ₁ Φ₂ Ψ₂ : Base → Base → ℝ)
    (hPe : ∀ u v, u.IsPurine ≠ v.IsPurine → Pe u v = r * π v)
    (z₁ : ∀ u v, u.IsPurine = false → v.IsPurine = false → Φ₁ u v = 0)
    (s₁ : ∀ v, Φ₁ C v = Φ₁ T v)
    (c₁ : ∀ v, v.IsPurine = false → π A * Φ₁ A v + π G * Φ₁ G v = 0)
    (z₂ : ∀ u v, u.IsPurine = true → v.IsPurine = true → Ψ₁ u v = 0)
    (s₂ : ∀ v, Ψ₁ A v = Ψ₁ G v)
    (c₂ : ∀ v, v.IsPurine = true → π C * Ψ₁ C v + π T * Ψ₁ T v = 0)
    (z₃ : ∀ u v, u.IsPurine = true → v.IsPurine = true → Φ₂ u v = 0)
    (s₃ : ∀ v, Φ₂ A v = Φ₂ G v)
    (c₃ : ∀ v, v.IsPurine = true → π C * Φ₂ C v + π T * Φ₂ T v = 0)
    (z₄ : ∀ u v, u.IsPurine = false → v.IsPurine = false → Ψ₂ u v = 0)
    (s₄ : ∀ v, Ψ₂ C v = Ψ₂ T v)
    (c₄ : ∀ v, v.IsPurine = false → π A * Ψ₂ A v + π G * Ψ₂ G v = 0) :
    ∑ u, ∑ v, π u * Pe u v * (Φ₁ u v * Ψ₁ u v) +
      ∑ u, ∑ v, π u * Pe u v * (Φ₂ u v * Ψ₂ u v) = 0 := by
  simp only [sum_base, z₁ C C rfl rfl, z₁ C T rfl rfl, z₁ T C rfl rfl, z₁ T T rfl rfl,
    z₂ A A rfl rfl, z₂ A G rfl rfl, z₂ G A rfl rfl, z₂ G G rfl rfl,
    z₃ A A rfl rfl, z₃ A G rfl rfl, z₃ G A rfl rfl, z₃ G G rfl rfl,
    z₄ C C rfl rfl, z₄ C T rfl rfl, z₄ T C rfl rfl, z₄ T T rfl rfl,
    hPe A C (by decide), hPe A T (by decide), hPe G C (by decide), hPe G T (by decide),
    hPe C A (by decide), hPe C G (by decide), hPe T A (by decide), hPe T G (by decide),
    s₁ A, s₁ G, s₂ C, s₂ T, s₃ C, s₃ T, s₄ A, s₄ G]
  linear_combination r * π C * Ψ₁ G C * c₁ C rfl + r * π T * Ψ₁ G T * c₁ T rfl +
    r * π A * Φ₁ T A * c₂ A rfl + r * π G * Φ₁ T G * c₂ G rfl +
    r * π A * Ψ₂ T A * c₃ A rfl + r * π G * Ψ₂ T G * c₃ G rfl +
    r * π C * Φ₂ G C * c₄ C rfl + r * π T * Φ₂ G T * c₄ T rfl

/-- **CASTER-site, the expected weight of the topology of the gene tree** (`caster:prop2`).
lean4-caster proves the gap over the alternatives as `Caster.prop2_f84`. -/
theorem f84_expected_true (κ : ℝ)
    (ℓa ℓb ℓc ℓd ℓe : ℝ) :
    expectedWeight π (f84 π κ) ℓa ℓb ℓc ℓd ℓe (siteWeight π) =
      8 * π A * π G * π C * π T * piR π * piY π *
        exp (-((1 + κ) * (ℓa + ℓb + ℓc + ℓd))) * (1 - exp (-ℓe)) := by
  rw [show siteWeight π = fun xa xb xc xd =>
      phiR π xa xb * phiY π xc xd + phiY π xa xb * phiR π xc xd from rfl,
    expectedWeight_add, expectedWeight_mul_ab, expectedWeight_mul_ab]
  refine (assemble_true (f84 π κ ℓe) (1 - exp (-ℓe)) _ _ _ _ (fun _ _ h => f84_off κ ℓe h)
    ⟨psiR_zero κ ℓa ℓb rfl rfl, psiR_zero κ ℓa ℓb rfl rfl⟩
    ⟨psiY_zero κ ℓc ℓd rfl rfl, psiY_zero κ ℓc ℓd rfl rfl⟩
    ⟨psiY_zero κ ℓa ℓb rfl rfl, psiY_zero κ ℓa ℓb rfl rfl⟩
    ⟨psiR_zero κ ℓc ℓd rfl rfl, psiR_zero κ ℓc ℓd rfl rfl⟩).trans ?_
  rw [phiR_diag, phiY_diag, phiY_diag, phiR_diag,
    show -((1 + κ) * (ℓa + ℓb + ℓc + ℓd)) =
      -((1 + κ) * ℓa) + -((1 + κ) * ℓb) + -((1 + κ) * ℓc) + -((1 + κ) * ℓd) by ring,
    Real.exp_add, Real.exp_add, Real.exp_add]
  ring

/-- **CASTER-site, the expected weights of the alternatives** (`caster:prop2`): `0`.
lean4-caster proves their equality as `Caster.prop2_f84`. -/
theorem f84_expected_alt (κ : ℝ)
    (ℓa ℓb ℓc ℓd ℓe : ℝ) :
    expectedWeight π (f84 π κ) ℓa ℓb ℓc ℓd ℓe (toACBD (siteWeight π)) = 0 ∧
      expectedWeight π (f84 π κ) ℓa ℓb ℓc ℓd ℓe (toADBC (siteWeight π)) = 0 := by
  constructor
  · rw [show toACBD (siteWeight π) = fun xa xb xc xd =>
        phiR π xa xc * phiY π xb xd + phiY π xa xc * phiR π xb xd from rfl,
      expectedWeight_add, expectedWeight_mul_ac, expectedWeight_mul_ac]
    exact assemble_alt (f84 π κ ℓe) (1 - exp (-ℓe)) _ _ _ _ (fun _ _ h => f84_off κ ℓe h)
      (fun _ _ hu hv => psiR_zero κ ℓa ℓc hu hv) (psiR_indep κ ℓa ℓc)
      (fun _ hv => psiR_cancel κ ℓa ℓc hv)
      (fun _ _ hu hv => psiY_zero κ ℓb ℓd hu hv) (psiY_indep κ ℓb ℓd)
      (fun _ hv => psiY_cancel κ ℓb ℓd hv)
      (fun _ _ hu hv => psiY_zero κ ℓa ℓc hu hv) (psiY_indep κ ℓa ℓc)
      (fun _ hv => psiY_cancel κ ℓa ℓc hv)
      (fun _ _ hu hv => psiR_zero κ ℓb ℓd hu hv) (psiR_indep κ ℓb ℓd)
      (fun _ hv => psiR_cancel κ ℓb ℓd hv)
  · rw [show toADBC (siteWeight π) = fun xa xb xc xd =>
        phiR π xa xd * phiY π xb xc + phiY π xa xd * phiR π xb xc from rfl,
      expectedWeight_add, expectedWeight_mul_ad, expectedWeight_mul_ad]
    exact assemble_alt (f84 π κ ℓe) (1 - exp (-ℓe)) _ _ _ _ (fun _ _ h => f84_off κ ℓe h)
      (fun _ _ hu hv => psiR_zero κ ℓa ℓd hu hv) (psiR_indep κ ℓa ℓd)
      (fun _ hv => psiR_cancel κ ℓa ℓd hv)
      (fun _ _ hu hv => psiY_zero κ ℓb ℓc hu hv) (psiY_indep κ ℓb ℓc)
      (fun _ hv => psiY_cancel κ ℓb ℓc hv)
      (fun _ _ hu hv => psiY_zero κ ℓa ℓd hu hv) (psiY_indep κ ℓa ℓd)
      (fun _ hv => psiY_cancel κ ℓa ℓd hv)
      (fun _ _ hu hv => psiR_zero κ ℓb ℓc hu hv) (psiR_indep κ ℓb ℓc)
      (fun _ hv => psiR_cancel κ ℓb ℓc hv)

/-- With positive frequencies and a positive internal branch, the topology of the gene tree has
strictly the largest expected weight. -/
theorem f84_expected_lt (hpos : ∀ x, 0 < π x) (κ : ℝ)
    (ℓa ℓb ℓc ℓd : ℝ) {ℓe : ℝ} (he : 0 < ℓe) :
    expectedWeight π (f84 π κ) ℓa ℓb ℓc ℓd ℓe (toACBD (siteWeight π)) <
        expectedWeight π (f84 π κ) ℓa ℓb ℓc ℓd ℓe (siteWeight π) ∧
      expectedWeight π (f84 π κ) ℓa ℓb ℓc ℓd ℓe (toADBC (siteWeight π)) <
        expectedWeight π (f84 π κ) ℓa ℓb ℓc ℓd ℓe (siteWeight π) := by
  have hA := hpos A
  have hC := hpos C
  have hG := hpos G
  have hT := hpos T
  obtain ⟨h₁, h₂⟩ := f84_expected_alt κ ℓa ℓb ℓc ℓd ℓe
  have he' : 0 < 1 - exp (-ℓe) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos he))
  have h : 0 < expectedWeight π (f84 π κ) ℓa ℓb ℓc ℓd ℓe (siteWeight π) := by
    rw [f84_expected_true κ ℓa ℓb ℓc ℓd ℓe]
    unfold piR piY
    positivity
  exact ⟨h₁ ▸ h, h₂ ▸ h⟩

/-- The weights of Fig. 1D as printed are products of a weight on the purines with the constants
of `φ_Y` and a weight on the pyrimidines with the constants of `φ_R`. -/
private theorem printedSiteWeight_eq :
    printedSiteWeight π = fun xa xb xc xd =>
      (if xa.IsPurine ∧ xb.IsPurine then
          (if xa = xb then 2 * π C * π T else -(π C ^ 2 + π T ^ 2)) else 0) *
        (if ¬ xc.IsPurine ∧ ¬ xd.IsPurine then
          (if xc = xd then 2 * π A * π G else -(π A ^ 2 + π G ^ 2)) else 0) +
      (if ¬ xa.IsPurine ∧ ¬ xb.IsPurine then
          (if xa = xb then 2 * π A * π G else -(π A ^ 2 + π G ^ 2)) else 0) *
        (if xc.IsPurine ∧ xd.IsPurine then
          (if xc = xd then 2 * π C * π T else -(π C ^ 2 + π T ^ 2)) else 0) := by
  funext xa xb xc xd
  simp only [printedSiteWeight]
  cases xa.IsPurine <;> cases xb.IsPurine <;> cases xc.IsPurine <;> cases xd.IsPurine <;>
    simp <;> split_ifs <;> ring

/-- **The weights of Fig. 1D and of the supplementary table, as printed, are not consistent.**
With base frequencies `(π_A, π_C, π_G, π_T) = (2/5, 1/5, 1/10, 3/10)`, under F81 (`κ = 0`), on a
gene tree `ab|cd` with positive branch lengths, the expected printed weight of `ab|cd` is smaller
than that of `ac|bd`. lean4-caster proves the same as `Caster.printed_not_prop2`. -/
theorem printed_not_consistent :
    ∃ (π : Base → ℝ) (ℓa ℓb ℓc ℓd ℓe : ℝ), (∀ x, 0 < π x) ∧ ∑ x, π x = 1 ∧ 0 < ℓa ∧ 0 < ℓb ∧
      0 < ℓc ∧ 0 < ℓd ∧ 0 < ℓe ∧
      expectedWeight π (f84 π 0) ℓa ℓb ℓc ℓd ℓe (printedSiteWeight π) <
        expectedWeight π (f84 π 0) ℓa ℓb ℓc ℓd ℓe (toACBD (printedSiteWeight π)) := by
  set π₀ : Base → ℝ := fun | A => 2 / 5 | C => 1 / 5 | G => 1 / 10 | T => 3 / 10 with hπ₀
  have hex : ∀ r : ℝ, 1 < r → ∃ ℓ : ℝ, 0 < ℓ ∧ exp (-ℓ) = r⁻¹ := fun r hr => by
    obtain ⟨ℓ, hℓ⟩ : r ∈ Set.range exp := by
      rw [Real.range_exp]
      exact (lt_trans one_pos hr : 0 < r)
    exact ⟨ℓ, Real.one_lt_exp_iff.mp (hℓ ▸ hr), by rw [Real.exp_neg, hℓ]⟩
  obtain ⟨ℓ₁, h₁, e₁⟩ := hex (20 / 19) (by norm_num)
  obtain ⟨ℓ₂, h₂, e₂⟩ := hex (5 / 3) (by norm_num)
  obtain ⟨ℓ₃, h₃, e₃⟩ := hex (100 / 99) (by norm_num)
  have hf : ∀ ℓ u x, f84 π₀ 0 ℓ u x = exp (-ℓ) * (if u = x then 1 else 0) + (1 - exp (-ℓ)) * π₀ x :=
    fun ℓ u x => by simp only [f84, add_zero, one_mul, sub_self, zero_mul]
  refine ⟨π₀, ℓ₁, ℓ₁, ℓ₂, ℓ₂, ℓ₃, fun x => by cases x <;> norm_num [hπ₀],
    by rw [sum_base]; norm_num [hπ₀], h₁, h₁, h₂, h₂, h₃, ?_⟩
  have hac : toACBD (printedSiteWeight π₀) = fun xa xb xc xd =>
      (if xa.IsPurine ∧ xc.IsPurine then
          (if xa = xc then 2 * π₀ C * π₀ T else -(π₀ C ^ 2 + π₀ T ^ 2)) else 0) *
        (if ¬ xb.IsPurine ∧ ¬ xd.IsPurine then
          (if xb = xd then 2 * π₀ A * π₀ G else -(π₀ A ^ 2 + π₀ G ^ 2)) else 0) +
      (if ¬ xa.IsPurine ∧ ¬ xc.IsPurine then
          (if xa = xc then 2 * π₀ A * π₀ G else -(π₀ A ^ 2 + π₀ G ^ 2)) else 0) *
        (if xb.IsPurine ∧ xd.IsPurine then
          (if xb = xd then 2 * π₀ C * π₀ T else -(π₀ C ^ 2 + π₀ T ^ 2)) else 0) := by
    rw [printedSiteWeight_eq]; rfl
  rw [hac, printedSiteWeight_eq, expectedWeight_add, expectedWeight_add, expectedWeight_mul_ab,
    expectedWeight_mul_ab, expectedWeight_mul_ac, expectedWeight_mul_ac]
  simp only [sum_base, hf, e₁, e₂, e₃]
  norm_num [hπ₀, IsPurine]

/-! ### JC69 -/

/-- **The JC69 transition probabilities** along a branch of length `ℓ` (F84 with equal
frequencies and `κ = 0`): `e^{-ℓ} 1[x = y] + (1 - e^{-ℓ})/4`. -/
def jc69 (ℓ : ℝ) (x y : Base) : ℝ := exp (-ℓ) * (if x = y then 1 else 0) + (1 - exp (-ℓ)) / 4

/-- **The weights of CASTER-site for `ab|cd` under JC69** (Fig. 1C): `+1` for `XXYY`, `-1/2` for
`XXYZ` and `YZXX`, `0` otherwise (`X`, `Y`, `Z` distinct). -/
def jcWeight (xa xb xc xd : Base) : ℝ :=
  if xa = xb ∧ xc = xd ∧ xa ≠ xc then 1
  else if xa = xb ∧ xc ≠ xd ∧ xa ≠ xc ∧ xa ≠ xd then -1 / 2
  else if xc = xd ∧ xa ≠ xb ∧ xc ≠ xa ∧ xc ≠ xb then -1 / 2
  else 0

/-- JC69 is F84 with equal base frequencies and `κ = 0`. -/
theorem jc69_eq_f84 (ℓ : ℝ) : jc69 ℓ = f84 (fun _ => 1 / 4) 0 ℓ := by
  funext x y
  simp only [jc69, f84, add_zero, one_mul, sub_self, zero_mul]
  ring

/-- The weights of CASTER-site under JC69 from those under F84 with equal frequencies, for the three
ways (`R/Y`, and through `swap C G` and `swap G T` the others) to lump the bases into two pairs, up
to the patterns of four distinct bases. -/
private theorem jcWeight_eq (xa xb xc xd : Base) :
    jcWeight xa xb xc xd =
      32 * (siteWeight (fun _ => 1 / 4) xa xb xc xd +
        siteWeight (fun _ => 1 / 4) (Equiv.swap C G xa) (Equiv.swap C G xb) (Equiv.swap C G xc)
          (Equiv.swap C G xd) +
        siteWeight (fun _ => 1 / 4) (Equiv.swap G T xa) (Equiv.swap G T xb) (Equiv.swap G T xc)
          (Equiv.swap G T xd)) -
      1 / 2 * (if xa ≠ xb ∧ xa ≠ xc ∧ xa ≠ xd ∧ xb ≠ xc ∧ xb ≠ xd ∧ xc ≠ xd then 1 else 0) := by
  cases xa <;> cases xb <;> cases xc <;> cases xd <;>
    norm_num [jcWeight, siteWeight, phiR, phiY, IsPurine, Equiv.swap_apply_of_ne_of_ne]


/-- `jcWeight_eq` for the weights of `ac|bd`. -/
private theorem jcWeight_acbd_eq (xa xb xc xd : Base) :
    toACBD jcWeight xa xb xc xd =
      32 * (toACBD (siteWeight (fun _ => 1 / 4)) xa xb xc xd +
        toACBD (siteWeight (fun _ => 1 / 4)) (Equiv.swap C G xa) (Equiv.swap C G xb)
          (Equiv.swap C G xc) (Equiv.swap C G xd) +
        toACBD (siteWeight (fun _ => 1 / 4)) (Equiv.swap G T xa) (Equiv.swap G T xb)
          (Equiv.swap G T xc) (Equiv.swap G T xd)) -
      1 / 2 * (if xa ≠ xb ∧ xa ≠ xc ∧ xa ≠ xd ∧ xb ≠ xc ∧ xb ≠ xd ∧ xc ≠ xd then 1 else 0) := by
  have hI : (xa ≠ xc ∧ xa ≠ xb ∧ xa ≠ xd ∧ xc ≠ xb ∧ xc ≠ xd ∧ xb ≠ xd) ↔
      (xa ≠ xb ∧ xa ≠ xc ∧ xa ≠ xd ∧ xb ≠ xc ∧ xb ≠ xd ∧ xc ≠ xd) :=
    ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨h₂, h₁, h₃, h₄.symm, h₆, h₅⟩,
      fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨h₂, h₁, h₃, h₄.symm, h₆, h₅⟩⟩
  simp only [toACBD, jcWeight_eq, hI]

/-- `jcWeight_eq` for the weights of `ad|bc`. -/
private theorem jcWeight_adbc_eq (xa xb xc xd : Base) :
    toADBC jcWeight xa xb xc xd =
      32 * (toADBC (siteWeight (fun _ => 1 / 4)) xa xb xc xd +
        toADBC (siteWeight (fun _ => 1 / 4)) (Equiv.swap C G xa) (Equiv.swap C G xb)
          (Equiv.swap C G xc) (Equiv.swap C G xd) +
        toADBC (siteWeight (fun _ => 1 / 4)) (Equiv.swap G T xa) (Equiv.swap G T xb)
          (Equiv.swap G T xc) (Equiv.swap G T xd)) -
      1 / 2 * (if xa ≠ xb ∧ xa ≠ xc ∧ xa ≠ xd ∧ xb ≠ xc ∧ xb ≠ xd ∧ xc ≠ xd then 1 else 0) := by
  have hI : (xa ≠ xd ∧ xa ≠ xb ∧ xa ≠ xc ∧ xd ≠ xb ∧ xd ≠ xc ∧ xb ≠ xc) ↔
      (xa ≠ xb ∧ xa ≠ xc ∧ xa ≠ xd ∧ xb ≠ xc ∧ xb ≠ xd ∧ xc ≠ xd) :=
    ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨h₂, h₃, h₁, h₆, h₄.symm, h₅.symm⟩,
      fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨h₃, h₁, h₂, h₅.symm, h₆.symm, h₄⟩⟩
  simp only [toADBC, jcWeight_eq, hI]

/-- The expected weight is linear in the weights. -/
private theorem expectedWeight_lin (P : ℝ → Base → Base → ℝ) (ℓa ℓb ℓc ℓd ℓe a b : ℝ)
    (w₁ w₂ w₃ w₄ : Base → Base → Base → Base → ℝ) :
    expectedWeight π P ℓa ℓb ℓc ℓd ℓe (fun xa xb xc xd =>
        a * (w₁ xa xb xc xd + w₂ xa xb xc xd + w₃ xa xb xc xd) - b * w₄ xa xb xc xd) =
      a * (expectedWeight π P ℓa ℓb ℓc ℓd ℓe w₁ + expectedWeight π P ℓa ℓb ℓc ℓd ℓe w₂ +
        expectedWeight π P ℓa ℓb ℓc ℓd ℓe w₃) - b * expectedWeight π P ℓa ℓb ℓc ℓd ℓe w₄ := by
  simp only [expectedWeight, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- JC69 is invariant under relabelling the bases. -/
private theorem jc69_perm (σ : Base ≃ Base) (ℓ : ℝ) (u v : Base) :
    jc69 ℓ (σ u) (σ v) = jc69 ℓ u v := by
  simp [jc69, σ.injective.eq_iff]

/-- Under JC69, relabelling the bases in the weights does not change the expected weight. -/
private theorem expectedWeight_jc69_perm (σ : Base ≃ Base) (ℓa ℓb ℓc ℓd ℓe : ℝ)
    (w : Base → Base → Base → Base → ℝ) :
    expectedWeight (fun _ => 1 / 4) (fun ℓ => jc69 ℓ) ℓa ℓb ℓc ℓd ℓe
        (fun xa xb xc xd => w (σ xa) (σ xb) (σ xc) (σ xd)) =
      expectedWeight (fun _ => 1 / 4) (fun ℓ => jc69 ℓ) ℓa ℓb ℓc ℓd ℓe w := by
  have hpp : ∀ xa xb xc xd,
      patternProb (fun _ => 1 / 4) (fun ℓ => jc69 ℓ) ℓa ℓb ℓc ℓd ℓe xa xb xc xd =
        patternProb (fun _ => 1 / 4) (fun ℓ => jc69 ℓ) ℓa ℓb ℓc ℓd ℓe
          (σ xa) (σ xb) (σ xc) (σ xd) := fun xa xb xc xd => by
    unfold patternProb
    exact Fintype.sum_equiv σ _ _ fun u => Fintype.sum_equiv σ _ _ fun v => by
      simp only [jc69_perm]
  unfold expectedWeight
  exact Fintype.sum_equiv σ _ _ fun xa => Fintype.sum_equiv σ _ _ fun xb =>
    Fintype.sum_equiv σ _ _ fun xc => Fintype.sum_equiv σ _ _ fun xd => by
      rw [hpp xa xb xc xd]

/-- Under JC69, the expected weight of weights symmetrized over the three lumpings. -/
private theorem expectedWeight_jc69_sym (ℓa ℓb ℓc ℓd ℓe : ℝ)
    (W w I : Base → Base → Base → Base → ℝ)
    (h : ∀ xa xb xc xd, W xa xb xc xd = 32 * (w xa xb xc xd +
      w (Equiv.swap C G xa) (Equiv.swap C G xb) (Equiv.swap C G xc) (Equiv.swap C G xd) +
      w (Equiv.swap G T xa) (Equiv.swap G T xb) (Equiv.swap G T xc) (Equiv.swap G T xd)) -
      1 / 2 * I xa xb xc xd) :
    expectedWeight (fun _ => 1 / 4) (fun ℓ => jc69 ℓ) ℓa ℓb ℓc ℓd ℓe W =
      96 * expectedWeight (fun _ => 1 / 4) (fun ℓ => jc69 ℓ) ℓa ℓb ℓc ℓd ℓe w -
        1 / 2 * expectedWeight (fun _ => 1 / 4) (fun ℓ => jc69 ℓ) ℓa ℓb ℓc ℓd ℓe I := by
  rw [show W = _ from funext fun xa => funext fun xb => funext fun xc => funext fun xd =>
      h xa xb xc xd,
    expectedWeight_lin, expectedWeight_jc69_perm, expectedWeight_jc69_perm]
  ring

/-- **CASTER-site under JC69** (`caster:prop2`, Fig. 1C): the alternatives have equal expected
weights, and that of `ab|cd` exceeds them by `(3/4) e^{-(ℓ_a + ℓ_b + ℓ_c + ℓ_d)} (1 - e^{-ℓ_e})`.
lean4-caster proves the same as `Caster.prop2_jc69`, with lengths in expected substitutions
(`3/4` of the lengths here). -/
theorem jc69_expected_gap (ℓa ℓb ℓc ℓd ℓe : ℝ) :
    expectedWeight (fun _ => 1 / 4) (fun ℓ => jc69 ℓ) ℓa ℓb ℓc ℓd ℓe jcWeight -
        expectedWeight (fun _ => 1 / 4) (fun ℓ => jc69 ℓ) ℓa ℓb ℓc ℓd ℓe (toACBD jcWeight) =
      3 / 4 * exp (-(ℓa + ℓb + ℓc + ℓd)) * (1 - exp (-ℓe)) ∧
    expectedWeight (fun _ => 1 / 4) (fun ℓ => jc69 ℓ) ℓa ℓb ℓc ℓd ℓe (toACBD jcWeight) =
      expectedWeight (fun _ => 1 / 4) (fun ℓ => jc69 ℓ) ℓa ℓb ℓc ℓd ℓe (toADBC jcWeight) := by
  have hP : (fun ℓ => jc69 ℓ) = f84 (fun _ => 1 / 4) 0 := funext jc69_eq_f84
  have htrue := f84_expected_true (π := fun _ => (1 : ℝ) / 4) 0 ℓa ℓb ℓc ℓd ℓe
  obtain ⟨hac, had⟩ := f84_expected_alt (π := fun _ => (1 : ℝ) / 4) 0 ℓa ℓb ℓc ℓd ℓe
  rw [← hP] at htrue hac had
  rw [expectedWeight_jc69_sym ℓa ℓb ℓc ℓd ℓe jcWeight _ _ jcWeight_eq,
    expectedWeight_jc69_sym ℓa ℓb ℓc ℓd ℓe (toACBD jcWeight) _ _ jcWeight_acbd_eq,
    expectedWeight_jc69_sym ℓa ℓb ℓc ℓd ℓe (toADBC jcWeight) _ _ jcWeight_adbc_eq,
    htrue, hac, had]
  refine ⟨?_, rfl⟩
  simp only [piR, piY, add_zero, one_mul]
  ring

end External.Zhang2025
