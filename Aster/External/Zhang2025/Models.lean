module

public import Aster.External.Zhang2025.Site
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The substitution models of CASTER

Zhang, Nielsen, Mirarab 2025 (CASTER), Materials and methods: "Sites evolve independently under F84
in CASTER-site. For CASTER-pair, we define three models called Lumpable Markovian models (LM1, LM2,
and LM3). Each LM model is a seven-parameter special case of the nine-parameter General Time
Reversible (GTR) model (42) and is strongly two-lumpable: the A, C, G, T alphabet can be lumped
into two letters. Specifically, LM1 pairs the pyrimidine (Y) and purine (R) and is a generalization
of TN93 with one more parameter. The four-parameter model F81 and three-parameter K81 are special
cases of all three LM models."

ASTER (Zhang, Nielsen, Mirarab 2025, Section "CASTER", `sec-caster:pair`, `sec-caster:general`):
"The CASTER-site method uses site patterns, assumes the F84 model ... CASTER-pair models patterns
across pairs of sites but assumes one of three 6-parameter 'lumpable' sub-models of GTR (one is a
generalization of TN93). While CASTER-pair allows a more general model ...".

A model is given by its rates of substitution `Q x y` from `x` to `y ≠ x`; the rate of staying makes
each row sum to zero and plays no role here. The three ways to lump the four bases into two pairs
are `R/Y` (`{A, G} | {C, T}`), `M/K` (`{A, C} | {G, T}`) and `W/S` (`{A, T} | {C, G}`). CASTER's LM1
is the `R/Y` lumping; its main text does not say which of the other two is LM2, and its supplement
obtains LM2 from LM1 "by swapping G with T" (the lumping `W/S`) and LM3 "by swapping G with C" (the
lumping `M/K`, p. S4).

* `IsGTR`, `IsTN93`, `IsF84`, `IsF81`, `IsK81`, `IsJC69`: the models;
* `IsLumpable`, `IsLM`: strong lumpability for a lumping, and the LM models;
* `f84Rate`, `f84_rates`: the F84 rates, an F84 model; `hasDerivAt_f84`: the transition
  probabilities `f84` of `Aster/External/Zhang2025/Site.lean` solve the forward equation of these
  rates.

Parameter counts: CASTER counts the overall rate (GTR nine, LM seven, TN93 six, F84 five, F81 four,
K81 three, JC69 one); ASTER's "6-parameter" LM models count relative rates only. The two counts
describe the same models (`caster_lm1_params`, `caster_lm23_params` in
`Aster/External/Zhang2025/Parameters.lean`: the seven parameters of each LM model are determined
by its rate matrix, and a common factor of its rates is a factor of the matrix).

The inclusions between the models that CASTER and ASTER state are in
`Aster/External/Zhang2025/Inclusions.lean`, proved from lean4-caster's, which are stated for its
rate matrices, LM1 written as in Eq. S1; `Aster/External/Zhang2025/Bridge.lean` relates the
predicates here to these matrices.
-/

@[expose] public noncomputable section

namespace External.Zhang2025

open Finset Real Base

/-- **GTR**: rates `Q x y = r x y · π y` from symmetric, positive exchangeabilities `r` and positive
base frequencies `π` summing to one. -/
def IsGTR (Q : Base → Base → ℝ) : Prop :=
  ∃ (r : Base → Base → ℝ) (π : Base → ℝ), (∀ x y, r x y = r y x) ∧ (∀ x y, x ≠ y → 0 < r x y) ∧
    (∀ x, 0 < π x) ∧ ∑ x, π x = 1 ∧ ∀ x y, x ≠ y → Q x y = r x y * π y

/-- The three ways to lump the four bases into two pairs. -/
inductive Lumping | RY | MK | WS
  deriving DecidableEq

/-- The pair of a base in a lumping: `true` for the pair containing `A`. -/
def Lumping.side : Lumping → Base → Bool
  | .RY, b => b.IsPurine
  | .MK, b => b = A ∨ b = C
  | .WS, b => b = A ∨ b = T

/-- **Strong two-lumpability**: the total rate from a base into the other pair is the same for the
two bases of a pair, so that the pairs evolve as a Markov chain on two letters. -/
def IsLumpable (Q : Base → Base → ℝ) (L : Lumping) : Prop :=
  ∀ x y, L.side x = L.side y →
    ∑ z ∈ univ.filter (fun z => L.side z ≠ L.side x), Q x z =
      ∑ z ∈ univ.filter (fun z => L.side z ≠ L.side y), Q y z

/-- **The lumpable Markovian models** of CASTER: the GTR models strongly two-lumpable for a
lumping; LM1 for `R/Y`. -/
def IsLM (L : Lumping) (Q : Base → Base → ℝ) : Prop := IsGTR Q ∧ IsLumpable Q L

/-- **TN93**: GTR with exchangeability `α_R` between the purines, `α_Y` between the pyrimidines and
`β` for every transversion. -/
def IsTN93 (Q : Base → Base → ℝ) : Prop :=
  ∃ (π : Base → ℝ) (αR αY β : ℝ), 0 < αR ∧ 0 < αY ∧ 0 < β ∧ (∀ x, 0 < π x) ∧ ∑ x, π x = 1 ∧
    ∀ x y, x ≠ y → Q x y =
      (if x.IsPurine = y.IsPurine then (if x.IsPurine then αR else αY) else β) * π y

/-- **F84** with rate `μ > 0` and transition parameter `κ ≥ 0`: `Q x y = μ (π y + κ B x y)`, the
rate of redrawing from `π` plus `κ` times the rate of redrawing within the class. -/
def IsF84 (Q : Base → Base → ℝ) : Prop :=
  ∃ (π : Base → ℝ) (μ κ : ℝ), 0 < μ ∧ 0 ≤ κ ∧ (∀ x, 0 < π x) ∧ ∑ x, π x = 1 ∧
    ∀ x y, x ≠ y → Q x y = μ * (π y + κ * withinClass π x y)

/-- **F81**: `Q x y = μ π y`. -/
def IsF81 (Q : Base → Base → ℝ) : Prop :=
  ∃ (π : Base → ℝ) (μ : ℝ), 0 < μ ∧ (∀ x, 0 < π x) ∧ ∑ x, π x = 1 ∧ ∀ x y, x ≠ y → Q x y = μ * π y

/-- The kind of a substitution in K81: `0` for the transitions `A ↔ G`, `C ↔ T`, `1` for `A ↔ C`,
`G ↔ T`, `2` for `A ↔ T`, `C ↔ G`. -/
def k81Kind (x y : Base) : Fin 3 :=
  if x.IsPurine = y.IsPurine then 0 else if (x = A ∨ x = C) = (y = A ∨ y = C) then 1 else 2

/-- **K81** (Kimura's three-parameter model): equal frequencies and one rate for each kind of
substitution. -/
def IsK81 (Q : Base → Base → ℝ) : Prop :=
  ∃ (α : Fin 3 → ℝ), (∀ i, 0 < α i) ∧ ∀ x y, x ≠ y → Q x y = α (k81Kind x y)

/-- **JC69**: one rate for every substitution. -/
def IsJC69 (Q : Base → Base → ℝ) : Prop := ∃ μ : ℝ, 0 < μ ∧ ∀ x y, x ≠ y → Q x y = μ

/-- A sum over the four bases. -/
private theorem sum_base_four {M : Type*} [AddCommMonoid M] (f : Base → M) :
    ∑ x, f x = f A + f C + f G + f T := by
  rw [show (univ : Finset Base) = {A, C, G, T} from rfl, sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc, add_assoc]

/-! ### F84 as a Markov chain -/

/-- The F84 rates with unit rate: `π y + κ B x y` off the diagonal, minus the row sum on it. -/
def f84Rate (π : Base → ℝ) (κ : ℝ) (x y : Base) : ℝ :=
  if x = y then -(∑ z ∈ univ.erase x, (π z + κ * withinClass π x z))
  else π y + κ * withinClass π x y

/-- The F84 rates are an F84 model. -/
theorem f84_rates {π : Base → ℝ} (hpos : ∀ x, 0 < π x) (hπ : ∑ x, π x = 1) {κ : ℝ} (hκ : 0 ≤ κ) :
    IsF84 (f84Rate π κ) := by
  refine ⟨π, 1, κ, one_pos, hκ, hpos, hπ, fun x y hxy => ?_⟩
  simp [f84Rate, hxy]

/-- **The F84 transition probabilities solve the forward equation of the F84 rates**:
`d/dℓ P(ℓ) = P(ℓ) Q`, with `P(0) = I`, so that `f84` is the transition function of the chain. -/
theorem hasDerivAt_f84 {π : Base → ℝ} (hπ : ∑ x, π x = 1) (hR : piR π ≠ 0) (hY : piY π ≠ 0)
    (κ ℓ : ℝ) (x y : Base) :
    HasDerivAt (fun t => f84 π κ t x y) (∑ z, f84 π κ ℓ x z * f84Rate π κ z y) ℓ ∧
      f84 π κ 0 x y = if x = y then 1 else 0 := by
  refine ⟨?_, by simp [f84]⟩
  have hT : π T = 1 - π A - π C - π G := by rw [sum_base_four] at hπ; linarith
  unfold piR at hR
  unfold piY at hY
  have h1 : HasDerivAt (fun t => exp (-((1 + κ) * t))) (exp (-((1 + κ) * ℓ)) * (-((1 + κ) * 1)))
      ℓ := ((hasDerivAt_id' (x := ℓ)).const_mul (1 + κ)).neg.exp
  have h2 : HasDerivAt (fun t => exp (-t)) (exp (-ℓ) * (-1)) ℓ := (hasDerivAt_id' (x := ℓ)).neg.exp
  refine (((h1.mul_const (if x = y then (1 : ℝ) else 0)).add
    ((h2.sub h1).mul_const (withinClass π x y))).add
      ((h2.const_sub 1).mul_const (π y))).congr_deriv ?_
  simp only [f84, f84Rate]
  generalize exp (-((1 + κ) * ℓ)) = a
  generalize exp (-ℓ) = b
  cases x <;> cases y <;>
    simp [sum_base_four, sum_erase_eq_sub, withinClass, classFreq, piR, piY, IsPurine] <;>
    field_simp <;> rw [hT] <;> ring

end External.Zhang2025
