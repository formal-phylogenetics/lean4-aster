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
are `R/Y` (`{A, G} | {C, T}`), `M/K` (`{A, C} | {G, T}`) and `W/S` (`{A, T} | {C, G}`); CASTER's LM1
is the `R/Y` lumping, and its text does not say which of the other two is LM2.

* `IsGTR`, `IsTN93`, `IsF84`, `IsF81`, `IsK81`, `IsJC69`: the models;
* `IsLumpable`, `IsLM`: strong lumpability for a lumping, and the LM models;
* `isLM_RY_of_isTN93`, `exists_isLM_RY_not_isTN93` (`sec-caster:pair`, `caster:main:lm1-tn93`):
  LM1 contains TN93, strictly;
* `isTN93_of_isF84`, `isLM_RY_of_isF84` (`sec-caster:general`, `caster:main:lm1-tn93`): F84 is a
  TN93 model, hence an LM1 model: the substitution models of CASTER-pair include that of
  CASTER-site;
* `isLM_of_isF81`, `isLM_of_isK81` (`caster:main:f81-k81`): F81 and K81 are LM models for each of
  the three lumpings;
* `isF84_of_isJC69`: JC69 is an F84 model;
* `f84_rates`: the F84 rates are those whose transition probabilities are `f84` of
  `Aster/External/Zhang2025/Site.lean` (`hasDerivAt_f84`: `f84` solves the forward equation
  of these rates).

Parameter counts: CASTER counts the overall rate (GTR nine, LM seven, TN93 six, F84 five, F81 four,
K81 three, JC69 one); ASTER's "6-parameter" LM models count relative rates only. The two counts
describe the same models (`caster_lm1_params`, `caster_lm23_params` in
`Aster/External/Zhang2025/Parameters.lean`: the seven parameters of each LM model are determined
by its rate matrix, and a common factor of its rates is a factor of the matrix).

The inclusions are proved here, from the rate functions. lean4-caster, which this repository
requires, proves them for its rate matrices, LM1 written as in Eq. S1: `Caster.isLM1_of_isTN93`,
`Caster.exists_isLM1_not_isTN93`, `Caster.isTN93_of_isF84`, `Caster.isLMi_of_isF81`,
`Caster.isLMi_of_isK81` and `Caster.isF84_of_isJC69`.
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

/-! ### Inclusions -/

/-- A sum over the four bases. -/
private theorem sum_base_four {M : Type*} [AddCommMonoid M] (f : Base → M) :
    ∑ x, f x = f A + f C + f G + f T := by
  rw [show (univ : Finset Base) = {A, C, G, T} from rfl, sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton, add_assoc, add_assoc]

/-- A K81 model is a GTR model with equal frequencies. -/
private theorem isGTR_of_isK81 {Q : Base → Base → ℝ} (h : IsK81 Q) : IsGTR Q := by
  obtain ⟨α, hα, hQ⟩ := h
  refine ⟨fun x y => 4 * α (k81Kind x y), fun _ => 1 / 4, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y; cases x <;> cases y <;> rfl
  · intro x y _; have := hα (k81Kind x y); positivity
  · intro x; norm_num
  · rw [sum_base_four]; norm_num
  · intro x y hxy; rw [hQ x y hxy]; ring

/-- A K81 model is strongly lumpable for each lumping. -/
private theorem isLumpable_of_isK81 {Q : Base → Base → ℝ} (h : IsK81 Q) (L : Lumping) :
    IsLumpable Q L := by
  obtain ⟨α, -, hQ⟩ := h
  intro x y hxy
  simp only [sum_filter, sum_base_four]
  cases L <;> cases x <;> cases y <;> simp [Lumping.side, IsPurine, hQ, k81Kind] at hxy ⊢ <;> ring

/-- **LM1 contains TN93** (`sec-caster:pair`: "one is a generalization of TN93";
`caster:main:lm1-tn93`). lean4-caster: `Caster.isLM1_of_isTN93`. -/
theorem isLM_RY_of_isTN93 {Q : Base → Base → ℝ} (h : IsTN93 Q) : IsLM .RY Q := by
  obtain ⟨π, αR, αY, β, hαR, hαY, hβ, hpos, hπ, hQ⟩ := h
  refine ⟨⟨fun x y => (if x.IsPurine = y.IsPurine then (if x.IsPurine then αR else αY) else β), π,
    ?_, ?_, hpos, hπ, hQ⟩, ?_⟩
  · intro x y; cases x <;> cases y <;> rfl
  · intro x y _; cases x <;> cases y <;> simp [IsPurine, hαR, hαY, hβ]
  · intro x y hxy
    simp only [sum_filter, sum_base_four]
    cases x <;> cases y <;> simp [Lumping.side, IsPurine, hQ] at hxy ⊢

/-- The inclusion is strict: LM1 has a model that is not TN93 (`caster:main:lm1-tn93`).
lean4-caster: `Caster.exists_isLM1_not_isTN93`. -/
theorem exists_isLM_RY_not_isTN93 : ∃ Q : Base → Base → ℝ, IsLM .RY Q ∧ ¬ IsTN93 Q := by
  have hK : IsK81 (fun x y => ![1 / 4, 1 / 4, 3 / 4] (k81Kind x y)) :=
    ⟨![1 / 4, 1 / 4, 3 / 4], fun i => by fin_cases i <;> norm_num, fun _ _ _ => rfl⟩
  refine ⟨_, ⟨isGTR_of_isK81 hK, isLumpable_of_isK81 hK .RY⟩, ?_⟩
  rintro ⟨π, αR, αY, β, -, -, -, -, -, hQ⟩
  have hAC := hQ A C (by decide)
  have hGC := hQ G C (by decide)
  simp [k81Kind, IsPurine] at hAC hGC
  linarith

/-- F84 is a TN93 model (`caster:main:lm1-tn93`). lean4-caster: `Caster.isTN93_of_isF84`. -/
theorem isTN93_of_isF84 {Q : Base → Base → ℝ} (h : IsF84 Q) : IsTN93 Q := by
  obtain ⟨π, μ, κ, hμ, hκ, hpos, hπ, hQ⟩ := h
  have hR : 0 < piR π := add_pos (hpos A) (hpos G)
  have hY : 0 < piY π := add_pos (hpos C) (hpos T)
  refine ⟨π, μ * (1 + κ / piR π), μ * (1 + κ / piY π), μ, by positivity, by positivity, hμ, hpos,
    hπ, ?_⟩
  intro x y hxy
  rw [hQ x y hxy]
  cases x <;> cases y <;> simp [IsPurine, withinClass, classFreq] at hxy ⊢ <;> ring

/-- **The model of CASTER-pair includes that of CASTER-site** (`sec-caster:general`,
`caster:main:lm1-tn93`): every F84 model is an LM1 model. -/
theorem isLM_RY_of_isF84 {Q : Base → Base → ℝ} (h : IsF84 Q) : IsLM .RY Q :=
  isLM_RY_of_isTN93 (isTN93_of_isF84 h)

/-- F81 is an LM model for each lumping (`caster:main:f81-k81`). lean4-caster:
`Caster.isLMi_of_isF81`. -/
theorem isLM_of_isF81 {Q : Base → Base → ℝ} (h : IsF81 Q) (L : Lumping) : IsLM L Q := by
  obtain ⟨π, μ, hμ, hpos, hπ, hQ⟩ := h
  refine ⟨⟨fun _ _ => μ, π, fun _ _ => rfl, fun _ _ _ => hμ, hpos, hπ, hQ⟩, ?_⟩
  intro x y hxy
  simp only [sum_filter, sum_base_four]
  cases L <;> cases x <;> cases y <;> simp [Lumping.side, IsPurine, hQ] at hxy ⊢

/-- K81 is an LM model for each lumping (`caster:main:f81-k81`). lean4-caster:
`Caster.isLMi_of_isK81`. -/
theorem isLM_of_isK81 {Q : Base → Base → ℝ} (h : IsK81 Q) (L : Lumping) : IsLM L Q := by
  exact ⟨isGTR_of_isK81 h, isLumpable_of_isK81 h L⟩

/-- JC69 is an F84 model. lean4-caster: `Caster.isF84_of_isJC69`. -/
theorem isF84_of_isJC69 {Q : Base → Base → ℝ} (h : IsJC69 Q) : IsF84 Q := by
  obtain ⟨μ, hμ, hQ⟩ := h
  refine ⟨fun _ => 1 / 4, 4 * μ, 0, by positivity, le_rfl, fun _ => by norm_num, ?_, ?_⟩
  · rw [sum_base_four]; norm_num
  · intro x y hxy; rw [hQ x y hxy]; ring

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
