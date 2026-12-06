module

public import Aster.External.Zhang2025.Models

/-!
# CASTER-pair on one quartet gene tree

Zhang, Nielsen, Mirarab 2025 (CASTER), Materials and methods: "CASTER-pair assumes a pair of sites
evolve independently under one of LM model", and Theorem 1 covers "LM models using the associated
site pattern weights". For a lumping of the four bases into two pairs (`Lumping`), CASTER-pair looks
only at the lumped letters of the two sites of a pair: for species `x`, `y` and a site `s`,
`D_s(x, y)` is `1` when the lumped letters of `x` and `y` at the site `s` differ.

* `lump p r ℓ`: the two-state chain of the lumped letters, with frequency `p` of the letter `true`
  and total rate `r` between the two letters: over a branch of length `ℓ` the letter is kept with
  probability `e^{-rℓ}` and redrawn from `(p, 1 - p)` otherwise;
* `isLumpedChain`: for a strongly two-lumpable model, as the LM models are, the lumped letters of a
  site follow this chain: the probability of reaching the pair `t` from `x` is
  `lump p r ℓ (side x) t`, for every transition function of the model (a solution of the forward
  equation from the identity);
* `pairWeight p`: the weights of CASTER-pair for the topology `ab|cd`, as ASTER implements them:
  `(2pq - D₂(a, b))(2pq - D₁(c, d)) + (2pq - D₁(a, b))(2pq - D₂(c, d))`, with `q = 1 - p`;
* `pair_expected_true`, `pair_expected_alt`, `pair_expected_lt` (`caster:pair:gene`): for two
  independent sites on the gene tree `ab|cd`, the expected weight of `ab|cd` is
  `8 p² q² e^{-r(ℓ_a + ℓ_b + ℓ_c + ℓ_d)}`, and those of `ac|bd` and `ad|bc` are
  `8 p² q² e^{-r(ℓ_a + ℓ_b + ℓ_c + ℓ_d + 2 ℓ_e)}`: the topology of the gene tree has the largest
  expected weight when `ℓ_e > 0`.
-/

@[expose] public noncomputable section

namespace External.Zhang2025

open Finset Real

/-- **The two-state chain of the lumped letters.** -/
def lump (p r ℓ : ℝ) (s t : Bool) : ℝ :=
  exp (-(r * ℓ)) * (if s = t then 1 else 0) + (1 - exp (-(r * ℓ))) * (if t then p else 1 - p)

/-- The distribution of the lumped letters `x` of one site at the leaves `a, b, c, d` of the gene
tree `ab|cd`, the letter at the node of `a, b` drawn from `(p, 1 - p)`. -/
def lumpPattern (p r ℓa ℓb ℓc ℓd ℓe : ℝ) (x : Fin 4 → Bool) : ℝ :=
  ∑ u, ∑ v, (if u then p else 1 - p) * lump p r ℓe u v * lump p r ℓa u (x 0) *
    lump p r ℓb u (x 1) * lump p r ℓc v (x 2) * lump p r ℓd v (x 3)

/-- `D(x, y)`: the lumped letters differ. -/
def differ (s t : Bool) : ℝ := if s = t then 0 else 1

/-- **The weights of CASTER-pair for `ab|cd`**, as ASTER implements them, for the lumped letters
`x` of the first site and `y` of the second site. -/
def pairWeight (p : ℝ) (x y : Fin 4 → Bool) : ℝ :=
  (2 * p * (1 - p) - differ (y 0) (y 1)) * (2 * p * (1 - p) - differ (x 2) (x 3)) +
    (2 * p * (1 - p) - differ (x 0) (x 1)) * (2 * p * (1 - p) - differ (y 2) (y 3))

/-- The weights of a topology moved to `ac|bd`, on the lumped letters. -/
def pairToACBD (w : (Fin 4 → Bool) → (Fin 4 → Bool) → ℝ) : (Fin 4 → Bool) → (Fin 4 → Bool) → ℝ :=
  fun x y => w (x ∘ ![0, 2, 1, 3]) (y ∘ ![0, 2, 1, 3])

/-- The weights of a topology moved to `ad|bc`, on the lumped letters. -/
def pairToADBC (w : (Fin 4 → Bool) → (Fin 4 → Bool) → ℝ) : (Fin 4 → Bool) → (Fin 4 → Bool) → ℝ :=
  fun x y => w (x ∘ ![0, 3, 1, 2]) (y ∘ ![0, 3, 1, 2])

/-- The expected weight of a pair of independent sites on the gene tree `ab|cd`. -/
def pairExpected (p r ℓa ℓb ℓc ℓd ℓe : ℝ) (w : (Fin 4 → Bool) → (Fin 4 → Bool) → ℝ) : ℝ :=
  ∑ x, ∑ y, lumpPattern p r ℓa ℓb ℓc ℓd ℓe x * lumpPattern p r ℓa ℓb ℓc ℓd ℓe y * w x y

/-! ### Expected weights -/

/-- A sum over `Fin (n + 1) → Bool`, split at the first letter. -/
private theorem sum_fin_succ_bool {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, F x = ∑ a, ∑ x : Fin n → Bool, F (Fin.cons a x) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  rfl

/-- A sum over the lumped letters of the four leaves. -/
private theorem sum_fin_four_bool (F : (Fin 4 → Bool) → ℝ) :
    ∑ x, F x = ∑ a, ∑ b, ∑ c, ∑ d, F ![a, b, c, d] := by
  simp only [sum_fin_succ_bool, Fintype.sum_unique]
  rfl

/-- The expected value of `2pq - D(x i, x j)` at one site, for each pair of leaves `i, j`: `2pq`
times `e^{-r d}` for the length `d` of the path between the two leaves. -/
private theorem site_expected (p r ℓa ℓb ℓc ℓd ℓe : ℝ) :
    (∑ x, lumpPattern p r ℓa ℓb ℓc ℓd ℓe x * (2 * p * (1 - p) - differ (x 0) (x 1)) =
      2 * p * (1 - p) * (exp (-(r * ℓa)) * exp (-(r * ℓb)))) ∧
    (∑ x, lumpPattern p r ℓa ℓb ℓc ℓd ℓe x * (2 * p * (1 - p) - differ (x 2) (x 3)) =
      2 * p * (1 - p) * (exp (-(r * ℓc)) * exp (-(r * ℓd)))) ∧
    (∑ x, lumpPattern p r ℓa ℓb ℓc ℓd ℓe x * (2 * p * (1 - p) - differ (x 0) (x 2)) =
      2 * p * (1 - p) * (exp (-(r * ℓa)) * exp (-(r * ℓc)) * exp (-(r * ℓe)))) ∧
    (∑ x, lumpPattern p r ℓa ℓb ℓc ℓd ℓe x * (2 * p * (1 - p) - differ (x 1) (x 3)) =
      2 * p * (1 - p) * (exp (-(r * ℓb)) * exp (-(r * ℓd)) * exp (-(r * ℓe)))) ∧
    (∑ x, lumpPattern p r ℓa ℓb ℓc ℓd ℓe x * (2 * p * (1 - p) - differ (x 0) (x 3)) =
      2 * p * (1 - p) * (exp (-(r * ℓa)) * exp (-(r * ℓd)) * exp (-(r * ℓe)))) ∧
    (∑ x, lumpPattern p r ℓa ℓb ℓc ℓd ℓe x * (2 * p * (1 - p) - differ (x 1) (x 2)) =
      2 * p * (1 - p) * (exp (-(r * ℓb)) * exp (-(r * ℓc)) * exp (-(r * ℓe)))) := by
  simp only [sum_fin_four_bool, lumpPattern, lump, differ, Fintype.sum_bool,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false, mul_one, mul_zero,
    zero_add]
  generalize exp (-(r * ℓa)) = ea
  generalize exp (-(r * ℓb)) = eb
  generalize exp (-(r * ℓc)) = ec
  generalize exp (-(r * ℓd)) = ed
  generalize exp (-(r * ℓe)) = ee
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- The expected weight of a pair of independent sites, for weights that are a sum of two products
of a function of the first site and a function of the second. -/
private theorem pairExpected_eq (p r ℓa ℓb ℓc ℓd ℓe : ℝ)
    (w : (Fin 4 → Bool) → (Fin 4 → Bool) → ℝ) (F G F' G' : (Fin 4 → Bool) → ℝ)
    (hw : ∀ x y, w x y = F x * G y + F' x * G' y) :
    pairExpected p r ℓa ℓb ℓc ℓd ℓe w =
      (∑ x, lumpPattern p r ℓa ℓb ℓc ℓd ℓe x * F x) *
          (∑ y, lumpPattern p r ℓa ℓb ℓc ℓd ℓe y * G y) +
        (∑ x, lumpPattern p r ℓa ℓb ℓc ℓd ℓe x * F' x) *
          (∑ y, lumpPattern p r ℓa ℓb ℓc ℓd ℓe y * G' y) := by
  rw [sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [hw]
  ring

/-- The factor `e^{-r d}` of a path, branch by branch. -/
private theorem exp_neg_mul_add (r a b : ℝ) :
    exp (-(r * (a + b))) = exp (-(r * a)) * exp (-(r * b)) := by
  rw [← exp_add]
  ring_nf

/-- **CASTER-pair, the expected weight of the topology of the gene tree** (`caster:pair:gene`). -/
theorem pair_expected_true (p r ℓa ℓb ℓc ℓd ℓe : ℝ) :
    pairExpected p r ℓa ℓb ℓc ℓd ℓe (pairWeight p) =
      8 * p ^ 2 * (1 - p) ^ 2 * exp (-(r * (ℓa + ℓb + ℓc + ℓd))) := by
  obtain ⟨h01, h23, -, -, -, -⟩ := site_expected p r ℓa ℓb ℓc ℓd ℓe
  rw [pairExpected_eq p r ℓa ℓb ℓc ℓd ℓe _ (fun x => 2 * p * (1 - p) - differ (x 2) (x 3))
    (fun y => 2 * p * (1 - p) - differ (y 0) (y 1)) (fun x => 2 * p * (1 - p) - differ (x 0) (x 1))
    (fun y => 2 * p * (1 - p) - differ (y 2) (y 3)) (fun x y => by simp only [pairWeight]; ring),
    h01, h23]
  simp only [exp_neg_mul_add]
  ring

/-- **CASTER-pair, the expected weights of the alternatives** (`caster:pair:gene`). -/
theorem pair_expected_alt (p r ℓa ℓb ℓc ℓd ℓe : ℝ) :
    pairExpected p r ℓa ℓb ℓc ℓd ℓe (pairToACBD (pairWeight p)) =
        8 * p ^ 2 * (1 - p) ^ 2 * exp (-(r * (ℓa + ℓb + ℓc + ℓd + 2 * ℓe))) ∧
      pairExpected p r ℓa ℓb ℓc ℓd ℓe (pairToADBC (pairWeight p)) =
        8 * p ^ 2 * (1 - p) ^ 2 * exp (-(r * (ℓa + ℓb + ℓc + ℓd + 2 * ℓe))) := by
  obtain ⟨-, -, h02, h13, h03, h12⟩ := site_expected p r ℓa ℓb ℓc ℓd ℓe
  simp only [two_mul, exp_neg_mul_add]
  constructor
  · rw [pairExpected_eq p r ℓa ℓb ℓc ℓd ℓe _ (fun x => 2 * p * (1 - p) - differ (x 1) (x 3))
      (fun y => 2 * p * (1 - p) - differ (y 0) (y 2))
      (fun x => 2 * p * (1 - p) - differ (x 0) (x 2))
      (fun y => 2 * p * (1 - p) - differ (y 1) (y 3))
      (fun x y => by
        simp only [pairToACBD, pairWeight, Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons]
        ring),
      h02, h13]
    ring
  · rw [pairExpected_eq p r ℓa ℓb ℓc ℓd ℓe _ (fun x => 2 * p * (1 - p) - differ (x 1) (x 2))
      (fun y => 2 * p * (1 - p) - differ (y 0) (y 3))
      (fun x => 2 * p * (1 - p) - differ (x 0) (x 3))
      (fun y => 2 * p * (1 - p) - differ (y 1) (y 2))
      (fun x y => by
        simp only [pairToADBC, pairWeight, Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons]
        ring),
      h03, h12]
    ring

/-- With `0 < p < 1`, `r > 0` and a positive internal branch, the topology of the gene tree has
strictly the largest expected weight. -/
theorem pair_expected_lt {p r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) (ℓa ℓb ℓc ℓd : ℝ)
    {ℓe : ℝ} (he : 0 < ℓe) :
    pairExpected p r ℓa ℓb ℓc ℓd ℓe (pairToACBD (pairWeight p)) <
        pairExpected p r ℓa ℓb ℓc ℓd ℓe (pairWeight p) ∧
      pairExpected p r ℓa ℓb ℓc ℓd ℓe (pairToADBC (pairWeight p)) <
        pairExpected p r ℓa ℓb ℓc ℓd ℓe (pairWeight p) := by
  obtain ⟨hACBD, hADBC⟩ := pair_expected_alt p r ℓa ℓb ℓc ℓd ℓe
  have hlt : 8 * p ^ 2 * (1 - p) ^ 2 * exp (-(r * (ℓa + ℓb + ℓc + ℓd + 2 * ℓe))) <
      8 * p ^ 2 * (1 - p) ^ 2 * exp (-(r * (ℓa + ℓb + ℓc + ℓd))) := by
    have hq : 0 < 1 - p := by linarith
    refine mul_lt_mul_of_pos_left (exp_lt_exp.mpr ?_) (by positivity)
    nlinarith
  rw [hACBD, hADBC, pair_expected_true]
  exact ⟨hlt, hlt⟩

/-- **The lumped letters of an LM model follow the two-state chain.** Let `Q` be the rates of a
model (with `Q x x` minus the total rate out of `x`) in which the total rate from a base into the
other pair of the lumping `L` is `r (1 - p)` from the pair `true` and `r p` from the pair `false`: a
strongly two-lumpable model, with `p` the frequency of the pair `true` and `r` the total rate
between the pairs. For every transition function `P` of `Q` (`P 0 = I` and `d/dℓ P(ℓ) = P(ℓ) Q`),
the probability of reaching the pair `t` from `x` over a branch of length `ℓ` is `lump p r ℓ (L.side
x) t`. -/
theorem isLumpedChain {Q : Base → Base → ℝ} {L : Lumping}
    (hdiag : ∀ x, Q x x = -∑ z ∈ univ.erase x, Q x z) {p r : ℝ}
    (hrate : ∀ x, ∑ z ∈ univ.filter (fun z => L.side z ≠ L.side x), Q x z =
      if L.side x then r * (1 - p) else r * p)
    (P : ℝ → Base → Base → ℝ) (h0 : ∀ x y, P 0 x y = if x = y then 1 else 0)
    (hderiv : ∀ ℓ x y, HasDerivAt (fun t => P t x y) (∑ z, P ℓ x z * Q z y) ℓ) (ℓ : ℝ)
    (x : Base) (t : Bool) :
    ∑ z ∈ univ.filter (fun z => L.side z = t), P ℓ x z = lump p r ℓ (L.side x) t := by
  -- the rows of `Q` sum to zero
  have hrow : ∀ w, ∑ z, Q w z = 0 := by
    intro w
    rw [← add_sum_erase _ _ (mem_univ w), hdiag]
    ring
  -- the total rate from `w` into the pair `true`
  have hin : ∀ w, ∑ z ∈ univ.filter (fun z => L.side z = true), Q w z =
      r * p - r * (if L.side w then 1 else 0) := by
    intro w
    have hw := hrate w
    cases hs : L.side w
    · rw [hs] at hw
      simp only [Bool.false_eq_true, ite_false, mul_zero, sub_zero] at hw ⊢
      rw [← hw]
      refine sum_congr (filter_congr fun z _ => ?_) fun _ _ => rfl
      cases L.side z <;> simp
    · rw [hs] at hw
      simp only [ite_true, mul_one] at hw ⊢
      have hsplit := sum_filter_add_sum_filter_not univ (fun z => L.side z = true) (Q w)
      rw [hrow w] at hsplit
      have hne : ∑ z ∈ univ.filter (fun z => ¬ L.side z = true), Q w z =
          ∑ z ∈ univ.filter (fun z => L.side z ≠ true), Q w z := rfl
      rw [hne, hw] at hsplit
      linarith
  -- the total probability is constant, equal to one
  have hS : ∀ ℓ, HasDerivAt (fun t => ∑ z, P t x z) 0 ℓ := by
    intro ℓ
    refine (HasDerivAt.fun_sum fun z _ => hderiv ℓ x z).congr_deriv ?_
    rw [sum_comm]
    simp [← mul_sum, hrow]
  have hS1 : ∀ ℓ, ∑ z, P ℓ x z = 1 := by
    intro ℓ
    rw [is_const_of_deriv_eq_zero (fun ℓ => (hS ℓ).differentiableAt) (fun ℓ => (hS ℓ).deriv) ℓ 0]
    simp [h0]
  -- the probability of the pair `true`
  set f : ℝ → ℝ := fun t => ∑ z ∈ univ.filter (fun z => L.side z = true), P t x z with hf
  have hT : ∀ ℓ, HasDerivAt f (r * p - r * f ℓ) ℓ := by
    intro ℓ
    refine (HasDerivAt.fun_sum fun z _ => hderiv ℓ x z).congr_deriv ?_
    rw [sum_comm]
    simp only [← mul_sum, hin, mul_sub, sum_sub_distrib, ← sum_mul, hS1, hf, sum_filter]
    simp only [mul_one, one_mul, mul_sum, mul_ite, mul_zero]
    congr 1
    refine sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  -- the probability of the pair `true` from the side of `x`
  set g : ℝ → ℝ := fun t => lump p r t (L.side x) true with hg
  have hgd : ∀ ℓ, HasDerivAt g (r * p - r * g ℓ) ℓ := by
    intro ℓ
    have he : HasDerivAt (fun t => exp (-(r * t))) (exp (-(r * ℓ)) * (-(r * 1))) ℓ :=
      ((hasDerivAt_id' (x := ℓ)).const_mul r).neg.exp
    have hgf : g = fun t =>
        exp (-(r * t)) * (if L.side x = true then (1 : ℝ) else 0) + (1 - exp (-(r * t))) * p := by
      funext t
      simp [hg, lump]
    rw [hgf]
    refine ((he.mul_const _).add ((he.const_sub 1).mul_const p)).congr_deriv ?_
    ring
  -- `(f - g) e^{rℓ}` is constant
  have hk : ∀ ℓ, HasDerivAt (fun t => (f t - g t) * exp (r * t)) 0 ℓ := by
    intro ℓ
    have he : HasDerivAt (fun t => exp (r * t)) (exp (r * ℓ) * (r * 1)) ℓ :=
      ((hasDerivAt_id' (x := ℓ)).const_mul r).exp
    refine (((hT ℓ).sub (hgd ℓ)).mul he).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have hfg : ∀ ℓ, f ℓ = g ℓ := by
    intro ℓ
    have h := is_const_of_deriv_eq_zero (fun ℓ => (hk ℓ).differentiableAt) (fun ℓ => (hk ℓ).deriv)
      ℓ 0
    have h00 : f 0 = g 0 := by
      simp only [hf, hg, lump, h0, sum_ite_eq, mem_filter, mem_univ, true_and]
      simp
    rw [h00, sub_self, zero_mul] at h
    have := exp_pos (r * ℓ)
    have h' : f ℓ - g ℓ = 0 := by
      rcases mul_eq_zero.mp h with h | h
      · exact h
      · linarith
    linarith
  cases t
  · have hsplit := sum_filter_add_sum_filter_not univ (fun z => L.side z = true) (P ℓ x)
    rw [hS1] at hsplit
    have hfalse : ∑ z ∈ univ.filter (fun z => ¬ L.side z = true), P ℓ x z =
        ∑ z ∈ univ.filter (fun z => L.side z = false), P ℓ x z := by
      simp
    have := hfg ℓ
    simp only [hf, hg] at this
    rw [hfalse, this] at hsplit
    simp only [lump] at hsplit ⊢
    cases hs : L.side x <;> simp [hs] at hsplit ⊢ <;> linarith
  · exact hfg ℓ

end External.Zhang2025
