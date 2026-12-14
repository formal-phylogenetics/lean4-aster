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
* `IsLM.lumpedRates` (`caster:prop2`): an LM model has the rates that `isLumpedChain` assumes,
  with `p` the frequency of the pair `true` under its GTR frequencies and some `r > 0`;
* `lumpPattern_eq` (`caster:prop2`): with these rates and a root distribution that gives the
  pair `true` the frequency `p`, the lumped letters of the four leaves of a site have the
  distribution `lumpPattern`;
* `pairWeight p`: the weights of CASTER-pair for the topology `ab|cd`:
  `(2pq - D₂(a, b))(2pq - D₁(c, d)) + (2pq - D₁(a, b))(2pq - D₂(c, d))`, with `q = 1 - p`. These
  are the weights of ASTER's implementation, `src/sequence-pair.hpp`, function `quadPos`
  (repository chaoszhang/ASTER, branch master, pushed 2026-06-25), with one individual per species
  and `pq = p(1 - p)`. They differ from the weights of CASTER's fig. S2A and supplementary table by
  terms whose expectation is the same for the three topologies;
* `pair_expected_true`, `pair_expected_alt`, `pair_expected_lt` (`caster:prop2`): for two
  independent sites on the gene tree `ab|cd`, the expected weight of `ab|cd` is
  `8 p² q² e^{-r(ℓ_a + ℓ_b + ℓ_c + ℓ_d)}`, and those of `ac|bd` and `ad|bc` are
  `8 p² q² e^{-r(ℓ_a + ℓ_b + ℓ_c + ℓ_d + 2 ℓ_e)}`: the topology of the gene tree has the largest
  expected weight when `ℓ_e > 0`;
* `expectedPairWeight`, `pair_expected_LM` (`caster:prop2`): the same expected weights, for two
  independent sites with the distribution `patternProb` of the four bases at the leaves
  (`Aster/External/Zhang2025/Site.lean`), under the hypotheses of `lumpPattern_eq`.

These are proved here. `isLumpedChain` and `IsLM.lumpedRates` are CASTER's Lemma 1 (`caster:lem1`)
and its analogues for LM2 and LM3 (`caster:supp:lm23-lumpable`). lean4-caster, which this
repository requires, proves the same in its own terms: the lumping as `Caster.lemma1` and
`Caster.lm23_lumpable`, from Kemeny and Snell's Theorem 6.3.2, and the gap of the expected weights
of fig. S2 as `Caster.prop2_pair`.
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

/-- **The weights of CASTER-pair for `ab|cd`**, for the lumped letters `x` of the first site and `y`
of the second site: the weights of ASTER's implementation, `src/sequence-pair.hpp`, function
`quadPos` (repository chaoszhang/ASTER, branch master, pushed 2026-06-25), with one individual per
species and `pq = p(1 - p)`. -/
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

/-- The expected weight of a pair of independent sites on the gene tree `ab|cd`, from the four
bases: the expected value of the weights `w` at the lumped letters of the two sites, each site with
the distribution `patternProb π P` of the bases at the leaves `a, b, c, d`. -/
def expectedPairWeight (π : Base → ℝ) (P : ℝ → Base → Base → ℝ) (L : Lumping)
    (ℓa ℓb ℓc ℓd ℓe : ℝ) (w : (Fin 4 → Bool) → (Fin 4 → Bool) → ℝ) : ℝ :=
  ∑ xa, ∑ xb, ∑ xc, ∑ xd, ∑ ya, ∑ yb, ∑ yc, ∑ yd,
    patternProb π P ℓa ℓb ℓc ℓd ℓe xa xb xc xd * patternProb π P ℓa ℓb ℓc ℓd ℓe ya yb yc yd *
      w ![L.side xa, L.side xb, L.side xc, L.side xd] ![L.side ya, L.side yb, L.side yc, L.side yd]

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

/-- **CASTER-pair, the expected weight of the topology of the gene tree** (`caster:prop2`).
lean4-caster proves the gap over the alternatives, for the weights of fig. S2, as
`Caster.prop2_pair`. -/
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

/-- **CASTER-pair, the expected weights of the alternatives** (`caster:prop2`). lean4-caster
proves their equality, for the weights of fig. S2, as `Caster.prop2_pair`. -/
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
x) t`. With `IsLM.lumpedRates`, CASTER's Lemma 1 (`caster:lem1`, `caster:supp:lm23-lumpable`);
lean4-caster: `Caster.lemma1`, `Caster.lm23_lumpable`. -/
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

/-! ### The lumped rates of the LM models -/

/-- The base `A` is in the pair `true` of every lumping. -/
private theorem side_A (L : Lumping) : L.side Base.A = true := by
  cases L <;> decide

/-- Every lumping has a base in the pair `false`. -/
private theorem exists_side_false (L : Lumping) : ∃ y, L.side y = false := by
  cases L
  · exact ⟨Base.C, by decide⟩
  · exact ⟨Base.G, by decide⟩
  · exact ⟨Base.C, by decide⟩

/-- The bases outside the pair `t` are those of the pair `!t`. -/
private theorem filter_side_ne (L : Lumping) (t : Bool) :
    univ.filter (fun z => L.side z ≠ t) = univ.filter (fun z => L.side z = !t) :=
  filter_congr fun z _ => by cases L.side z <;> cases t <;> simp

/-- **The lumped rates of an LM model** (`caster:prop2`, `caster:lem1`,
`caster:supp:lm23-lumpable`; lean4-caster: `Caster.lemma1`, `Caster.lm23_lumpable`). Let `Q` be an
LM model for the lumping `L`, with GTR frequencies `π`, and `p` the frequency of the pair `true`.
The total rate from a base into the other pair is `r (1 - p)` from the pair `true` and `r p` from
the pair `false`, for some `r > 0`: the hypothesis `hrate` of `isLumpedChain`. Lumpability gives
the total rate `a` out of each base of the pair `true` and `b` out of each base of the pair
`false`; reversibility, `π x Q x z = π z Q z x`, summed over `x` in the pair `true` and `z` in the
pair `false`, gives `p a = (1 - p) b`; and `r = a + b`. -/
theorem IsLM.lumpedRates {L : Lumping} {Q : Base → Base → ℝ} (h : IsLM L Q) :
    ∃ (π : Base → ℝ) (p r : ℝ), (∃ s : Base → Base → ℝ, (∀ x y, s x y = s y x) ∧
        (∀ x y, x ≠ y → 0 < s x y) ∧ ∀ x y, x ≠ y → Q x y = s x y * π y) ∧
      (∀ x, 0 < π x) ∧ ∑ x, π x = 1 ∧ p = ∑ x ∈ univ.filter (fun x => L.side x = true), π x ∧
      0 < r ∧ 0 < p ∧ p < 1 ∧
      ∀ x, ∑ z ∈ univ.filter (fun z => L.side z ≠ L.side x), Q x z =
        if L.side x then r * (1 - p) else r * p := by
  obtain ⟨⟨s, π, hsym, hspos, hπpos, hπ, hQ⟩, hlump⟩ := h
  obtain ⟨y₀, hy₀⟩ := exists_side_false L
  have hA := side_A L
  have hy₀F : y₀ ∈ univ.filter (fun x => L.side x = false) := mem_filter.mpr ⟨mem_univ _, hy₀⟩
  have hAT : Base.A ∈ univ.filter (fun x => L.side x = true) := mem_filter.mpr ⟨mem_univ _, hA⟩
  -- the rates from a base into the other pair are positive
  have hQpos : ∀ x z, L.side x ≠ L.side z → 0 < Q x z := by
    intro x z hxz
    have hne : x ≠ z := fun e => hxz (e ▸ rfl)
    rw [hQ x z hne]
    exact mul_pos (hspos x z hne) (hπpos z)
  -- the total rates `a` out of the pair `true` and `b` out of the pair `false`
  set a := ∑ z ∈ univ.filter (fun z => L.side z = false), Q Base.A z
  set b := ∑ z ∈ univ.filter (fun z => L.side z = true), Q y₀ z
  have hT : ∀ x, L.side x = true → ∑ z ∈ univ.filter (fun z => L.side z = false), Q x z = a := by
    intro x hx
    have := hlump x Base.A (by rw [hx, hA])
    rw [filter_side_ne, filter_side_ne, hx, hA] at this
    exact this
  have hF : ∀ x, L.side x = false → ∑ z ∈ univ.filter (fun z => L.side z = true), Q x z = b := by
    intro x hx
    have := hlump x y₀ (by rw [hx, hy₀])
    rw [filter_side_ne, filter_side_ne, hx, hy₀] at this
    exact this
  have hapos : 0 < a := sum_pos (fun z hz => hQpos _ _ (by
    rw [hA, (mem_filter.mp hz).2]; decide)) ⟨y₀, hy₀F⟩
  have hbpos : 0 < b := sum_pos (fun z hz => hQpos _ _ (by
    rw [hy₀, (mem_filter.mp hz).2]; decide)) ⟨Base.A, hAT⟩
  -- the frequencies of the two pairs
  obtain ⟨p, hp⟩ : ∃ p, p = ∑ x ∈ univ.filter (fun x => L.side x = true), π x := ⟨_, rfl⟩
  have hq : ∑ x ∈ univ.filter (fun x => L.side x = false), π x = 1 - p := by
    have := sum_filter_add_sum_filter_not univ (fun x => L.side x = true) π
    simp only [Bool.not_eq_true] at this
    rw [hπ, ← hp] at this
    linarith
  have hp0 : 0 < p := hp ▸ sum_pos (fun x _ => hπpos x) ⟨Base.A, hAT⟩
  have hp1 : 0 < 1 - p := hq ▸ sum_pos (fun x _ => hπpos x) ⟨y₀, hy₀F⟩
  -- reversibility: the flow from the pair `true` into the pair `false` is the flow back
  have hrev : ∑ x ∈ univ.filter (fun x => L.side x = true),
      ∑ z ∈ univ.filter (fun z => L.side z = false), π x * Q x z =
      ∑ x ∈ univ.filter (fun x => L.side x = false),
        ∑ z ∈ univ.filter (fun z => L.side z = true), π x * Q x z := by
    refine sum_comm.trans (sum_congr rfl fun z hz => sum_congr rfl fun x hx => ?_)
    have hne : x ≠ z := by
      intro e
      have h₁ := (mem_filter.mp hx).2
      rw [e, (mem_filter.mp hz).2] at h₁
      exact absurd h₁ (by decide)
    rw [hQ x z hne, hQ z x hne.symm, hsym]
    ring
  have hab : p * a = (1 - p) * b := by
    rw [← hq, hp, sum_mul, sum_mul]
    calc ∑ x ∈ univ.filter (fun x => L.side x = true), π x * a
        = ∑ x ∈ univ.filter (fun x => L.side x = true),
            ∑ z ∈ univ.filter (fun z => L.side z = false), π x * Q x z :=
          sum_congr rfl fun x hx => by rw [← mul_sum, hT x (mem_filter.mp hx).2]
      _ = ∑ x ∈ univ.filter (fun x => L.side x = false),
            ∑ z ∈ univ.filter (fun z => L.side z = true), π x * Q x z := hrev
      _ = _ := sum_congr rfl fun x hx => by rw [← mul_sum, hF x (mem_filter.mp hx).2]
  refine ⟨π, p, a + b, ⟨s, hsym, hspos, hQ⟩, hπpos, hπ, hp, by linarith, hp0, by linarith, ?_⟩
  intro x
  rw [filter_side_ne]
  cases hx : L.side x
  · rw [Bool.not_false, hF x hx]
    simp only [Bool.false_eq_true, ite_false]
    linear_combination -hab
  · rw [Bool.not_true, hT x hx]
    simp only [ite_true]
    linear_combination hab

/-! ### The lumped letters of the four bases -/

/-- A sum over the bases of a function of the pair, grouped by pair. -/
private theorem sum_side (L : Lumping) (c : Base → ℝ) (G : Bool → ℝ) :
    ∑ v, c v * G (L.side v) = ∑ t, (∑ v ∈ univ.filter (fun v => L.side v = t), c v) * G t := by
  rw [← sum_fiberwise univ L.side (fun v => c v * G (L.side v))]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun v hv => ?_
  rw [(mem_filter.mp hv).2]

/-- Moving the sums over the four leaves inside those over the two internal nodes. -/
private theorem sum_leaves (Sa Sb Sc Sd : Finset Base) (c : Base → Base → ℝ)
    (fa fb fc fd : Base → Base → ℝ) :
    ∑ xa ∈ Sa, ∑ xb ∈ Sb, ∑ xc ∈ Sc, ∑ xd ∈ Sd, ∑ u, ∑ v,
        c u v * fa u xa * fb u xb * fc v xc * fd v xd =
      ∑ u, ∑ v, c u v * ((∑ xa ∈ Sa, fa u xa) * (∑ xb ∈ Sb, fb u xb) *
        (∑ xc ∈ Sc, fc v xc) * (∑ xd ∈ Sd, fd v xd)) := by
  have hcomm : ∀ (s : Finset Base) (G : Base → Base → Base → ℝ),
      ∑ x ∈ s, ∑ u, ∑ v, G x u v = ∑ u, ∑ v, ∑ x ∈ s, G x u v :=
    fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)
  simp only [hcomm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [← mul_sum, ← sum_mul]
  ring

/-- Grouping the two internal nodes by pair. -/
private theorem sum_nodes (L : Lumping) {p r ℓ : ℝ} (π : Base → ℝ) (Pe : Base → Base → ℝ)
    (hπT : ∑ x ∈ univ.filter (fun x => L.side x = true), π x = p)
    (hπF : ∑ x ∈ univ.filter (fun x => L.side x = false), π x = 1 - p)
    (hPe : ∀ u t, ∑ v ∈ univ.filter (fun v => L.side v = t), Pe u v = lump p r ℓ (L.side u) t)
    (H : Bool → Bool → ℝ) :
    ∑ u, ∑ v, π u * Pe u v * H (L.side u) (L.side v) =
      ∑ s, ∑ t, (if s then p else 1 - p) * lump p r ℓ s t * H s t := by
  have h1 : ∀ u, ∑ v, π u * Pe u v * H (L.side u) (L.side v) =
      π u * ∑ t, lump p r ℓ (L.side u) t * H (L.side u) t := by
    intro u
    simp only [mul_assoc]
    rw [← mul_sum, sum_side L (Pe u) (H (L.side u))]
    simp only [hPe]
  simp only [h1]
  rw [sum_side L π (fun s => ∑ t, lump p r ℓ s t * H s t)]
  simp only [Fintype.sum_bool, hπT, hπF, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- **The lumped letters of the four leaves follow the two-state chain** (`caster:prop2`). For
rates `Q` and a transition function `P` as in `isLumpedChain`, and a root distribution `π` that
gives the pair `true` the frequency `p`, the probability under `patternProb π P` that the lumped
letters of the leaves `a, b, c, d` are `x` is `lumpPattern p r ℓa ℓb ℓc ℓd ℓe x`. The leaves are
summed first, each by `isLumpedChain`, which leaves a function of the pairs of the two internal
nodes; these are then grouped by pair, by `isLumpedChain` on the internal branch and by the
frequencies of the pairs at the root. -/
theorem lumpPattern_eq {Q : Base → Base → ℝ} {L : Lumping}
    (hdiag : ∀ x, Q x x = -∑ z ∈ univ.erase x, Q x z) {p r : ℝ}
    (hrate : ∀ x, ∑ z ∈ univ.filter (fun z => L.side z ≠ L.side x), Q x z =
      if L.side x then r * (1 - p) else r * p)
    (P : ℝ → Base → Base → ℝ) (h0 : ∀ x y, P 0 x y = if x = y then 1 else 0)
    (hderiv : ∀ ℓ x y, HasDerivAt (fun t => P t x y) (∑ z, P ℓ x z * Q z y) ℓ)
    {π : Base → ℝ} (hπT : ∑ x ∈ univ.filter (fun x => L.side x = true), π x = p)
    (hπF : ∑ x ∈ univ.filter (fun x => L.side x = false), π x = 1 - p)
    (ℓa ℓb ℓc ℓd ℓe : ℝ) (x : Fin 4 → Bool) :
    ∑ xa ∈ univ.filter (fun b => L.side b = x 0), ∑ xb ∈ univ.filter (fun b => L.side b = x 1),
      ∑ xc ∈ univ.filter (fun b => L.side b = x 2), ∑ xd ∈ univ.filter (fun b => L.side b = x 3),
        patternProb π P ℓa ℓb ℓc ℓd ℓe xa xb xc xd = lumpPattern p r ℓa ℓb ℓc ℓd ℓe x := by
  have hchain := isLumpedChain hdiag hrate P h0 hderiv
  simp only [patternProb]
  rw [sum_leaves _ _ _ _ (fun u v => π u * P ℓe u v) (P ℓa) (P ℓb) (P ℓc) (P ℓd)]
  simp only [hchain]
  rw [sum_nodes L π (P ℓe) hπT hπF (hchain ℓe) (fun s t =>
    lump p r ℓa s (x 0) * lump p r ℓb s (x 1) * lump p r ℓc t (x 2) * lump p r ℓd t (x 3))]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  ring

/-- The lumped letters of four bases are `x` when each is. -/
private theorem vec_eq_iff (a b c d : Bool) (x : Fin 4 → Bool) :
    ![a, b, c, d] = x ↔ a = x 0 ∧ b = x 1 ∧ c = x 2 ∧ d = x 3 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    funext i
    fin_cases i <;> rfl

/-- A sum over the bases of the four leaves with given lumped letters. -/
private theorem sum_filter_four (L : Lumping) (x : Fin 4 → Bool)
    (F : Base → Base → Base → Base → ℝ) :
    ∑ xa ∈ univ.filter (fun b => L.side b = x 0), ∑ xb ∈ univ.filter (fun b => L.side b = x 1),
      ∑ xc ∈ univ.filter (fun b => L.side b = x 2), ∑ xd ∈ univ.filter (fun b => L.side b = x 3),
        F xa xb xc xd =
      ∑ xa, ∑ xb, ∑ xc, ∑ xd,
        if ![L.side xa, L.side xb, L.side xc, L.side xd] = x then F xa xb xc xd else 0 := by
  simp only [vec_eq_iff, ite_and, sum_filter, sum_ite_irrel, sum_const_zero]

/-- A sum over the bases of the four leaves of a function of their lumped letters, grouped by
lumped letters. -/
private theorem sum_lumped (L : Lumping) (F : Base → Base → Base → Base → ℝ)
    (G : (Fin 4 → Bool) → ℝ) :
    ∑ xa, ∑ xb, ∑ xc, ∑ xd, F xa xb xc xd * G ![L.side xa, L.side xb, L.side xc, L.side xd] =
      ∑ x, (∑ xa ∈ univ.filter (fun b => L.side b = x 0),
        ∑ xb ∈ univ.filter (fun b => L.side b = x 1),
        ∑ xc ∈ univ.filter (fun b => L.side b = x 2),
        ∑ xd ∈ univ.filter (fun b => L.side b = x 3), F xa xb xc xd) * G x := by
  simp only [sum_filter_four, sum_mul]
  symm
  refine sum_comm.trans (sum_congr rfl fun xa _ => sum_comm.trans (sum_congr rfl fun xb _ =>
    sum_comm.trans (sum_congr rfl fun xc _ => sum_comm.trans (sum_congr rfl fun xd _ => ?_))))
  simp only [ite_mul, zero_mul, Fintype.sum_ite_eq]

/-- The expected weight of a pair of independent sites, from the four bases, is that of their
lumped letters. -/
private theorem expectedPairWeight_eq {Q : Base → Base → ℝ} {L : Lumping}
    (hdiag : ∀ x, Q x x = -∑ z ∈ univ.erase x, Q x z) {p r : ℝ}
    (hrate : ∀ x, ∑ z ∈ univ.filter (fun z => L.side z ≠ L.side x), Q x z =
      if L.side x then r * (1 - p) else r * p)
    (P : ℝ → Base → Base → ℝ) (h0 : ∀ x y, P 0 x y = if x = y then 1 else 0)
    (hderiv : ∀ ℓ x y, HasDerivAt (fun t => P t x y) (∑ z, P ℓ x z * Q z y) ℓ)
    {π : Base → ℝ} (hπT : ∑ x ∈ univ.filter (fun x => L.side x = true), π x = p)
    (hπF : ∑ x ∈ univ.filter (fun x => L.side x = false), π x = 1 - p)
    (ℓa ℓb ℓc ℓd ℓe : ℝ) (w : (Fin 4 → Bool) → (Fin 4 → Bool) → ℝ) :
    expectedPairWeight π P L ℓa ℓb ℓc ℓd ℓe w = pairExpected p r ℓa ℓb ℓc ℓd ℓe w := by
  have hLP := lumpPattern_eq hdiag hrate P h0 hderiv hπT hπF ℓa ℓb ℓc ℓd ℓe
  have hin : ∀ xa xb xc xd, ∑ ya, ∑ yb, ∑ yc, ∑ yd,
      patternProb π P ℓa ℓb ℓc ℓd ℓe xa xb xc xd * patternProb π P ℓa ℓb ℓc ℓd ℓe ya yb yc yd *
        w ![L.side xa, L.side xb, L.side xc, L.side xd]
          ![L.side ya, L.side yb, L.side yc, L.side yd] =
      patternProb π P ℓa ℓb ℓc ℓd ℓe xa xb xc xd * ∑ y, lumpPattern p r ℓa ℓb ℓc ℓd ℓe y *
        w ![L.side xa, L.side xb, L.side xc, L.side xd] y := by
    intro xa xb xc xd
    simp only [mul_assoc, ← mul_sum]
    rw [sum_lumped L (patternProb π P ℓa ℓb ℓc ℓd ℓe)
      (w ![L.side xa, L.side xb, L.side xc, L.side xd])]
    simp only [hLP]
  simp only [expectedPairWeight, hin]
  rw [sum_lumped L (patternProb π P ℓa ℓb ℓc ℓd ℓe)
    (fun x => ∑ y, lumpPattern p r ℓa ℓb ℓc ℓd ℓe y * w x y)]
  simp only [hLP, pairExpected, mul_sum, mul_assoc]

/-- **CASTER-pair under an LM model, the expected weights on one gene tree**
(`caster:prop2`). For rates `Q`, a transition function `P` and a root distribution `π` as in
`lumpPattern_eq`, two independent sites on the gene tree `ab|cd`, each with the distribution
`patternProb π P` of the four bases at the leaves, give the topology `ab|cd` the expected weight
`8 p² q² e^{-r(ℓ_a + ℓ_b + ℓ_c + ℓ_d)}`, and `ac|bd` and `ad|bc` the expected weight
`8 p² q² e^{-r(ℓ_a + ℓ_b + ℓ_c + ℓ_d + 2 ℓ_e)}`, with `q = 1 - p`. The weights depend on the bases
only through their lumped letters, so the expectation regroups by lumped letters into
`pairExpected` (`lumpPattern_eq`). For an LM model, with the root drawn from its GTR frequencies,
`IsLM.lumpedRates` gives `hrate` and `p`. lean4-caster proves the gap, for the weights of fig. S2,
as `Caster.prop2_pair`. -/
theorem pair_expected_LM {Q : Base → Base → ℝ} {L : Lumping}
    (hdiag : ∀ x, Q x x = -∑ z ∈ univ.erase x, Q x z) {p r : ℝ}
    (hrate : ∀ x, ∑ z ∈ univ.filter (fun z => L.side z ≠ L.side x), Q x z =
      if L.side x then r * (1 - p) else r * p)
    (P : ℝ → Base → Base → ℝ) (h0 : ∀ x y, P 0 x y = if x = y then 1 else 0)
    (hderiv : ∀ ℓ x y, HasDerivAt (fun t => P t x y) (∑ z, P ℓ x z * Q z y) ℓ)
    {π : Base → ℝ} (hπT : ∑ x ∈ univ.filter (fun x => L.side x = true), π x = p)
    (hπF : ∑ x ∈ univ.filter (fun x => L.side x = false), π x = 1 - p)
    (ℓa ℓb ℓc ℓd ℓe : ℝ) :
    expectedPairWeight π P L ℓa ℓb ℓc ℓd ℓe (pairWeight p) =
        8 * p ^ 2 * (1 - p) ^ 2 * exp (-(r * (ℓa + ℓb + ℓc + ℓd))) ∧
      expectedPairWeight π P L ℓa ℓb ℓc ℓd ℓe (pairToACBD (pairWeight p)) =
        8 * p ^ 2 * (1 - p) ^ 2 * exp (-(r * (ℓa + ℓb + ℓc + ℓd + 2 * ℓe))) ∧
      expectedPairWeight π P L ℓa ℓb ℓc ℓd ℓe (pairToADBC (pairWeight p)) =
        8 * p ^ 2 * (1 - p) ^ 2 * exp (-(r * (ℓa + ℓb + ℓc + ℓd + 2 * ℓe))) := by
  simp only [expectedPairWeight_eq hdiag hrate P h0 hderiv hπT hπF]
  exact ⟨pair_expected_true p r ℓa ℓb ℓc ℓd ℓe, pair_expected_alt p r ℓa ℓb ℓc ℓd ℓe⟩

end External.Zhang2025
