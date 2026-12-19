module

public import Aster.Framework.Consistency
public import Aster.External.Zhang2025.Site
public import Aster.External.Zhang2025.Theorem1
public import Aster.External.Zhang2025.Scoring
public import Aster.External.Zhang2025.Bridge

/-!
# CASTER in the framework of ASTER

Zhang, Nielsen, Mirarab 2025 (ASTER), Section "CASTER": "Like ASTRAL, CASTER is a score summed over
all quartets; however, the score for each quartet is a sum over all sites instead of a sum over all
input gene trees. Its main innovation is defining a way to weight site patterns for each quartet to
enable a statistically consistent estimator." CASTER (Zhang, Nielsen, Mirarab 2025, Science),
Eq. 1: `W(S, M) = ∑_{i=1}^{C(n,4)} ∑_{j=1}^{L} w(S|q_i, M_j|q_i)`.

An alignment column is a map `m : X → Base` (one base per species). CASTER-site gives the quartet
tree `ab|cd` the weight `siteWeight π (m a) (m b) (m c) (m d)` of the column `m`
(`External.Zhang2025.siteWeight`, F84, as ASTER implements it).

* `casterWeight π s m`: that weight, for any quartet tree `s`, written without choosing an order of
  its four species (`casterWeight_quartetTree`);
* `casterScore π M S` (`sec-caster:quartet-sum`): CASTER's objective on the alignment `M` with `L`
  columns, `quartetSupport` of the weights summed over the columns; `casterScore_eq_sum_quartets`:
  it is CASTER's Eq. 1, a sum over the quartets of sums over the sites;
* `caster_tendsto_optimal` (`sec-caster:consistent`): with independent, identically distributed
  units of data (genes, each giving a column), maximizing CASTER's score is a statistically
  consistent estimator of the species tree as soon as, for one unit, each quartet tree of the
  species tree has a strictly larger expected weight than its alternatives. That is what the proof
  of CASTER's Theorem 1 shows of the multispecies coalescent ("for a quartet, the expected weight of
  the topology matching S is greater than the alternatives in expectation for every gene"); on one
  gene tree it is `External.Zhang2025.f84_expected_lt`, and averaged over the coalescent, CASTER's
  Proposition 1 (`External.Zhang2025.caster_prop1_site`);
* `caster_site_consistent` (`sec-caster:consistent`, `sec-caster:site`): CASTER-site, under F84
  with its weights, is a statistically consistent estimator of the species tree under the
  multispecies coalescent, with rates that vary across the sites, across the branches of the
  species tree and along each branch in time, from CASTER's Theorem 1 as lean4-caster proves it
  (`External.Zhang2025.caster_theorem1_site`);
* `caster_pair_consistent` (`sec-caster:pair`): the same for CASTER-pair under the three LM models
  (`External.Zhang2025.caster_theorem1_pair`);
* `f84CountWeight`, `caster_score_from_counters` (`intro:no-enumeration`): twice CASTER-site's
  score of a binary tree is a sum, over the nodes of the tree and the columns, of a polynomial in
  the counters of the three parts at the node (the numbers of species of each part with each base
  in the column), from CASTER's Eqs. S7 and S9 (`External.Zhang2025.caster_eq_S7`,
  `External.Zhang2025.caster_eq_S9`): the score is computed without listing quartets.

The weights of CASTER-site in lean4-caster (`Caster.f84Weight`) are those of this module
(`External.Zhang2025.siteWeight`), under the equivalence of the bases of the two
(`External.Zhang2025.siteWeight_eq_f84Weight`).
-/

@[expose] public noncomputable section

namespace Aster

open Finset Phylogenetics MeasureTheory ProbabilityTheory Filter Topology External.Zhang2025
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The bases carry the discrete measurable structure: an alignment column is a random variable
when each of its finitely many values is an event. -/
instance : MeasurableSpace Base := ⊤

instance : DiscreteMeasurableSpace Base := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- `φ_R` of the bases of a pair of species `P = {x, y}` in the column `m`: `φ_R(m x, m y)`, written
as half the sum over the ordered pairs of distinct species of `P`. -/
def phiRPair (π : Base → ℝ) (m : X → Base) (P : Finset X) : ℝ :=
  (∑ x ∈ P, ∑ y ∈ P, if x = y then 0 else phiR π (m x) (m y)) / 2

/-- `φ_Y` of the bases of a pair of species. -/
def phiYPair (π : Base → ℝ) (m : X → Base) (P : Finset X) : ℝ :=
  (∑ x ∈ P, ∑ y ∈ P, if x = y then 0 else phiY π (m x) (m y)) / 2

/-- **The weight of CASTER-site of a quartet tree** for the column `m`: for `s = {P, Q}`,
`φ_R(P) φ_Y(Q) + φ_Y(P) φ_R(Q)`. -/
def casterWeight (π : Base → ℝ) (s : QuartetTree X) (m : X → Base) : ℝ :=
  ∑ P ∈ s.val, ∑ Q ∈ s.val, if P = Q then 0 else phiRPair π m P * phiYPair π m Q

theorem phiR_comm (π : Base → ℝ) (x y : Base) : phiR π x y = phiR π y x := by
  cases x <;> cases y <;> simp [phiR, Base.IsPurine]

theorem phiY_comm (π : Base → ℝ) (x y : Base) : phiY π x y = phiY π y x := by
  cases x <;> cases y <;> simp [phiY, Base.IsPurine]

omit [Fintype X] in
theorem phiRPair_pair (π : Base → ℝ) (m : X → Base) {a b : X} (hab : a ≠ b) :
    phiRPair π m {a, b} = phiR π (m a) (m b) := by
  unfold phiRPair
  rw [sum_pair hab, sum_pair hab, sum_pair hab]
  simp [hab, hab.symm, phiR_comm π (m b) (m a)]

omit [Fintype X] in
theorem phiYPair_pair (π : Base → ℝ) (m : X → Base) {a b : X} (hab : a ≠ b) :
    phiYPair π m {a, b} = phiY π (m a) (m b) := by
  unfold phiYPair
  rw [sum_pair hab, sum_pair hab, sum_pair hab]
  simp [hab, hab.symm, phiY_comm π (m b) (m a)]

omit [Fintype X] in
/-- The weight of `ab|cd` is `siteWeight π (m a) (m b) (m c) (m d)`. -/
theorem casterWeight_quartetTree (π : Base → ℝ) {a b c d : X}
    (h : #({a, b, c, d} : Finset X) = 4) (m : X → Base) :
    casterWeight π (quartetTree a b c d h) m = siteWeight π (m a) (m b) (m c) (m d) := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := Finset.ne_of_card_four h
  have hne : ({a, b} : Finset X) ≠ {c, d} := by
    intro e
    have : a ∈ ({c, d} : Finset X) := e ▸ mem_insert_self a {b}
    simp only [mem_insert, mem_singleton] at this
    rcases this with h' | h'
    · exact hac h'
    · exact had h'
  unfold casterWeight
  rw [quartetTree_val, sum_pair hne, sum_pair hne, sum_pair hne]
  simp only [hne, hne.symm, ite_true, ite_false]
  rw [phiRPair_pair π m hab, phiYPair_pair π m hcd, phiRPair_pair π m hcd, phiYPair_pair π m hab]
  unfold siteWeight
  ring

/-- **CASTER's objective** (`sec-caster:quartet-sum`): the score of `S` on the alignment `M` with
`L` columns, the total, over the quartet trees that `S` displays, of their weights summed over the
columns. -/
def casterScore (π : Base → ℝ) {L : ℕ} (M : Fin L → X → Base) (S : Finset (Finset X)) : ℝ :=
  quartetSupport (fun s => ∑ j, casterWeight π s (M j)) S

/-- **CASTER's Eq. 1** (`sec-caster:quartet-sum`): its score is a sum, over the quartets, of a sum
over the sites. -/
theorem casterScore_eq_sum_quartets (π : Base → ℝ) {L : ℕ} (M : Fin L → X → Base)
    (S : Finset (Finset X)) :
    casterScore π M S = ∑ q ∈ univ.filter (fun q : Finset X => #q = 4),
      ∑ s ∈ treesOn q, if Displays S s then ∑ j, casterWeight π s (M j) else 0 :=
  quartetSupport_eq_sum_quartets _ S

/-- **CASTER is consistent once each unit favours the species tree in expectation**
(`sec-caster:consistent`). Let the units of data give independent, identically distributed columns
`M j`, under which each quartet tree of the binary species tree `S` has a strictly larger expected
weight than its alternatives. Then, with probability tending to one, `S` is the only binary tree of
largest CASTER score on the first `k` columns. -/
theorem caster_tendsto_optimal (π : Base → ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (M : ℕ → Ω → X → Base) (hmeas : ∀ j, Measurable (M j))
    (hindep : Pairwise fun i j => IndepFun (M i) (M j) P)
    (hident : ∀ j, IdentDistrib (M j) (M 0) P P) {S : Finset (Finset X)} (hS : IsBinaryTree S)
    (hgap : ∀ s, Displays S s → ∀ r ∈ s.alternatives,
      ∫ ω, casterWeight π r (M 0 ω) ∂P < ∫ ω, casterWeight π s (M 0 ω) ∂P) :
    Tendsto (fun k => P {ω | ∀ T,
      IsWQCOptimal (fun s => ∑ j ∈ range k, casterWeight π s (M j ω)) T ↔ T = S}) atTop (𝓝 1) := by
  have hg : ∀ q : QuartetTree X, Measurable fun m : X → Base => casterWeight π q m :=
    fun q => measurable_of_countable _
  have hG : Measurable fun (m : X → Base) (q : QuartetTree X) => casterWeight π q m :=
    Measurable.of_eval hg
  let x : ℕ → Ω → QuartetTree X → ℝ := fun j ω q => casterWeight π q (M j ω)
  have hint : ∀ q, Integrable (fun ω => x 0 ω q) P := by
    intro q
    refine (integrable_const (∑ m : X → Base, |casterWeight π q m|)).mono'
      ((hg q).comp (hmeas 0)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact single_le_sum (f := fun m : X → Base => |casterWeight π q m|)
      (fun _ _ => abs_nonneg _) (mem_univ (M 0 ω))
  have h := isQuartetConsistent_of_iid (P := P) x (fun j => hG.comp (hmeas j)) hint
    (fun i j hij => (hindep hij).comp hG hG) (fun j => (hident j).comp hG) hgap
  exact h.tendsto_optimal hS

/-! ### Consistency under the multispecies coalescent -/

/-- **CASTER-site is statistically consistent under F84, with rates varying across the alignment**
(`sec-caster:consistent`, `sec-caster:site`). ASTER, Section "CASTER": "Its main innovation is
defining a way to weight site patterns for each quartet to enable a statistically consistent
estimator", and "The CASTER-site method uses site patterns, assumes the F84 model, and allows any
form of mutation rate heterogeneity across the alignment".

Let `σ` be a binary species tree. The sites (one per gene, CASTER's model) are independent and
identically distributed: each has its gene tree from the multispecies coalescent on `σ`
(`Caster.siteGeneLaw`), and its parameters `ω`, drawn from a law `ν`: the F84 model with base
frequencies `π ω` (positive, summing to one) and transition parameter `κ ω ≥ 0`
(`Phylogenetics.f84Rate`), the F84 weights of CASTER for these frequencies (`Caster.f84Weight`,
the weights `External.Zhang2025.siteWeight` of ASTER's implementation), and a rate field `ρ ω`.
"Any form of mutation rate heterogeneity" is read as lean4-caster's model has it
(`Caster.IsRateLaw`): the rate `ρ ω D h` on the branch of `σ` above its node with cluster `D`, at
the height `h`, may vary across the sites (with any law of the rate field), across the branches of
`σ` and along each branch in time; it is positive and locally integrable along each branch, and
the lineages of the gene tree in one branch of `σ` at a given height share its rate. The base
frequencies and `κ` may vary across the sites too. With several sites per gene, sharing the rates
of their gene, the same holds (`External.Zhang2025.caster_multiSite_consistent`).

Then the probability that the unrooted species tree is the only binary tree of largest CASTER
score tends to one as the number `k` of sites grows. From CASTER's Theorem 1
(`External.Zhang2025.caster_theorem1_site`). -/
theorem caster_site_consistent {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*}
    [MeasurableSpace Ω'] {ν : Measure Ω'} {ρ : Ω' → Wastral.MSCRateField X}
    (hρ : Caster.IsRateLaw ν ρ) {π : Ω' → Nucleotide → ℝ} {κ : Ω' → ℝ}
    (hπ : ∀ ω, IsPosDist (π ω)) (hκ : ∀ ω, 0 ≤ κ ω)
    (hπm : ∀ x, Measurable fun ω => π ω x) (hκm : Measurable κ) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => Caster.siteGeneLaw σ ν ρ
          (fun ω => ⟨π ω, Phylogenetics.f84Rate (π ω) (κ ω), Caster.f84Weight (π ω)⟩))
        {g | ∀ T, IsBinaryTree T → T ≠ unroot σ.clusters →
          ∑ i ∈ range k,
              quartetSupport (fun q => Caster.quartetWeight (Caster.f84Weight (π (g i).1.2)) q
                (g i).2) T <
            ∑ i ∈ range k,
              quartetSupport (fun q => Caster.quartetWeight (Caster.f84Weight (π (g i).1.2)) q
                (g i).2) (unroot σ.clusters)})
      atTop (𝓝 1) := by
  refine caster_theorem1_site hσ hρ ⟨fun ω => Or.inr ⟨κ ω, hκ ω, hπ ω, rfl, rfl⟩, hπm,
    fun x y => ?_, fun xa xb xc xd => ?_⟩
  · simp only [Phylogenetics.f84Rate, Phylogenetics.f84Lambda, Matrix.smul_apply,
      Phylogenetics.withDiagonal, smul_eq_mul, Phylogenetics.piR, Phylogenetics.piY]
    split_ifs <;> fun_prop
  · simp only [Caster.f84Weight, Phylogenetics.piR, Phylogenetics.piY]
    fun_prop

/-- **CASTER-pair is statistically consistent under the LM models** (`sec-caster:pair`). ASTER,
Section "CASTER": "CASTER-pair models patterns across pairs of sites but assumes one of three
6-parameter 'lumpable' sub-models of GTR (one is a generalization of TN93)".

Let `σ` be a binary species tree. The pairs of sites (one per gene) are independent and
identically distributed: each has its gene tree from the multispecies coalescent on `σ`
(`Caster.pairGeneLaw`), on which its two sites evolve independently, and its parameters `ω`, drawn
from a law `ν`: a rate field `ρ ω` (`Caster.IsRateLaw`, as in `caster_site_consistent`) and a
scheme `s ω` that is LM1, LM2 or LM3 (lean4-caster's `Caster.lm1Rate`, Eq. S1, and its images under
the exchange of `G` with `T` and with `C`), with admissible parameters and the weights of CASTER's
fig. S2, its frequencies, rate matrix and weights measurable in `ω`. Each LM model is a GTR model
strongly lumpable into two pairs of bases; LM1 contains TN93
(`External.Zhang2025.isLM_RY_of_isTN93`, from lean4-caster's `Caster.isLM1_of_isTN93` for its
matrices).
Its seven parameters, the frequencies and `α, β, γ, δ`, are determined by its rate matrix, and a
common factor of `α, β, γ, δ` is a factor of the matrix (`External.Zhang2025.caster_lm1_params`,
`External.Zhang2025.caster_lm23_params`): ASTER's six leave out this overall rate.

Then the probability that the unrooted species tree is the only binary tree of largest CASTER-pair
score tends to one as the number `k` of pairs grows. From CASTER's Theorem 1
(`External.Zhang2025.caster_theorem1_pair`). -/
theorem caster_pair_consistent {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*}
    [MeasurableSpace Ω'] {ν : Measure Ω'} {ρ : Ω' → Wastral.MSCRateField X}
    (hρ : Caster.IsRateLaw ν ρ) {s : Ω' → Caster.PairScheme}
    (hLM : ∀ ω, ∃ α β γ δ,
      (Caster.IsLM1Param (s ω).π α β γ δ ∧ (s ω).Q = Caster.lm1Rate (s ω).π α β γ δ ∧
        (s ω).w = Caster.lm1Weight (s ω).π) ∨
      (Caster.IsLM1Param ((s ω).π ∘ Caster.swapGT) α β γ δ ∧
        (s ω).Q = Caster.lm2Rate (s ω).π α β γ δ ∧ (s ω).w = Caster.lm2Weight (s ω).π) ∨
      (Caster.IsLM1Param ((s ω).π ∘ Caster.swapGC) α β γ δ ∧
        (s ω).Q = Caster.lm3Rate (s ω).π α β γ δ ∧ (s ω).w = Caster.lm3Weight (s ω).π))
    (hπm : ∀ x, Measurable fun ω => (s ω).π x) (hQm : ∀ x y, Measurable fun ω => (s ω).Q x y)
    (hwm : ∀ xa xb xc xd, Measurable fun ω => (s ω).w xa xb xc xd) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => Caster.pairGeneLaw σ ν ρ s)
        {g | ∀ T, IsBinaryTree T → T ≠ unroot σ.clusters →
          ∑ i ∈ range k, quartetSupport (fun q => Caster.quartetWeight (s (g i).1.2).w q (g i).2)
              T <
            ∑ i ∈ range k, quartetSupport
              (fun q => Caster.quartetWeight (s (g i).1.2).w q (g i).2) (unroot σ.clusters)})
      atTop (𝓝 1) :=
  caster_theorem1_pair hσ hρ ⟨hLM, hπm, hQm, hwm⟩

/-! ### The score without listing quartets -/

/-- **The F84 weight of a tripartition from its counters** (CASTER's Eq. S9): `W(P₁; P₂, P₃)` in
one column, as a polynomial in the counters `c₁, c₂, c₃` of the parts (`cⱼ x`: the number of
species of `Pⱼ` with the base `x` in the column):
`(2 π_A π_G (C(c₁A, 2) + C(c₁G, 2)) - (π_A² + π_G²) c₁A c₁G)
   × (2 π_C π_T (c₂C c₃C + c₂T c₃T) - (π_C² + π_T²)(c₂C c₃T + c₂T c₃C))`
plus the same with the purines and the pyrimidines exchanged. -/
def f84CountWeight (π : Nucleotide → ℝ) (c₁ c₂ c₃ : Nucleotide → ℕ) : ℝ :=
  (2 * π .A * π .G * (((c₁ .A).choose 2 : ℕ) + ((c₁ .G).choose 2 : ℕ) : ℝ) -
      (π .A ^ 2 + π .G ^ 2) * (c₁ .A : ℝ) * (c₁ .G : ℝ)) *
    (2 * π .C * π .T * ((c₂ .C : ℝ) * (c₃ .C : ℝ) + (c₂ .T : ℝ) * (c₃ .T : ℝ)) -
      (π .C ^ 2 + π .T ^ 2) * ((c₂ .C : ℝ) * (c₃ .T : ℝ) + (c₂ .T : ℝ) * (c₃ .C : ℝ))) +
  (2 * π .C * π .T * (((c₁ .C).choose 2 : ℕ) + ((c₁ .T).choose 2 : ℕ) : ℝ) -
      (π .C ^ 2 + π .T ^ 2) * (c₁ .C : ℝ) * (c₁ .T : ℝ)) *
    (2 * π .A * π .G * ((c₂ .A : ℝ) * (c₃ .A : ℝ) + (c₂ .G : ℝ) * (c₃ .G : ℝ)) -
      (π .A ^ 2 + π .G ^ 2) * ((c₂ .A : ℝ) * (c₃ .G : ℝ) + (c₂ .G : ℝ) * (c₃ .A : ℝ)))

omit [Fintype X] in
/-- Eq. S9 with `f84CountWeight`. -/
private theorem caster_sideWeight_f84_eq_count (π : Nucleotide → ℝ) (m : X → Nucleotide)
    (P₁ P₂ P₃ : Finset X) :
    Caster.sideWeight (Caster.f84Weight π) m P₁ P₂ P₃ =
      f84CountWeight π (Caster.count P₁ m) (Caster.count P₂ m) (Caster.count P₃ m) := by
  rw [caster_eq_S9 π m P₁ P₂ P₃, f84CountWeight]

/-- **CASTER's score without listing quartets** (`intro:no-enumeration`). ASTER, Introduction: "they
optimize this sum without ever listing or enumerating all quartets". For a binary tree `T` and an
alignment `M` whose column `j` has the F84 weights `Caster.f84Weight (π j)`, twice CASTER-site's
score of `T` is the sum, over the nodes `U` of a binary rooting `H` of `T` (other than the root,
with children `l U`, `r U` and tripartition `(l U | r U | Uᶜ)`) and the columns `j`, of
`f84CountWeight` at the counters `Caster.count P (M j)` of the three parts (the numbers of species
of each part with each base), the part holding the cherry in each of the three positions: no
quartet is listed. From CASTER's Eqs. S7 and S9
(`External.Zhang2025.caster_eq_S7`, `External.Zhang2025.caster_eq_S9`). -/
theorem caster_score_from_counters {ι : Type*} [Fintype ι] (π : ι → Nucleotide → ℝ)
    (M : ι → X → Nucleotide) {T : Finset (Finset X)} (hT : IsBinaryTree T) :
    ∃ (H : Finset (Finset X)) (l r : Finset X → Finset X), IsHierarchy H ∧ unroot H = T ∧
      (∀ U ∈ H, 2 ≤ #U → l U ≠ r U ∧ childClusters H U = {l U, r U}) ∧
      2 * Caster.casterScore (fun j => Caster.f84Weight (π j)) M T =
        ∑ U ∈ H.filter (fun U => 2 ≤ #U ∧ U ≠ univ), ∑ j,
          (f84CountWeight (π j) (Caster.count (l U) (M j)) (Caster.count (r U) (M j))
              (Caster.count Uᶜ (M j)) +
            f84CountWeight (π j) (Caster.count (r U) (M j)) (Caster.count Uᶜ (M j))
              (Caster.count (l U) (M j)) +
            f84CountWeight (π j) (Caster.count Uᶜ (M j)) (Caster.count (l U) (M j))
              (Caster.count (r U) (M j))) := by
  obtain ⟨H, l, r, hH, hHT, hlr, -⟩ := hT.exists_two_mul_quartetSupport (fun _ => 0)
  refine ⟨H, l, r, hH, hHT, hlr, ?_⟩
  rw [← hHT, caster_eq_S7 (fun j => Caster.isQuartetSymmetric_f84Weight (π j)) M hH hlr,
    ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  refine sum_congr rfl fun U _ => ?_
  simp only [Caster.tripWeight, caster_sideWeight_f84_eq_count]

end Aster
