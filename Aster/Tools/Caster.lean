module

public import Aster.Framework.Consistency
public import Aster.External.Zhang2025.Site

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
  gene tree it is `External.Zhang2025.f84_expected_lt`.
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
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := ne_of_card_four h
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

end Aster
