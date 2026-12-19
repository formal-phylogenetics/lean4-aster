module

public import Aster.Framework.Objective
public import Astral.Approach.Theorem2
public import Mathlib.Probability.StrongLaw

/-!
# A score consistent for each quartet, summed over all quartets

Zhang, Nielsen, Mirarab 2025, introduction (`intro:consistent-sum`): "What connects these methods is
that they all optimize a score that is proved to be statistically consistent under the multi-species
coalescent (MSC) model of incomplete lineage sorting (ILS) for a quartet and is then summed over all
quartets".

The data come in units (gene trees for the ASTRAL tools, sites or pairs of sites for CASTER), and
after `k` units each quartet tree `q` has a weight `W k ω q`. The score of a tree is the sum of the
weights of the quartet trees it induces (`Aster.quartetSupport_eq_sum_quartets`).

* `IsQuartetConsistent`: the score is statistically consistent for each quartet: for every quartet
  tree `s` of the species tree `S` and each alternative `r` on the same four species, the
  probability that `s` outweighs `r` tends to one;
* `IsQuartetConsistent.tendsto_dominates`: then with probability tending to one every quartet tree
  of `S` outweighs both alternatives at once (a union bound over the finitely many quartets);
* `IsQuartetConsistent.tendsto_optimal`: and with probability tending to one `S` is the only binary
  tree of largest score: maximizing the summed score is a statistically consistent estimator of the
  topology of `S`;
* `isQuartetConsistent_of_iid`: the weights summed over independent, identically distributed units
  are consistent for each quartet as soon as, for one unit, each quartet tree of `S` has a larger
  expected weight than its alternatives (the strong law of large numbers). This is the form in which
  the consistency of each tool's quartet score is proved: Mirarab et al. 2014 (gene-tree counts,
  from the four-taxon probabilities of Allman et al. 2011), Zhang and Mirarab 2022b (expected gaps
  of the weighted scores, Propositions 1-3), Zhang et al. 2025 (expected site-pattern weights of
  each gene, Theorem 1).

The paper takes the passage from a consistent score per quartet to a consistent estimator for
granted; the argument is that of Mirarab et al. 2014, Theorem 2.
-/

@[expose] public noncomputable section

namespace Aster

open Finset Phylogenetics MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal

variable {X : Type*} [Fintype X] [DecidableEq X] {Ω : Type*} [MeasurableSpace Ω]

/-! ### Finitely many events of probability tending to one -/

/-- If finitely many measurable events each have probability tending to one, so does their
intersection. -/
theorem tendsto_measure_biInter_finset {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type*}
    (I : Finset ι) {A : ι → ℕ → Set Ω} (hA : ∀ i ∈ I, ∀ k, MeasurableSet (A i k))
    (h : ∀ i ∈ I, Tendsto (fun k => P (A i k)) atTop (𝓝 1)) :
    Tendsto (fun k => P (⋂ i ∈ I, A i k)) atTop (𝓝 1) := by
  have hcompl : ∀ i ∈ I, Tendsto (fun k => P (A i k)ᶜ) atTop (𝓝 0) := by
    intro i hi
    have e : (fun k => P (A i k)ᶜ) = fun k => 1 - P (A i k) := by
      funext k
      exact prob_compl_eq_one_sub (hA i hi k)
    rw [e]
    have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) (h i hi)
      (Or.inl ENNReal.one_ne_top)
    simpa using this
  have hsum : Tendsto (fun k => ∑ i ∈ I, P (A i k)ᶜ) atTop (𝓝 0) := by
    have := tendsto_finsetSum I hcompl
    simpa using this
  have hU : Tendsto (fun k => P (⋃ i ∈ I, (A i k)ᶜ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      (fun k => measure_biUnion_finset_le I _)
  have hmeas : ∀ k, MeasurableSet (⋂ i ∈ I, A i k) := fun k =>
    Finset.measurableSet_biInter I fun i hi => hA i hi k
  have e : (fun k => P (⋂ i ∈ I, A i k)) = fun k => 1 - P (⋃ i ∈ I, (A i k)ᶜ) := by
    funext k
    rw [← Set.compl_iInter₂, prob_compl_eq_one_sub (hmeas k),
      ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one]
  rw [e]
  have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hU (Or.inl ENNReal.one_ne_top)
  simpa using this

/-! ### Consistency for each quartet -/

/-- **A score statistically consistent for each quartet.** The random weights `W k` of the quartet
trees after `k` units of data are random variables, and for each quartet tree `s` of `S` and each
alternative `r` on its four species, the probability that `s` has the larger weight tends to one as
`k` grows. -/
structure IsQuartetConsistent (P : Measure Ω) (W : ℕ → Ω → QuartetTree X → ℝ)
    (S : Finset (Finset X)) : Prop where
  measurable : ∀ k s, Measurable fun ω => W k ω s
  tendsto : ∀ s, Displays S s → ∀ r ∈ s.alternatives,
    Tendsto (fun k => P {ω | W k ω r < W k ω s}) atTop (𝓝 1)

/-- The quartet trees of `S` and their alternatives. -/
def dominancePairs (S : Finset (Finset X)) : Finset (QuartetTree X × QuartetTree X) :=
  univ.filter fun p => Displays S p.1 ∧ p.2 ∈ p.1.alternatives

omit [MeasurableSpace Ω] in
theorem setOf_dominates (w : Ω → QuartetTree X → ℝ) (S : Finset (Finset X)) :
    {ω | Dominates (w ω) S} = ⋂ p ∈ dominancePairs S, {ω | w ω p.2 < w ω p.1} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, dominancePairs, mem_filter, mem_univ, true_and,
    Dominates]
  constructor
  · rintro h ⟨s, r⟩ ⟨hs, hr⟩
    exact h s hs r hr
  · intro h s hs r hr
    exact h (s, r) ⟨hs, hr⟩

/-- With probability tending to one, every quartet tree of `S` outweighs both alternatives at
once. -/
theorem IsQuartetConsistent.tendsto_dominates {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → QuartetTree X → ℝ} {S : Finset (Finset X)} (h : IsQuartetConsistent P W S) :
    Tendsto (fun k => P {ω | Dominates (W k ω) S}) atTop (𝓝 1) := by
  simp_rw [setOf_dominates]
  refine tendsto_measure_biInter_finset _ (fun p _ k => ?_) (fun p hp => ?_)
  · exact measurableSet_lt (h.measurable k p.2) (h.measurable k p.1)
  · obtain ⟨hs, hr⟩ := (mem_filter.1 hp).2
    exact h.tendsto p.1 hs p.2 hr

/-- **Consistency of the summed score** (`intro:consistent-sum`). If the score is consistent for
each quartet, then with probability tending to one the binary species tree `S` is the only binary
tree of largest score: maximizing the score summed over all quartets is a statistically consistent
estimator of the topology of `S`, whatever the rule for breaking ties. -/
theorem IsQuartetConsistent.tendsto_optimal {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → QuartetTree X → ℝ} {S : Finset (Finset X)} (hS : IsBinaryTree S)
    (h : IsQuartetConsistent P W S) :
    Tendsto (fun k => P {ω | ∀ T, IsWQCOptimal (W k ω) T ↔ T = S}) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le h.tendsto_dominates tendsto_const_nhds
    (fun _ => measure_mono fun _ hω => PhyloAstral.isWQCOptimal_iff_of_dominates hS hω)
    (fun _ => prob_le_one)

/-! ### Independent units -/

/-- **Expected dominance per unit gives a score consistent for each quartet.** Let the units of
data (gene trees, sites) give independent, identically distributed weight vectors `x j`, integrable,
such that each quartet tree of `S` has a strictly larger expected weight than its alternatives. Then
the weights summed over the first `k` units are consistent for each quartet: by the strong law of
large numbers, almost surely the averages converge to the expectations, so that for all large `k`
the summed weight of each quartet tree of `S` exceeds those of its alternatives. -/
theorem isQuartetConsistent_of_iid {P : Measure Ω} [IsProbabilityMeasure P]
    (x : ℕ → Ω → QuartetTree X → ℝ) (hmeas : ∀ j, Measurable (x j))
    (hint : ∀ q, Integrable (fun ω => x 0 ω q) P)
    (hindep : Pairwise fun i j => IndepFun (x i) (x j) P)
    (hident : ∀ j, IdentDistrib (x j) (x 0) P P) {S : Finset (Finset X)}
    (hgap : ∀ s, Displays S s → ∀ r ∈ s.alternatives,
      ∫ ω, x 0 ω r ∂P < ∫ ω, x 0 ω s ∂P) :
    IsQuartetConsistent P (fun k ω q => ∑ j ∈ range k, x j ω q) S := by
  have hev : ∀ q : QuartetTree X, Measurable fun f : QuartetTree X → ℝ => f q :=
    fun q => measurable_pi_apply q
  -- the strong law for each coordinate
  have hslln : ∀ q : QuartetTree X, ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ range n, x j ω q) atTop (𝓝 (∫ ω, x 0 ω q ∂P)) := by
    intro q
    have := strong_law_ae (μ := P) (fun j ω => x j ω q) (hint q)
      (fun i j hij => (hindep hij).comp (hev q) (hev q)) (fun j => (hident j).comp (hev q))
    simpa only [smul_eq_mul] using this
  refine ⟨fun k q => ?_, fun s hs r hr => ?_⟩
  · exact Finset.measurable_sum _ fun j _ => (hev q).comp (hmeas j)
  · refine Astral.tendsto_measure_of_ae_eventually ?_
    filter_upwards [hslln s, hslln r] with ω hωs hωr
    have hd := (hωs.sub hωr).eventually (lt_mem_nhds (sub_pos.2 (hgap s hs r hr)))
    filter_upwards [hd, eventually_gt_atTop 0] with k hk hk0
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
    rw [sub_pos, mul_lt_mul_iff_right₀ (inv_pos.2 hkpos)] at hk
    exact hk

end Aster
