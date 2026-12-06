module

public import Aster.Search.Algorithm
public import Aster.Tools.AstralIV
public import Wastral.Algorithm.NaivePlacement

/-!
# The ASTER search under dominance

Zhang, Nielsen, Mirarab 2025, Section "ASTER" (`aster:dp`): the search comprises "(i) the greedy
inference of a set of initial trees using the sequential placement of species into a growing tree,
(ii) nearest-neighbor interchange (NNI) moves to improve each initial tree, and (iii) dynamic
programing akin to ASTRAL to find an optimal tree drawing its tripartitions from initial trees".
Introduction (`intro:consistent-sum`): the methods "optimize a score that is proved to be
statistically consistent ... for a quartet and is then summed over all quartets".

When every quartet tree of a binary tree `S` outweighs its alternatives (`Dominates w S`), each
stage of the search returns `S`, whatever choices it makes: the order of the species, the
placements among those of largest score, the improving moves, the number of initial trees and the
breaking of ties in the dynamic program. This is the argument of wASTRAL's Theorem 4 (Zhang, Mirarab
2022b), with its Corollary 1, for ASTER's specification of the search and any weights of the quartet
trees: `Wastral.exists_place_agrees`, `Wastral.exists_of_not_agrees` and
`Wastral.quartetSupport_restrictWeight_lt`.

* `IsGreedyPlacement.agrees_of_dominates`, `IsGreedyTree.agrees_of_dominates` (`aster:placement`):
  a greedy placement onto a tree that agrees with `S` on its species agrees with `S` on these
  species and the new one; so every greedy tree, in every order, agrees with `S` on the species
  placed so far (`Wastral.Agrees`);
* `IsGreedyTree.unroot_eq_of_dominates`: a greedy tree on all the species is `S`;
* `IsInitialTree.eq_of_dominates` (`aster:nni`): every initial tree is `S`, since the moves
  cannot improve the unique optimum;
* `aster_search_eq_of_dominates`, `isAsterOutput_eq_of_dominates`, `isAsterOutput_iff_of_dominates`
  (`aster:dp`): every run of the search returns `S`, and `S` is its only output;
* `IsQuartetConsistent.tendsto_aster_output` (`intro:consistent-sum`, `aster:dp`): for weights
  consistent for each quartet, with probability tending to one the search returns the species tree
  and nothing else: the ASTER search is a statistically consistent estimator;
* `astral_tendsto_aster_output` (`astraliv:consistency`): in particular for ASTRAL's weights under
  the multispecies coalescent.
-/

@[expose] public noncomputable section

namespace Aster

open Finset Phylogenetics MeasureTheory Filter Topology
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### Greedy placement -/

/-- The score of a rooted tree on the species `Y` is the score of the tree for the weights
restricted to the quartet trees on `Y`. -/
theorem subScore_eq_quartetSupport_restrictWeight (w : QuartetTree X → ℝ) (Y : Finset X)
    (R : Finset (Finset X)) :
    subScore w Y R = quartetSupport (Wastral.restrictWeight Y w) R := by
  unfold subScore quartetSupport Wastral.restrictWeight Displays
  refine sum_congr rfl fun s _ => ?_
  by_cases h1 : s.taxa ⊆ Y <;> by_cases h2 : ∃ V ∈ R, V ∩ s.taxa ∈ s.val <;> simp [h1, h2]

/-- **A greedy placement keeps agreeing with the dominant tree** (`aster:placement`). Let the
quartet trees of the binary tree `S` outweigh their alternatives, and the binary tree `R` on the
species `Y` agree with `S` on `Y`. Every greedy placement of a new species `i` onto `R` agrees with
`S` on `Y` and `i`. The argument of wASTRAL's Theorem 4 (Zhang, Mirarab 2022b), its Corollary 1:
some placement agrees (`Wastral.exists_place_agrees`); a placement that does not misses a quartet
tree of `S` (`Wastral.exists_of_not_agrees`) and so has a smaller score
(`Wastral.quartetSupport_restrictWeight_lt`), so that it is not of largest score. -/
theorem IsGreedyPlacement.agrees_of_dominates {w : QuartetTree X → ℝ} {S : Finset (Finset X)}
    (hS : IsBinaryTree S) (hm : Dominates w S) {Y : Finset X} {R R' : Finset (Finset X)} {i : X}
    (hR : IsBinaryClusterTree univ Y R) (hi : i ∉ Y) (hRS : Wastral.Agrees R Y S)
    (hp : IsGreedyPlacement w Y R i R') : Wastral.Agrees R' (insert i Y) S := by
  obtain ⟨U', hU', rfl, hmax⟩ := hp
  obtain ⟨U, hU, hUS⟩ := Wastral.exists_place_agrees hS hR hi hRS
  have hbin : IsBinaryClusterTree univ (insert i Y) (place R U' i) := hR.place hU' hi
  have hu : ∀ s s', Displays (place R U' i) s → Displays (place R U' i) s' →
      s.taxa = s'.taxa → s = s' :=
    fun _ _ h h' e => Wastral.displays_eq_of_nested_or_disjoint hbin.laminar h h' e
  by_contra hnot
  obtain ⟨s, hsY, hds, hnds⟩ := Wastral.exists_of_not_agrees hS hu hnot
  have hlt := (Wastral.quartetSupport_restrictWeight_lt (c := w)
    (fun q hq h4 => Wastral.exists_displays_of_isBinaryClusterTree hbin hq h4) hu
    (fun q _ h4 => hS.exists_displays h4)
    (fun s s' h h' e => hS.isUnrootedTree.displays_unique h h' e)
    (fun s _ hs r hr => hm s hs r hr)).2 ⟨s, hsY, hds, hnds⟩
  have hle := hmax U hU
  have e : place R U i = Wastral.place R U i := rfl
  rw [subScore_eq_quartetSupport_restrictWeight, subScore_eq_quartetSupport_restrictWeight, e,
    Wastral.quartetSupport_restrictWeight_congr hUS] at hle
  linarith

/-- **Greedy trees agree with the dominant tree** (`aster:placement`). If the quartet trees of the
binary tree `S` outweigh their alternatives, every tree built by greedy sequential placement, in any
order and with any choice among the placements of largest score, agrees with `S` on the species
placed so far: it displays exactly the quartet trees of `S` on these species. The argument of
wASTRAL's Theorem 4 (Zhang, Mirarab 2022b): `IsGreedyPlacement.agrees_of_dominates`, by induction
over the placements. -/
theorem IsGreedyTree.agrees_of_dominates {w : QuartetTree X → ℝ} {S : Finset (Finset X)}
    (hS : IsBinaryTree S) (hm : Dominates w S) {l : List X} {Y : Finset X}
    {R : Finset (Finset X)} (h : IsGreedyTree w l Y R) : Wastral.Agrees R Y S := by
  induction h with
  | single x =>
    intro s hs
    have := card_le_card hs
    rw [s.card_taxa, card_singleton] at this
    omega
  | step h hi hp ih => exact hp.agrees_of_dominates hS hm h.isBinaryClusterTree hi ih

/-- **Greedy placement finds the dominant tree** (`aster:placement`). If the quartet trees of the
binary tree `S` outweigh their alternatives, every tree built by greedy sequential placement of all
the species, in any order, is `S` once unrooted. The argument of wASTRAL's Theorem 4 (Zhang, Mirarab
2022b): `IsGreedyTree.agrees_of_dominates`. -/
theorem IsGreedyTree.unroot_eq_of_dominates {w : QuartetTree X → ℝ} {S : Finset (Finset X)}
    (hS : IsBinaryTree S) (hm : Dominates w S) {l : List X} {R : Finset (Finset X)}
    (h : IsGreedyTree w l univ R) : unroot R = S :=
  Astral.eq_of_forall_displays h.isBinaryTree_unroot hS fun s hs =>
    (h.agrees_of_dominates hS hm s (subset_univ _)).1 (Wastral.displays_unroot_iff.1 hs)

/-! ### The search -/

/-- **Every initial tree is the dominant tree** (`aster:placement`, `aster:nni`). If the quartet
trees of the binary tree `S` outweigh their alternatives, greedy placement in any order builds `S`
(`IsGreedyTree.unroot_eq_of_dominates`), and no move improves `S`, the unique binary tree of largest
score (`quartetSupport_lt_of_dominates`, `IsNNIImprovement.eq_of_isWQCOptimal`). -/
theorem IsInitialTree.eq_of_dominates {w : QuartetTree X → ℝ} {S : Finset (Finset X)}
    (hS : IsBinaryTree S) (hm : Dominates w S) {T : Finset (Finset X)}
    (h : IsInitialTree w T) : T = S := by
  obtain ⟨l, R, hg, himp⟩ := h
  rw [hg.unroot_eq_of_dominates hS hm] at himp
  exact himp.eq_of_isWQCOptimal ((isWQCOptimal_iff_of_dominates hS hm S).2 rfl)

/-- **The ASTER search returns the dominant tree** (`aster:dp`, with `aster:placement` and
`aster:nni`). If the quartet trees of the binary tree `S` outweigh their alternatives, then for
every number `r ≥ 1` of initial trees, each built by greedy placement in any order and improved by
any moves, the dynamic program over their tripartitions returns `S`, under any rule for breaking
ties: every initial tree is `S` (`IsInitialTree.eq_of_dominates`), and the search returns `S` when
it meets it (`IsAsterOutput.eq_of_dominates_of_initial`). The argument of wASTRAL's Theorem 4
(Zhang, Mirarab 2022b), with `Wastral.exists_place_agrees`, `Wastral.exists_of_not_agrees` and
`Wastral.quartetSupport_restrictWeight_lt`. -/
theorem aster_search_eq_of_dominates {w : QuartetTree X → ℝ} {S : Finset (Finset X)}
    (hS : IsBinaryTree S) (hm : Dominates w S) {r : ℕ} (hr : 0 < r)
    {𝒮 : Fin r → Finset (Finset X)} (h𝒮 : ∀ i, IsInitialTree w (𝒮 i)) {R : Finset (Finset X)}
    (hR : IsTripTraceback w (initialTripartitions 𝒮) univ R) : unroot R = S :=
  IsAsterOutput.eq_of_dominates_of_initial hS hm ⟨0, hr⟩ ((h𝒮 _).eq_of_dominates hS hm) hR

/-- **Every output of the ASTER search is the dominant tree** (`aster:dp`):
`aster_search_eq_of_dominates` for an output, by the argument of wASTRAL's Theorem 4 (Zhang, Mirarab
2022b). -/
theorem isAsterOutput_eq_of_dominates {w : QuartetTree X → ℝ} {S : Finset (Finset X)}
    (hS : IsBinaryTree S) (hm : Dominates w S) {T : Finset (Finset X)}
    (hT : IsAsterOutput w T) : T = S := by
  obtain ⟨r, 𝒮, hr, h𝒮, R, hR, rfl⟩ := hT
  exact aster_search_eq_of_dominates hS hm hr h𝒮 hR

/-- **The outputs of the ASTER search under dominance** (`aster:dp`). If the quartet trees of the
binary tree `S` outweigh their alternatives, the search has exactly one output, `S`: every output is
`S` by the argument of wASTRAL's Theorem 4 (Zhang, Mirarab 2022b), `isAsterOutput_eq_of_dominates`,
and the search has an output, `exists_isAsterOutput`. -/
theorem isAsterOutput_iff_of_dominates {w : QuartetTree X → ℝ} {S : Finset (Finset X)}
    (hS : IsBinaryTree S) (hm : Dominates w S) (T : Finset (Finset X)) :
    IsAsterOutput w T ↔ T = S := by
  refine ⟨isAsterOutput_eq_of_dominates hS hm, ?_⟩
  rintro rfl
  have : Nonempty X := by
    obtain ⟨H, hH, -, -⟩ := hS
    obtain ⟨x, -⟩ := hH.2.2.1 univ hH.1
    exact ⟨x⟩
  obtain ⟨T', hT'⟩ := exists_isAsterOutput w
  rwa [isAsterOutput_eq_of_dominates hS hm hT'] at hT'

/-! ### Consistency of the search -/

/-- **The ASTER search is statistically consistent** (`intro:consistent-sum`, `aster:dp`). If the
weights are consistent for each quartet of the binary species tree `S`, then with probability
tending to one the search returns `S`, and nothing else, for every number of initial trees, every
order of placement, every choice of improving moves and every rule for breaking ties: with
probability tending to one the quartet trees of `S` outweigh their alternatives
(`IsQuartetConsistent.tendsto_dominates`), and then every output of the search is `S`
(`isAsterOutput_iff_of_dominates`, by the argument of wASTRAL's Theorem 4 (Zhang, Mirarab
2022b)). -/
theorem IsQuartetConsistent.tendsto_aster_output {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → QuartetTree X → ℝ} {S : Finset (Finset X)}
    (hS : IsBinaryTree S) (h : IsQuartetConsistent P W S) :
    Tendsto (fun k => P {ω | ∀ T, IsAsterOutput (W k ω) T ↔ T = S}) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le h.tendsto_dominates tendsto_const_nhds
    (fun _ => measure_mono fun _ hω => isAsterOutput_iff_of_dominates hS hω)
    (fun _ => prob_le_one)

/-- **The ASTER search with ASTRAL's weights is a consistent estimator of the species tree**
(`astraliv:consistency`, `intro:consistent-sum`, `aster:dp`). Under the multispecies coalescent on a
binary species tree `σ`, for the gene-tree counts of the first `k` gene trees as weights, with
probability tending to one the search returns the unrooted species tree, and nothing else, whatever
choices it makes (`astral_isQuartetConsistent`, `IsQuartetConsistent.tendsto_aster_output`). -/
theorem astral_tendsto_aster_output {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset X)}
    (hG : Astral.IsMSCSample σ P G) :
    Tendsto (fun k => P {ω | ∀ T, IsAsterOutput (Astral.geneWeight (Astral.geneTrees G k ω)) T ↔
      T = unroot σ.clusters}) atTop (𝓝 1) :=
  (astral_isQuartetConsistent hσ hG).tendsto_aster_output
    (isBinaryTree_iff.2 ⟨σ.clusters, ⟨σ.isHierarchy, hσ⟩, rfl⟩)

end Aster
