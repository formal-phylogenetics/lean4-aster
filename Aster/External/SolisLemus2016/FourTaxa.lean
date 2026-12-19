module

public import PhyloNetwork.External.SolisLemus2016.Network

/-!
# Solís-Lemus, Yang, Ané 2016: anomalous unrooted gene trees on four taxa under gene flow

C. Solís-Lemus, M. Yang, C. Ané, *Inconsistency of species-tree methods under gene flow*,
Syst. Biol. 65 (2016) 843-851, section "Anomalous unrooted gene trees on 4 taxa" (pp. 4-5 of the
accepted manuscript), Fig. 1 and Table 1. The network is `cycleNet` of lean4-phylo-network
(`PhyloNetwork.External.SolisLemus2016.Network`), with the arcs `cut`, `hx`, `hy`, `rx`, `ry` of
lengths `t₁`, `t₂`, `t₃`, `t₄`, `t₅`, and the gene flow `hy` of inheritance `γ`. The paper's model,
in which each allele takes a parent at a reticulation independently of the others, is the network
multispecies coalescent with inheritance correlation `ρ = 0`.

* `cf_abcd`: the concordance factor of the major quartet `AB|CD` (p. 5);
* `alternatives_abcd`, `cf_alternatives`: each minor quartet, `CA|BD` (`acbd`) or `CB|AD`
  (`adbc`), has `(1 - CF_AB|CD) / 2` (p. 5);
* `no_anomaly_common`: under common inheritance (`ρ = 1`, the model of Kubatko 2009 that the
  Discussion contrasts), `AB|CD` is strictly the most frequent at all valid parameters;
* `slMetric`, `isMetric_slMetric`: the branch lengths of set 1 of Table 1, with `γ = 0.3`;
* `majorChoice`, `displays_major`: the major tree, which keeps the parent of inheritance
  `1 - γ > 1/2` at the reticulation, displays `AB|CD`;
* `cf_slMetric`, `cf_slMetric_bounds`: there `CF_AB|CD` is between `0.29` and `0.319` (Table 1:
  `0.300`), so the minor quartets have more than `1/3` each (Table 1: `0.350`);
* `anomaly`: **the quartet of the major tree is not the most frequent quartet gene tree**,
  although `γ < 1/2`: both minor quartets are strictly more frequent;
* `displayCF_eq_nmscCF`, `anomaly_displayCF`: the same for `displayCF` of the distribution of
  gene trees, the form of the quartet concordance factors of ASTRAL's consistency
  (`Astral.Approach.Theorem2`).
-/

@[expose] public noncomputable section

open Phylogenetics Phylogenetics.RootedNetwork Phylogenetics.NMSC Phylogenetics.FinFour Finset
open scoped Classical

namespace External.SolisLemus2016

/-- `e^{-a-b} = e^{-a} e^{-b}`. -/
private theorem exp_neg_sub (a b : ℝ) : Real.exp (-a - b) = Real.exp (-a) * Real.exp (-b) := by
  rw [← Real.exp_add]
  ring_nf

/-- `e^{-a-b-c} = e^{-a} (e^{-b} e^{-c})`. -/
private theorem exp_neg_sub_sub (a b c : ℝ) :
    Real.exp (-a - b - c) = Real.exp (-a) * (Real.exp (-b) * Real.exp (-c)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  ring_nf

/-- **The concordance factor of the major quartet** (`solislemus2016:cf`; Solís-Lemus, Yang, Ané
2016, p. 5, for the network of Fig. 1). With `t₁ = ℓ(cut)`, `t₂ = ℓ(hx)`, `t₃ = ℓ(hy)`, `t₄ = ℓ(rx)`, `t₅ = ℓ(ry)` and
`γ` the inheritance of the gene flow `hy`, at independent inheritance (`ρ = 0`):
`CF_AB|CD = (1 - γ)² (1 - 2/3 e^{-t₁-t₂}) + 2γ(1 - γ)(1 - e^{-t₁} + 1/3 e^{-t₁-t₄-t₅})
  + γ² (1 - 2/3 e^{-t₁-t₃})`. -/
theorem cf_abcd {θ : MetricData E₃} (hθ : cycleNet.IsMetric θ) :
    nmscCF cycleNet θ 0 abcd =
      (1 - θ.inheritance .hy) ^ 2 * (1 - 2 / 3 * Real.exp (-θ.length .cut - θ.length .hx)) +
        2 * θ.inheritance .hy * (1 - θ.inheritance .hy) *
          (1 - Real.exp (-θ.length .cut) +
            1 / 3 * Real.exp (-θ.length .cut - θ.length .rx - θ.length .ry)) +
        θ.inheritance .hy ^ 2 * (1 - 2 / 3 * Real.exp (-θ.length .cut - θ.length .hy)) := by
  have hs : θ.inheritance .hx = 1 - θ.inheritance .hy := by
    linarith [inheritance_hx_add_hy hθ]
  rw [nmscCF_cycleNet_abcd hθ ⟨le_rfl, zero_le_one⟩, hs, exp_neg_sub_sub, exp_neg_sub, exp_neg_sub]
  ring

/-- The minor quartets `CA|BD` (`acbd`) and `CB|AD` (`adbc`) are the alternatives of `AB|CD`. -/
theorem alternatives_abcd : acbd ∈ abcd.alternatives ∧ adbc ∈ abcd.alternatives := by
  have h := QuartetTree.taxa_eq_univ (Fintype.card_fin 4)
  exact ⟨QuartetTree.mem_alternatives.2 ⟨by rw [h, h], by decide⟩,
    QuartetTree.mem_alternatives.2 ⟨by rw [h, h], by decide⟩⟩

/-- **The concordance factors of the minor quartets** (Solís-Lemus, Yang, Ané 2016, p. 5):
`CF_CA|BD = CF_CB|AD = (1 - CF_AB|CD) / 2`, at independent inheritance (`ρ = 0`). -/
theorem cf_alternatives {θ : MetricData E₃} (hθ : cycleNet.IsMetric θ) :
    ∀ r ∈ abcd.alternatives, nmscCF cycleNet θ 0 r = (1 - nmscCF cycleNet θ 0 abcd) / 2 :=
  fun _ hr => nmscCF_alternative_eq hθ ⟨le_rfl, zero_le_one⟩ hr

/-- **No anomaly under common inheritance** (Solís-Lemus, Yang, Ané 2016, Discussion, pp. 11-12:
"The appearance of anomalous gene trees on 4 taxa is contingent on this model with independent
parental origins of multiple alleles at the same locus"). In the model of Kubatko 2009, where all
alleles of a locus take the same parent at the reticulation (`ρ = 1`), the major quartet `AB|CD`
is strictly the most frequent at every valid parameters of the network of Fig. 1. -/
theorem no_anomaly_common {θ : MetricData E₃} (hθ : cycleNet.IsMetric θ) :
    ∀ r ∈ abcd.alternatives, nmscCF cycleNet θ 1 r < nmscCF cycleNet θ 1 abcd := by
  intro r hr
  rw [nmscCF_alternative_eq hθ ⟨zero_le_one, le_rfl⟩ hr]
  suffices h : 1 / 3 < nmscCF cycleNet θ 1 abcd by linarith
  have hhyb : ∀ f, f = E₃.hx ∨ f = E₃.hy → cycleNet.IsHybridArc f := by
    rintro f (rfl | rfl) <;>
    · unfold RootedNetwork.IsHybridArc
      rw [indegree_cycleNet]
      decide
  have hγx := hθ.2.2.2.1 .hx (hhyb _ (Or.inl rfl))
  have hγy := hθ.2.2.2.1 .hy (hhyb _ (Or.inr rfl))
  have hs := inheritance_hx_add_hy hθ
  have hcut : 0 < θ.length .cut := hθ.1 .cut (Chain.isTreeArc_of_unique fun f => target_u)
  have hE : Real.exp (-θ.length .cut) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hE₀ := Real.exp_pos (-θ.length .cut)
  have ha : Real.exp (-θ.length .hx) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith [hθ.2.1 .hx (hhyb _ (Or.inl rfl))])
  have hb : Real.exp (-θ.length .hy) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith [hθ.2.1 .hy (hhyb _ (Or.inr rfl))])
  rw [nmscCF_cycleNet_abcd hθ ⟨zero_le_one, le_rfl⟩]
  have hmix : θ.inheritance .hx * Real.exp (-θ.length .hx) +
      θ.inheritance .hy * Real.exp (-θ.length .hy) ≤ 1 := by
    nlinarith
  have key : (1 - Real.exp (-θ.length .cut)) + Real.exp (-θ.length .cut) *
      (θ.inheritance .hx * ((1 - 1) * θ.inheritance .hx + 1) *
          (1 - 2 / 3 * Real.exp (-θ.length .hx)) +
        θ.inheritance .hy * ((1 - 1) * θ.inheritance .hy + 1) *
          (1 - 2 / 3 * Real.exp (-θ.length .hy)) +
        2 / 3 * ((1 - 1) * θ.inheritance .hx * θ.inheritance .hy) *
          (Real.exp (-θ.length .rx) * Real.exp (-θ.length .ry))) =
      1 - 2 / 3 * Real.exp (-θ.length .cut) * (θ.inheritance .hx * Real.exp (-θ.length .hx) +
        θ.inheritance .hy * Real.exp (-θ.length .hy)) := by
    rw [show θ.inheritance .hy = 1 - θ.inheritance .hx by linarith]
    ring
  rw [key]
  nlinarith

/-! ### Set 1 of Table 1, with `γ = 0.3` -/

/-- **The parameters of set 1 of Table 1** (Solís-Lemus, Yang, Ané 2016, Table 1 and Fig. 2):
`t₁ = t₂ = 0.1`, `t₃ = 0`, `t₄ = 2.0`, `t₅ = 2.1`, with `γ = 0.3`. The pendant arcs, which do not
affect the concordance factors, have length `1`. -/
def slMetric : MetricData E₃ where
  length := fun
    | .cut => 1 / 10
    | .hx => 1 / 10
    | .hy => 0
    | .rx => 2
    | .ry => 21 / 10
    | _ => 1
  inheritance := fun
    | .hx => 7 / 10
    | .hy => 3 / 10
    | _ => 1

/-- The parameters of set 1 are valid. -/
theorem isMetric_slMetric : cycleNet.IsMetric slMetric := by
  refine isMetric_cycleNet (fun f h₁ h₂ => ?_) (fun f h₁ h₂ => ?_) (by norm_num [slMetric])
    (by norm_num [slMetric]) (by norm_num [slMetric]) (by norm_num [slMetric])
    (by norm_num [slMetric])
  · cases f <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | norm_num [slMetric]
  · cases f <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | rfl

/-- **The major tree's parent choice**: at the reticulation, the arc `hx` of inheritance `1 - γ`,
which is the larger one when `γ < 1/2`; the other choices are forced. Its displayed tree is the
species tree of Fig. 1 (center), obtained by removing the gene flow arrow. -/
def majorChoice : cycleNet.ParentChoice
  | ⟨.r, hv⟩ => absurd rfl hv
  | ⟨.x, _⟩ => ⟨.rx, rfl⟩
  | ⟨.y, _⟩ => ⟨.ry, rfl⟩
  | ⟨.h, _⟩ => ⟨.hx, rfl⟩
  | ⟨.u, _⟩ => ⟨.cut, rfl⟩
  | ⟨.a, _⟩ => ⟨.ua, rfl⟩
  | ⟨.b, _⟩ => ⟨.ub, rfl⟩
  | ⟨.c, _⟩ => ⟨.xc, rfl⟩
  | ⟨.d, _⟩ => ⟨.yd, rfl⟩

/-- At the reticulation the major tree keeps `hx`, of inheritance `7/10` under `slMetric`, against
`3/10` for the gene flow `hy`. -/
theorem majorChoice_h :
    (majorChoice ⟨.h, by decide⟩).val = .hx ∧
      slMetric.inheritance .hy < slMetric.inheritance (majorChoice ⟨.h, by decide⟩).val :=
  ⟨rfl, by norm_num [majorChoice, slMetric]⟩

/-- **The major tree displays the major quartet `AB|CD`** (Solís-Lemus, Yang, Ané 2016, Fig. 1,
center and right). -/
theorem displays_major : Displays (cycleNet.displayedSides majorChoice) abcd :=
  displays_displayedSides_of_inducedCutSplit isPhylogenetic_cycleNet majorChoice
    inducedCutSplit_abcd

/-- The concordance factor of `AB|CD` at the parameters of set 1 with `γ = 0.3`: with
`u = e^{-1/10}` and `w = e^{-(2 + 21/10)}`, `CF_AB|CD = 1 - 12/25 u - 49/150 u² + 7/50 u w`. -/
theorem cf_slMetric :
    nmscCF cycleNet slMetric 0 abcd =
      1 - 12 / 25 * Real.exp (-(1 / 10)) - 49 / 150 * Real.exp (-(1 / 10)) ^ 2 +
        7 / 50 * Real.exp (-(1 / 10)) * Real.exp (-(2 + 21 / 10)) := by
  rw [nmscCF_cycleNet_abcd isMetric_slMetric ⟨le_rfl, zero_le_one⟩]
  have hy : Real.exp (-slMetric.length .hy) = 1 := by
    change Real.exp (-0) = 1
    simp
  have hrxy : Real.exp (-slMetric.length .rx) * Real.exp (-slMetric.length .ry) =
      Real.exp (-(2 + 21 / 10)) := by
    change Real.exp (-2) * Real.exp (-(21 / 10)) = _
    rw [← Real.exp_add]
    ring_nf
  have hcut : slMetric.length .cut = 1 / 10 := rfl
  have hx : slMetric.length .hx = 1 / 10 := rfl
  have hγx : slMetric.inheritance .hx = 7 / 10 := rfl
  have hγy : slMetric.inheritance .hy = 3 / 10 := rfl
  rw [hy, hrxy, hcut, hx, hγx, hγy]
  ring

/-- **The numbers of Table 1, set 1, `γ = 0.3`** (Solís-Lemus, Yang, Ané 2016, Table 1, which
gives `0.300`): `0.29 < CF_AB|CD < 0.319`. The bounds use only `1 + x ≤ e^x`. -/
theorem cf_slMetric_bounds :
    29 / 100 < nmscCF cycleNet slMetric 0 abcd ∧ nmscCF cycleNet slMetric 0 abcd < 319 / 1000 := by
  rw [cf_slMetric]
  set u := Real.exp (-(1 / 10)) with hu
  set w := Real.exp (-(2 + 21 / 10)) with hw
  have hu₁ : 9 / 10 ≤ u := by
    have := Real.add_one_le_exp (-(1 / 10))
    linarith
  have hue : u * Real.exp (1 / 10) = 1 := by
    rw [hu, ← Real.exp_add]
    simp
  have hu₂ : u ≤ 10 / 11 := by
    have := Real.add_one_le_exp (1 / 10)
    nlinarith
  have hw₀ : 0 ≤ w := (Real.exp_pos _).le
  have hwe : w * Real.exp (2 + 21 / 10) = 1 := by
    rw [hw, ← Real.exp_add]
    simp
  have h₂ : 3 ≤ Real.exp 2 := by
    have := Real.add_one_le_exp 2
    linarith
  have h₂₁ : 31 / 10 ≤ Real.exp (21 / 10) := by
    have := Real.add_one_le_exp (21 / 10)
    linarith
  have h₄₁ : 9 ≤ Real.exp (2 + 21 / 10) := by
    rw [Real.exp_add]
    nlinarith
  have hw₁ : w ≤ 1 / 9 := by nlinarith
  have hu₀ : 0 ≤ u := by linarith
  have huw : u * w ≤ w := by nlinarith
  have huw₀ : 0 ≤ u * w := mul_nonneg hu₀ hw₀
  constructor
  · nlinarith
  · nlinarith

/-- `displayCF` of the gene tree distribution of the NMSC, through `unroot`, is `nmscCF`. -/
theorem displayCF_eq_nmscCF {V E X : Type*} [Fintype V] [Fintype E] [Fintype X] [DecidableEq X]
    (N : RootedNetwork V E X) (θ : MetricData E) (ρ : ℝ) (s : QuartetTree X) :
    displayCF (geneTreeDist N θ ρ) unroot s = nmscCF N θ ρ s :=
  rfl

/-- **An anomalous unrooted gene tree on four taxa under gene flow** (`solislemus2016:anomaly`;
Solís-Lemus, Yang, Ané 2016, pp. 4-5, Fig. 1, Table 1, set 1, `γ = 0.3`). The parameters are valid, the gene flow carries less
than half of the genes, and the major tree displays `AB|CD`, but under the network multispecies
coalescent with independent inheritance each minor quartet is strictly more frequent among the
gene trees than `AB|CD`. So the quartet of the major tree is not the most frequent quartet gene
tree. -/
theorem anomaly :
    cycleNet.IsMetric slMetric ∧ slMetric.inheritance .hy < 1 / 2 ∧
      Displays (cycleNet.displayedSides majorChoice) abcd ∧
      ∀ r ∈ abcd.alternatives, nmscCF cycleNet slMetric 0 abcd < nmscCF cycleNet slMetric 0 r := by
  refine ⟨isMetric_slMetric, by norm_num [slMetric], displays_major, fun r hr => ?_⟩
  rw [cf_alternatives isMetric_slMetric r hr]
  have := cf_slMetric_bounds.2
  linarith

/-- `anomaly`, for the quartet concordance factors `displayCF` of the gene tree distribution. -/
theorem anomaly_displayCF :
    cycleNet.IsMetric slMetric ∧ slMetric.inheritance .hy < 1 / 2 ∧
      Displays (cycleNet.displayedSides majorChoice) abcd ∧
      ∀ r ∈ abcd.alternatives, displayCF (geneTreeDist cycleNet slMetric 0) unroot abcd <
        displayCF (geneTreeDist cycleNet slMetric 0) unroot r := by
  simpa only [displayCF_eq_nmscCF] using anomaly

end External.SolisLemus2016
