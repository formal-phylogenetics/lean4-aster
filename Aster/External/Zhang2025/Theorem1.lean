module

public import Caster.Consistency
public import Caster.MultiSite

/-!
# CASTER's Theorem 1, with the average over the multispecies coalescent

C. Zhang, R. Nielsen, S. Mirarab, *CASTER: Direct species tree inference from whole-genome
alignments*, Science 387 (2025) eadk9688, Theorem 1, and its supplementary material, Proposition 1,
Remark 2 and "Sampling multiple sites". Formalized in lean4-caster (namespace `Caster`), which this
repository requires; each statement below is written in lean4-caster's definitions and proved from
its theorem there.

**The model.** The species tree `σ` is a binary `Phylogenetics.SpeciesTree X`, with its branch
lengths in coalescent units. Each gene brings the sources of the multispecies coalescent
(`Phylogenetics.mscSourcesLaw`), which give its gene tree with coalescence times, and parameters
drawn from a law `ν` on a space `Ω'`: a rate field `ρ` and a scheme `s` (base frequencies `π`, a
rate matrix `Q`, and the weights `w` of the topology `ab|cd`, a function of the pattern at
`a, b, c, d`).
The length of an edge of the gene tree in substitution units is the integral of the rate along its
lineage (`Wastral.mscVariableGeneTree`). One site (CASTER-site), or two sites independently
(CASTER-pair), evolve on the gene tree from `π` with `Q`. The law of the data of one gene is
`Caster.siteGeneLaw σ ν ρ s` (or `Caster.pairGeneLaw`): the sources and the parameters, drawn from
`Phylogenetics.mscSourcesLaw X ⊗ ν`, and the pattern on the gene tree. The genes are independent and
identically distributed (`Measure.infinitePi`). For data `g`, gene `i` has the parameters
`(g i).1.2` and the pattern `(g i).2`; CASTER's score of a candidate tree `T` after `k` genes
(Eq. 1) is `∑ i ∈ range k, quartetSupport (fun q => Caster.quartetWeight (s (g i).1.2).w q (g i).2)
T`, the weights of the gene's pattern summed over the quartet trees of `T`.

**The rates** (`Caster.IsRateLaw ν ρ`). A rate field `ρ : Wastral.MSCRateField X` gives `ρ D h`,
the rate (substitutions per coalescent unit) on the branch of the species tree above its node with
cluster `D`, at the height `h`. Under `ν` the rates are positive, locally integrable along each
branch and measurable in the draw. So the rates can vary across genes, with any law of the rate
field, across the branches of the species tree, and along each branch in time; at a given height,
the lineages of the gene tree in one branch of the species tree share its rate. Remark 2 asks for
uniformly bounded rates; no bound is needed. Remark 2 draws the parameters of each gene
independently; read with one law for all genes, as here, the genes are identically distributed,
which the law of large numbers of the proof of Theorem 1 needs.

**The schemes.** `Caster.IsSiteSchemeLaw s`: the scheme of every gene is a CASTER-site scheme
(`Caster.SiteScheme.IsCaster`): JC69 with the weights of Fig. 1C (`Caster.jcWeight`), or F84 with
positive frequencies, `κ ≥ 0` and the weights of eq. S31 and S9 (`Caster.f84Weight`), its
frequencies, rate matrix and weights measurable in the draw. The frequencies and `κ` may vary
across genes. `Caster.IsPairSchemeLaw s`: the scheme of every gene is LM1, LM2 or LM3 with
admissible parameters and the weights of fig. S2 (`Caster.PairScheme.IsCaster`).

* `caster_prop1_site`, `caster_prop1_pair` (`caster:prop1`): on a four-taxon species tree `ab|cd`
  with a positive internal branch, for one gene, the expected weight of `ab|cd`, averaged over the
  coalescent, exceeds those of `ac|bd` and `ad|bc`, which are equal;
* `caster_theorem1_site`, `caster_theorem1_pair` (`caster:thm1`): the probability that the
  unrooted species tree is the only binary tree of largest score tends to one as the number of
  genes grows;
* `caster_multiSite_consistent` (`caster:supp:multi-site`): the same for CASTER-site with a random
  number of sites per gene, all evolving on the gene tree.
-/

@[expose] public noncomputable section

namespace External.Zhang2025

open Finset MeasureTheory Filter Topology Phylogenetics Wastral
open scoped ENNReal

/-! ### Proposition 1 -/

/-- **Proposition 1, for single sites** (`caster:prop1`, eq. S16). Let `S` be a four-taxon species
tree on `a, b, c, d = 0, 1, 2, 3` with topology `ab|cd` (the caterpillar `(((a, b), c), d)` or the
balanced tree `((a, b), (c, d))`, branch lengths in coalescent units, `S.IsValid`) and a positive
internal branch, `0 < S.f`. Let a gene have a CASTER-site scheme `s` and a rate field `ρ` whose
rates are positive and locally integrable on each branch (`Caster.IsQuartetRate`). Over the
coalescent (the sources `ω` drawn from `Wastral.sourcesLaw`, the gene tree `S.geneTree ω`, with
its lengths in substitution units `S.suGeneTree ρ`), the expected weight of `ab|cd`
(`Caster.siteGivenTree`: the expected weight of a site on the gene tree) is larger than that of
`ac|bd`, which equals that of `ad|bc`. `Caster.prop1_site`. -/
theorem caster_prop1_site {S : QuartetSpeciesTree} (hS : S.IsValid) (hf : 0 < S.f)
    {s : Caster.SiteScheme} (hs : s.IsCaster) {ρ : RateField} (hρ : Caster.IsQuartetRate ρ) :
    ∫ ω, Caster.siteGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (Caster.toACBD s.w) ∂sourcesLaw <
        ∫ ω, Caster.siteGivenTree (S.suGeneTree ρ (S.geneTree ω)) s s.w ∂sourcesLaw ∧
      ∫ ω, Caster.siteGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (Caster.toACBD s.w)
          ∂sourcesLaw =
        ∫ ω, Caster.siteGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (Caster.toADBC s.w)
          ∂sourcesLaw :=
  Caster.prop1_site hS hf hs hρ

/-- **Proposition 1, for pairs of sites** (`caster:prop1`, eq. S16). The same as
`caster_prop1_site` for a gene with an LM scheme `s` (LM1, LM2 or LM3 with the weights of fig. S2)
and two sites evolving independently on its gene tree (`Caster.pairGivenTree`).
`Caster.prop1_pair`. -/
theorem caster_prop1_pair {S : QuartetSpeciesTree} (hS : S.IsValid) (hf : 0 < S.f)
    {s : Caster.PairScheme} (hs : s.IsCaster) {ρ : RateField} (hρ : Caster.IsQuartetRate ρ) :
    ∫ ω, Caster.pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (Caster.toACBD s.w) ∂sourcesLaw <
        ∫ ω, Caster.pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s s.w ∂sourcesLaw ∧
      ∫ ω, Caster.pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (Caster.toACBD s.w)
          ∂sourcesLaw =
        ∫ ω, Caster.pairGivenTree (S.suGeneTree ρ (S.geneTree ω)) s (Caster.toADBC s.w)
          ∂sourcesLaw :=
  Caster.prop1_pair hS hf hs hρ

/-! ### Theorem 1 -/

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Theorem 1, CASTER-site** (`caster:thm1`). Let `σ` be a binary species tree, and let the
genes be independent and identically distributed: each with its gene tree from the multispecies
coalescent on `σ`, its parameters drawn from `ν` (a rate field `ρ` and a CASTER-site scheme `s`,
under the conditions of Remark 2: `Caster.IsRateLaw`, `Caster.IsSiteSchemeLaw`), and one site.
Then the probability that the unrooted species tree `unroot σ.clusters` has a larger score than
every other binary tree tends to one as the number `k` of genes grows: maximizing `W(S, M)` is a
statistically consistent estimator of the topology of the species tree. `Caster.theorem1_site`. -/
theorem caster_theorem1_site {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*}
    [MeasurableSpace Ω'] {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → Caster.SiteScheme}
    (hρ : Caster.IsRateLaw ν ρ) (hs : Caster.IsSiteSchemeLaw s) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => Caster.siteGeneLaw σ ν ρ s)
        {g | ∀ T, IsBinaryTree T → T ≠ unroot σ.clusters →
          ∑ i ∈ range k, quartetSupport (fun q => Caster.quartetWeight (s (g i).1.2).w q (g i).2)
              T <
            ∑ i ∈ range k, quartetSupport
              (fun q => Caster.quartetWeight (s (g i).1.2).w q (g i).2) (unroot σ.clusters)})
      atTop (𝓝 1) :=
  Caster.theorem1_site hσ hρ hs

/-- **Theorem 1, CASTER-pair** (`caster:thm1`). The same as `caster_theorem1_site` for genes with
an LM scheme (`Caster.IsPairSchemeLaw`: LM1, LM2 or LM3 with the weights of fig. S2) and a pair of
sites, evolving independently on the gene tree with the gene's rate field and rate matrix.
`Caster.theorem1_pair`. -/
theorem caster_theorem1_pair {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*}
    [MeasurableSpace Ω'] {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → Caster.PairScheme}
    (hρ : Caster.IsRateLaw ν ρ) (hs : Caster.IsPairSchemeLaw s) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => Caster.pairGeneLaw σ ν ρ s)
        {g | ∀ T, IsBinaryTree T → T ≠ unroot σ.clusters →
          ∑ i ∈ range k, quartetSupport (fun q => Caster.quartetWeight (s (g i).1.2).w q (g i).2)
              T <
            ∑ i ∈ range k, quartetSupport
              (fun q => Caster.quartetWeight (s (g i).1.2).w q (g i).2) (unroot σ.clusters)})
      atTop (𝓝 1) :=
  Caster.theorem1_pair hσ hρ hs

/-- **Several sites per gene** (`caster:supp:multi-site`). With the model of
`caster_theorem1_site`, let each gene carry a number of sites drawn from a law `lawM` on `ℕ`,
independently of its gene tree and parameters, with a finite mean and a positive probability of
at least one site; given the gene tree, the sites evolve on it independently, with the gene's rate
field and scheme (`Caster.multiSiteGeneLaw`: gene `i` has the list `(g i).2` of its site
patterns). With CASTER's score summed over the genes and their sites, the probability that the
unrooted species tree has a larger score than every other binary tree tends to one.
`Caster.theorem_multiSite`. -/
theorem caster_multiSite_consistent {σ : SpeciesTree X} (hσ : σ.IsBinary) {Ω' : Type*}
    [MeasurableSpace Ω'] {ν : Measure Ω'} {ρ : Ω' → MSCRateField X} {s : Ω' → Caster.SiteScheme}
    (hρ : Caster.IsRateLaw ν ρ) (hs : Caster.IsSiteSchemeLaw s) {lawM : Measure ℕ}
    [IsProbabilityMeasure lawM] (hmean : ∑' m, lawM {m} * m < ∞) (hpos : lawM {0}ᶜ ≠ 0) :
    Tendsto (fun k => Measure.infinitePi (fun _ : ℕ => Caster.multiSiteGeneLaw σ ν ρ s lawM)
        {g | ∀ T, IsBinaryTree T → T ≠ unroot σ.clusters →
          ∑ i ∈ range k, ((g i).2.map fun x =>
              quartetSupport (fun q => Caster.quartetWeight (s (g i).1.2).w q x) T).sum <
            ∑ i ∈ range k, ((g i).2.map fun x =>
              quartetSupport (fun q => Caster.quartetWeight (s (g i).1.2).w q x)
                (unroot σ.clusters)).sum})
      atTop (𝓝 1) :=
  Caster.theorem_multiSite hσ hρ hs hmean hpos

end External.Zhang2025
