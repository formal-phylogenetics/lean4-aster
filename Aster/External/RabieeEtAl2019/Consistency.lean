module

public import AstralMulti.Consistency
public import AstralMulti.DefaultMode

/-!
# ASTRAL-multi (Rabiee, Sayyari, Mirarab 2019): the results that ASTER restates

M. Rabiee, E. Sayyari, S. Mirarab, *Multi-allele species reconstruction using ASTRAL*, Molecular
Phylogenetics and Evolution 130 (2019) 286–296, Sections 2.2 and 2.4. Formalized in
lean4-astral-multi (namespace `AstralMulti`), which this repository requires; each statement below
is proved from its theorem there.

The species tree is a binary `Phylogenetics.SpeciesTree` on the species `S`; the individuals `R`
are sampled through a surjection `m : R → S`; the gene trees on the individuals are independent,
each with the law of the multispecies coalescent on the species tree with the individuals sampled
through `m` (`AstralMulti.IsMultiSample`). ASTRAL-multi runs ASTRAL's dynamic program over clusters
of individuals that contain all or none of the individuals of each species, and returns the
extended tree of a species tree (`AstralMulti.IsMultiOutput`, `AstralMulti.extend`).

* `multi_consistent` (`astral-multi:sec2.2:consistency`): with probability tending to `1` as the
  number of genes grows, ASTRAL-multi, run over any search space that respects the species and
  holds the bipartitions of the species tree, returns a tree, and every tree that it can return is
  the extended tree of the unrooted species tree;
* `multi_consistent_default` (`astral-multi:sec2.4:default-consistency`): the same with the search
  space of Section 2.4, built from the greedy consensus of the gene trees subsampled to one
  individual per species, for every choice of the subsamples and every rule for breaking ties.
-/

@[expose] public noncomputable section

namespace External.RabieeEtAl2019

open Finset Phylogenetics MeasureTheory Filter Topology
open scoped Classical

variable {S : Type*} [Fintype S] [DecidableEq S] {R : Type*} [Fintype R] [DecidableEq R]

/-- **ASTRAL-multi is statistically consistent** (`astral-multi:sec2.2:consistency`, Rabiee,
Sayyari, Mirarab 2019, Section 2.2: "the same argument used to prove ASTRAL statistically consistent
for the single individual datasets (Mirarab et al., 2014) can be used here to argue that ASTRAL is
statistically consistent"). Under the multispecies coalescent on a binary species tree `σ`, with
the individuals sampled through the surjection `m`, the probability of the following event tends to
`1` as the number `k` of genes grows: for every search space `𝒞` whose clusters contain all or none
of the individuals of each species, closed under complement and holding the lifted bipartitions of
the species tree, ASTRAL-multi on the first `k` gene trees returns a tree, and every tree that it
can return is the extended tree of the unrooted species tree. `AstralMulti.consistency`. -/
theorem multi_consistent {σ : SpeciesTree S} (hσ : σ.IsBinary) {m : R → S}
    (hm : Function.Surjective m) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset R)}
    (hG : AstralMulti.IsMultiSample σ m P G) :
    Tendsto (fun k => P {ω | ∀ 𝒞 : Finset (Finset R), (∀ A ∈ 𝒞, AstralMulti.IsSpeciesClosed m A) →
      (∀ A ∈ 𝒞, Aᶜ ∈ 𝒞) → (unroot σ.clusters).image (AstralMulti.lift m) ⊆ 𝒞 →
        (∃ U, AstralMulti.IsMultiOutput (AstralMulti.geneWeight (AstralMulti.allLeaves R k)
          (AstralMulti.geneTrees G k ω)) m 𝒞 U) ∧
        ∀ U, AstralMulti.IsMultiOutput (AstralMulti.geneWeight (AstralMulti.allLeaves R k)
          (AstralMulti.geneTrees G k ω)) m 𝒞 U →
            U = AstralMulti.extend m (unroot σ.clusters)}) atTop (𝓝 1) :=
  AstralMulti.consistency hσ hm hG

/-- **ASTRAL-multi is statistically consistent in its default mode**
(`astral-multi:sec2.4:default-consistency`, Rabiee, Sayyari, Mirarab 2019, Sections 2.2 and 2.4).
The search space is built as in Section 2.4, over `r ≥ 1` rounds with `n ≥ 1` singly-labeled trees
per gene and round: for gene `i` and round `j`, `C i j` is a greedy consensus of the trees that the
gene tree induces on the individuals `c i j t`, one of each species, renamed by `m`; the search
space `𝒞` holds the sides of the extended trees of all the `C i j` that contain all or none of the
individuals of each species, and possibly other such sets, closed under complement. Under the
multispecies coalescent on a binary species tree, the probability of the following event tends to
`1` as the number `k` of genes grows: for every such choice of individuals, consensus trees and
search space, ASTRAL-multi returns a tree, and every tree that it can return is the extended tree
of the unrooted species tree. `AstralMulti.consistency_default`. -/
theorem multi_consistent_default {σ : SpeciesTree S} (hσ : σ.IsBinary) {m : R → S}
    (hm : Function.Surjective m) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℕ → Ω → Finset (Finset R)}
    (hG : AstralMulti.IsMultiSample σ m P G) {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    Tendsto (fun k => P {ω | ∀ c : Fin k → Fin r → Fin n → S → R,
      (∀ i j t s, m (c i j t s) = s) → ∀ C : Fin k → Fin r → Finset (Finset S),
      (∀ i j, AstralMulti.IsGreedyConsensus
        (fun t => AstralMulti.subsample (c i j t) (AstralMulti.geneTrees G k ω i)) (C i j)) →
      ∀ 𝒞 : Finset (Finset R), (∀ A ∈ 𝒞, AstralMulti.IsSpeciesClosed m A) → (∀ A ∈ 𝒞, Aᶜ ∈ 𝒞) →
        AstralMulti.extendedSearchSpace m (Function.uncurry C ∘ finProdFinEquiv.symm) ⊆ 𝒞 →
        (∃ U, AstralMulti.IsMultiOutput (AstralMulti.geneWeight (AstralMulti.allLeaves R k)
          (AstralMulti.geneTrees G k ω)) m 𝒞 U) ∧
        ∀ U, AstralMulti.IsMultiOutput (AstralMulti.geneWeight (AstralMulti.allLeaves R k)
          (AstralMulti.geneTrees G k ω)) m 𝒞 U →
            U = AstralMulti.extend m (unroot σ.clusters)}) atTop (𝓝 1) :=
  AstralMulti.consistency_default hσ hm hG hr hn

end External.RabieeEtAl2019
