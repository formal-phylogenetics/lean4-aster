module

public import Wastral.Score.Bridge
public import Wastral.Score.Defs
public import Astral.Approach.MQSST

/-!
# wASTRAL (Zhang, Mirarab 2022b): the weights of the gene trees

C. Zhang, S. Mirarab, *Weighting by Gene Tree Uncertainty Improves Accuracy of Quartet-based Species
Trees*, Molecular Biology and Evolution 39(12) (2022) msac215,
[doi:10.1093/molbev/msac215](https://doi.org/10.1093/molbev/msac215), Material and Methods,
equations (1)-(5). Formalized in lean4-wastral (namespace `Wastral`), which this repository
requires; each statement below is proved from its theorem there, but `score_unweighted`, proved by
the argument of `Wastral.score_unweighted_eq_astral`, whose module is not imported (it also restates
lean4-astral's NP-hardness under a name that lean4-astral-iii declares).

A gene tree of wASTRAL's input (`Wastral.GeneTreeData`) is a binary tree with a length and a support
on each branch. The weight of a quartet tree in it is `weightUnweighted` (equation (2), ASTRAL's
count), `weightSupport` ((3), wASTRAL-s), `weightLength` ((4), wASTRAL-bl) or `weightHybrid` ((5),
wASTRAL-h, the default), and the score (1) of a species tree `S` is `Wastral.score w 𝒢 S`, the sum
over the gene trees `G` and the quartet trees `q` that `S` displays of `w_G(q)`.

* `hybrid_special` (`wastral:hybrid:special`): the hybrid weight of a gene tree with all lengths `0`
  is its support weight, with all supports `1` its length weight, and with both its unweighted
  weight;
* `score_unweighted` (`wastral:disc:nphard`): with the unweighted weights, on gene trees with all
  the species, the score (1) is ASTRAL's.
-/

@[expose] public noncomputable section

namespace External.ZhangMirarab2022b

open Finset Phylogenetics
open scoped Classical

variable {X : Type*} [DecidableEq X]

/-- **The weightings as cases of the hybrid weighting** (`wastral:hybrid:special`). For every gene
tree `G`, the hybrid weight (5) of `G` with all branch lengths set to `0` is the support weight (3)
of `G`; with all supports set to `1` it is the length weight (4); with both it is the unweighted
weight (2). `Wastral.GeneTreeData.weightHybrid_withLengthZero`,
`Wastral.GeneTreeData.weightHybrid_withSupportOne`,
`Wastral.GeneTreeData.weightHybrid_withLengthZero_withSupportOne`. -/
theorem hybrid_special (G : Wastral.GeneTreeData X) :
    G.withLengthZero.weightHybrid = G.weightSupport ∧
      G.withSupportOne.weightHybrid = G.weightLength ∧
      G.withLengthZero.withSupportOne.weightHybrid = G.weightUnweighted :=
  ⟨G.weightHybrid_withLengthZero, G.weightHybrid_withSupportOne,
    G.weightHybrid_withLengthZero_withSupportOne⟩

variable [Fintype X]

/-- On a gene tree with all the species, the unweighted weight of a quartet tree is `1` exactly
when the unrooted gene tree displays it. The argument of lean4-wastral's
`Wastral.GeneTreeData.weightUnweighted_eq_ite`, whose module also restates lean4-astral's
NP-hardness under a name that lean4-astral-iii uses as well, and is not imported here. -/
private theorem weightUnweighted_eq_ite (G : Wastral.GeneTreeData X)
    (hG : G.leafSet = univ) (s : QuartetTree X) :
    G.weightUnweighted s = if Phylogenetics.Displays (unroot G.tree.clusters) s then 1 else 0 := by
  have key : G.Displays s ↔ Phylogenetics.Displays (unroot G.tree.clusters) s := by
    have hne : ∀ C : Finset X, C ∩ s.taxa ∈ s.val → C ≠ univ := by
      rintro C hC rfl
      have h4 := s.card_taxa
      have h2 := s.card_of_mem hC
      rw [univ_inter] at h2
      omega
    constructor
    · rintro ⟨-, C, hC, hCs⟩
      exact ⟨C, mem_unroot.2 (Or.inl ⟨hC, hne C hCs⟩), hCs⟩
    · rintro ⟨A, hA, hAs⟩
      refine ⟨by rw [hG]; exact subset_univ _, ?_⟩
      rcases mem_unroot.1 hA with ⟨hA, -⟩ | ⟨hC, -⟩
      · exact ⟨A, hA, hAs⟩
      · refine ⟨Aᶜ, hC, ?_⟩
        have h := s.sdiff_mem hAs
        have e : s.taxa \ (A ∩ s.taxa) = Aᶜ ∩ s.taxa := by
          ext x
          simp only [mem_sdiff, mem_inter, mem_compl]
          tauto
        rwa [e] at h
  unfold Wastral.GeneTreeData.weightUnweighted Wastral.GeneTreeData.delta
  simp only [key]

/-- **With the unweighted weights, the score is ASTRAL's** (`wastral:disc:nphard`). For gene trees
with all the species, the score (1) of every species tree `S` with the unweighted weights (2) is
ASTRAL's objective: the sum, over the quartet trees that `S` displays, of the number of unrooted
gene trees that display them. By the argument of lean4-wastral's
`Wastral.score_unweighted_eq_astral`. -/
theorem score_unweighted {k : ℕ} (𝒢 : Fin k → Wastral.GeneTreeData X)
    (h𝒢 : ∀ i, (𝒢 i).leafSet = univ) (S : Finset (Finset X)) :
    Wastral.score Wastral.GeneTreeData.weightUnweighted 𝒢 S =
      Astral.score (fun i => unroot (𝒢 i).tree.clusters) S := by
  unfold Wastral.score Astral.score Astral.geneWeight quartetSupport
  rw [Finset.sum_comm]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : Phylogenetics.Displays S s
  · simp only [hs, ite_true, weightUnweighted_eq_ite _ (h𝒢 _), quartetCount, id]
    rw [Finset.sum_boole]
  · simp [hs]

end External.ZhangMirarab2022b
