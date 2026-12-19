module

public import Wastral.Score.Bridge
public import Wastral.Score.Defs
public import Wastral.Algorithm.Hardness

/-!
# wASTRAL (Zhang, Mirarab 2022b): the weights of the gene trees

C. Zhang, S. Mirarab, *Weighting by Gene Tree Uncertainty Improves Accuracy of Quartet-based Species
Trees*, Molecular Biology and Evolution 39(12) (2022) msac215,
[doi:10.1093/molbev/msac215](https://doi.org/10.1093/molbev/msac215), Material and Methods,
equations (1)-(5). Formalized in lean4-wastral (namespace `Wastral`), which this repository
requires; each statement below is proved from its theorem there.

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

/-- **With the unweighted weights, the score is ASTRAL's** (`wastral:disc:nphard`). For gene trees
with all the species, the score (1) of every species tree `S` with the unweighted weights (2) is
ASTRAL's objective: the sum, over the quartet trees that `S` displays, of the number of unrooted
gene trees that display them. `Wastral.score_unweighted_eq_astral`. -/
theorem score_unweighted {k : ℕ} (𝒢 : Fin k → Wastral.GeneTreeData X)
    (h𝒢 : ∀ i, (𝒢 i).leafSet = univ) (S : Finset (Finset X)) :
    Wastral.score Wastral.GeneTreeData.weightUnweighted 𝒢 S =
      Astral.score (fun i => unroot (𝒢 i).tree.clusters) S :=
  Wastral.score_unweighted_eq_astral 𝒢 h𝒢 S

end External.ZhangMirarab2022b
