module

public import Wastral.Algorithm.Cost
public import Wastral.Algorithm.DAC

/-!
# wASTRAL (Zhang, Mirarab 2022b): the search, its output and its running time

C. Zhang, S. Mirarab, *Weighting by Gene Tree Uncertainty Improves Accuracy of Quartet-based Species
Trees*, Molecular Biology and Evolution 39(12) (2022) msac215,
[doi:10.1093/molbev/msac215](https://doi.org/10.1093/molbev/msac215), Material and Methods,
"Optimization Algorithm", "Placement Algorithm", "Dynamic Programming", "DAC Algorithm", and the
Supplementary Algorithms S1-S3. Formalized in lean4-wastral (namespace `Wastral`), which this
repository requires; each statement below is proved from its theorem there.

The search is the one that ASTER adopts for all its tools. Algorithm S1, `Place`
(`Wastral.placeSpecies`), places a new species on a rooted binary tree; Algorithm S2,
`NaivePlacement` (`Wastral.naivePlacement`), runs `r` rounds of sequential placement in shuffled
orders and a final dynamic program over the tripartitions of their trees; Algorithm S3,
`TwoStepPlacement` (`Wastral.twoStepPlacement`), is its divide-and-conquer version. Each returns
its tree and its running time, counted in operations. The algorithms compute the hybrid weights
(5) of the gene trees; the other weightings are hybrid weights of modified gene trees
(`External.ZhangMirarab2022b.hybrid_special`). Condition (6) (`Wastral.GeneCondition6`) says that
the total weight of each quartet tree of the species tree `S*` exceeds those of both alternatives.

* `thm3` (`wastral:thm:3`): `Place` returns a placement of the new species of largest score;
* `thm4` (`wastral:thm:4`): under (6), Algorithm S2 returns `S*`; `thm4_weighting`, the same for
  each weighting computed as hybrid weights of modified gene trees;
* `prop4` (`wastral:prop:4`): Algorithm S2 takes `O(r k H n² log n)` operations;
* `thm5` (`wastral:thm:5`): under (6), Algorithm S3 takes `O(n^{1.5+ε} k H)` operations with
  probability at least `1 - δ`;
* `thm6` (`wastral:thm:6`): under (6), Algorithm S3 returns `S*` when every subsample has at least
  four species.
-/

@[expose] public noncomputable section

namespace External.ZhangMirarab2022b

open Finset Phylogenetics
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Theorem 3** (`wastral:thm:3`). Let `R` be a rooted binary tree on the species `L_S`, `i ∉ L_S`
a new species, and the gene trees have distinct leaf labels, every species of `L_S ∪ {i}` being a
leaf of some gene tree. Then the tree that `Place` (Algorithm S1) returns is a placement of `i` onto
`R`, namely `R` with `i` placed above the node that `Place` returns, and its score (1) on
`L_S ∪ {i}` (hybrid weights) is the largest among all the placements of `i` onto `R`.
`Wastral.placeSpecies_optimal`. -/
theorem thm3 {k : ℕ} {𝒢 : Fin k → Wastral.GeneTreeData X} {R : Finset (Finset X)} {LS : Finset X}
    {i : X} (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hR : IsBinaryClusterTree univ LS R)
    (hi : i ∉ LS) (hcov : ∀ j ∈ LS ∪ {i}, ∃ g, j ∈ (𝒢 g).leafSet) :
    (Wastral.placeSpecies 𝒢 R LS i).tree ∈ PhyloAstral.placements R i ∧
      (Wastral.placeSpecies 𝒢 R LS i).tree =
        PhyloAstral.place R (Wastral.placeSpecies 𝒢 R LS i).node i ∧
      ∀ P ∈ PhyloAstral.placements R i, Wastral.treeScore 𝒢 (LS ∪ {i}) P ≤
        Wastral.treeScore 𝒢 (LS ∪ {i}) (Wastral.placeSpecies 𝒢 R LS i).tree :=
  Wastral.placeSpecies_optimal hG hR hi hcov

/-- **Theorem 4** (`wastral:thm:4`). If a binary tree `S*` on the species, at least four of them,
satisfies condition (6) for the hybrid weights of gene trees with distinct leaf labels, then for
every number `r ≥ 1` of rounds and all shuffles of the species, Algorithm S2 returns `S*`.
`Wastral.naivePlacement_eq`. -/
theorem thm4 {k : ℕ} {𝒢 : Fin k → Wastral.GeneTreeData X} (hG : ∀ g, (𝒢 g).tree.leaves.Nodup)
    {Sstar : Finset (Finset X)} (hS : IsBinaryTree Sstar)
    (h6 : Wastral.GeneCondition6 Wastral.GeneTreeData.weightHybrid 𝒢 Sstar)
    (hX : 4 ≤ Fintype.card X) {r : ℕ} (hr : 0 < r) (π : Fin r → List X)
    (hπ : ∀ i, (π i).Nodup ∧ (π i).toFinset = univ) :
    unroot (Wastral.naivePlacement 𝒢 univ r π).1 = Sstar :=
  Wastral.naivePlacement_eq hG hS h6 hX hr π hπ

/-- **Theorem 4, for each weighting** (`wastral:thm:4`, with `wastral:hybrid:special`). Let the
weighting `w` be computed by the algorithm as the hybrid weights of the gene trees `φ G`, which
have the trees of the `G`. If a binary tree `S*` on at least four species satisfies condition (6)
for `w` on gene trees with distinct leaf labels, then Algorithm S2 on the gene trees `φ G` returns
`S*`, for every number `r ≥ 1` of rounds and all shuffles.
`Wastral.naivePlacement_eq_of_weighting`. -/
theorem thm4_weighting (w : Wastral.GeneTreeData X → QuartetTree X → ℝ)
    (φ : Wastral.GeneTreeData X → Wastral.GeneTreeData X)
    (hφ : ∀ G, (φ G).weightHybrid = w G ∧ (φ G).tree = G.tree) {k : ℕ}
    {𝒢 : Fin k → Wastral.GeneTreeData X} (hG : ∀ g, (𝒢 g).tree.leaves.Nodup)
    {Sstar : Finset (Finset X)} (hS : IsBinaryTree Sstar) (h6 : Wastral.GeneCondition6 w 𝒢 Sstar)
    (hX : 4 ≤ Fintype.card X) {r : ℕ} (hr : 0 < r) (π : Fin r → List X)
    (hπ : ∀ i, (π i).Nodup ∧ (π i).toFinset = univ) :
    unroot (Wastral.naivePlacement (fun g => φ (𝒢 g)) univ r π).1 = Sstar :=
  Wastral.naivePlacement_eq_of_weighting w φ hφ hG hS h6 hX hr π hπ

/-- **Proposition 4** (`wastral:prop:4`). On the species `T`, each of them a leaf of some gene
tree, Algorithm S2 with `r` rounds takes at most
`r |T|² (log |T| + 1) (11 Σ_G (H_G + 1) + 16)` operations, where `H_G` is the height of the gene
tree `G`: `O(r k H n² log n)` for `k` gene trees of height at most `H` on `n` species.
`Wastral.naivePlacement_cost_le`. -/
theorem prop4 {k : ℕ} (𝒢 : Fin k → Wastral.GeneTreeData X) {T : Finset X}
    (hcov : ∀ j ∈ T, ∃ g, j ∈ (𝒢 g).leafSet) (r : ℕ) (π : Fin r → List X)
    (hπ : ∀ i, (π i).Nodup ∧ (π i).toFinset = T) :
    ((Wastral.naivePlacement 𝒢 T r π).2 : ℝ) ≤
      r * T.card ^ 2 * (Real.log T.card + 1) *
        (11 * ∑ g, ((Wastral.treeHeight (𝒢 g).tree : ℝ) + 1) + 16) :=
  Wastral.naivePlacement_cost_le 𝒢 hcov r π hπ

/-- **Theorem 5** (`wastral:thm:5`). When condition (6) holds, Algorithm S3 takes
`O(n^{1.5+ε} k H)` operations with arbitrarily high probability: for all `ε > 0`, `δ > 0` and
numbers `r` of rounds, there are `C` and `N` such that for every instance on `n ≥ N` species
satisfying (6) for the hybrid weights (gene trees with distinct leaf labels, `S*` binary), with
probability at least `1 - δ` over the subsamples, the running time is at most
`C r n^{1.5+ε} Σ_G (H_G + 1)` for all shuffles. `Wastral.twoStepPlacement_cost`. -/
theorem thm5 {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (r : ℕ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ (k : ℕ) (𝒢 : Fin k → Wastral.GeneTreeData (Fin n))
      (Sstar : Finset (Finset (Fin n))), (∀ g, (𝒢 g).tree.leaves.Nodup) → IsBinaryTree Sstar →
        Wastral.GeneCondition6 Wastral.GeneTreeData.weightHybrid 𝒢 Sstar →
        1 - δ ≤ Wastral.roundsProb n r (fun Ti => ∀ π : Fin r → ℕ → List (Fin n),
          (∀ i j, (π i j).Nodup ∧ (π i j).toFinset = Ti i) →
          ((Wastral.twoStepPlacement 𝒢 univ r Ti π).2 : ℝ) ≤
            C * r * (n : ℝ) ^ ((3 : ℝ) / 2 + ε) *
              ∑ g, ((Wastral.treeHeight (𝒢 g).tree : ℝ) + 1)) :=
  Wastral.twoStepPlacement_cost hε hδ r

/-- **Theorem 6** (`wastral:thm:6`). If a binary tree `S*` on the species satisfies condition (6)
for the hybrid weights of gene trees with distinct leaf labels, then for every number `r ≥ 1` of
rounds, all subsamples `T_i` with at least four species each and all shuffles, Algorithm S3 returns
`S*`. `Wastral.twoStepPlacement_eq`. -/
theorem thm6 {k : ℕ} {𝒢 : Fin k → Wastral.GeneTreeData X} {Sstar : Finset (Finset X)}
    (hG : ∀ g, (𝒢 g).tree.leaves.Nodup) (hS : IsBinaryTree Sstar)
    (h6 : Wastral.GeneCondition6 Wastral.GeneTreeData.weightHybrid 𝒢 Sstar) {r : ℕ} (hr : 0 < r)
    (Ti : Fin r → Finset X) (hTi : ∀ i, 4 ≤ (Ti i).card) (π : Fin r → ℕ → List X)
    (hπ : ∀ i j, (π i j).Nodup ∧ (π i j).toFinset = Ti i) :
    unroot (Wastral.twoStepPlacement 𝒢 univ r Ti π).1 = Sstar :=
  Wastral.twoStepPlacement_eq hG hS h6 hr Ti hTi π hπ

end External.ZhangMirarab2022b
