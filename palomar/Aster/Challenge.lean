module

public import Mathlib

/-! # ASTER (Zhang, Nielsen, Mirarab 2025): the statements of record

C. Zhang, R. Nielsen, S. Mirarab, *ASTER: A Package for Large-Scale Phylogenomic
Reconstructions*, Molecular Biology and Evolution 42(8) (2025) msaf172,
<https://doi.org/10.1093/molbev/msaf172>.

The paper's main results, with `sorry` proofs, in Mathlib's vocabulary, in the namespace
`AsterChallenge`. This module imports only Lean and Mathlib.

## The definitions

* Species form a finite type `X`. A rooted tree is the set of its clusters; a *hierarchy* contains
  all the species and every singleton, and any two of its clusters are nested or disjoint. An
  unrooted tree is the set of the sides of its splits (`unroot`); it is *binary* when it has a
  rooting in which every cluster of two species or more has two children.
* A quartet tree `ab|cd` is the pair `{{a, b}, {c, d}}`; a tree *displays* it when one of its sides
  meets `{a, b, c, d}` in a cherry. Each ASTER tool weights the quartet trees (`w`), and scores a
  tree by the total weight of the quartet trees it displays (`quartetSupport`); ASTRAL's weight is
  the number of gene trees that display the quartet tree (`geneWeight`).
* `Dominates w S`: each quartet tree of `S` outweighs both alternatives on its four species.
  `IsQuartetConsistent P W S`: random weights after `k` units of data (genes, sites) such that each
  quartet tree of `S` outweighs each alternative with probability tending to one.
* The search: `place` puts a species on the edge above a cluster of a rooted tree; `IsGreedyTree`
  is greedy sequential placement (each species where the score `subScore` of the new tree is
  largest); `nni` exchanges two subtrees across an internal edge, and `IsNNIImprovement` chains
  moves that raise the score; `tripartitions T` are the partitions of the species at the nodes of
  `T`; `tripValue` is the dynamic program over rooted trees whose nodes have their tripartitions in
  a table, and `IsTripTraceback` its backtracking under any rule for breaking ties; an
  `IsAsterOutput` is the result of the dynamic program over the tripartitions of `r ≥ 1` initial
  trees, each built by placement and improved by moves.

## The theorems

* `card_quartets`: there are `C(n, 4)` quartets; `existsUnique_displays`: a binary tree displays
  one quartet tree on each of them.
* `quartetSupport_lt_of_dominates`: a binary tree whose quartet trees dominate has a larger score
  than every other binary tree.
* `tendsto_optimal`: a score consistent for each quartet and summed over all quartets gives a
  statistically consistent estimator: with probability tending to one the species tree is the only
  binary tree of largest score. `isQuartetConsistent_of_iid`: weights summed over independent,
  identically distributed units, under which each quartet tree of `S` has a larger expected weight
  than its alternatives, are consistent for each quartet.
* `aster_search`: the output of a run of the search is a binary tree drawing its tripartitions
  from the run's initial trees, optimal among such trees, and at least as good as each initial tree;
  `exists_isInitialTree`: an initial tree is built from any given order of the species;
  `exists_aster_run`: the search runs for any number of initial trees;
  `eq_of_dominates_of_initial`: it returns a dominant tree when one of its initial trees is that
  tree.

Compared theorem: `score_self`: on `k` copies of one binary gene tree, that tree has score
`k · C(n, 4)`.
-/

@[expose] public noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace AsterChallenge

open Finset MeasureTheory Filter Topology
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {Ω : Type*} [MeasurableSpace Ω]

/-- A hierarchy of clusters on `X`: a rooted tree on `X` given by its clusters. It contains `X` and
every singleton, its clusters are nonempty, and any two of them are nested or disjoint. -/
def IsHierarchy (H : Finset (Finset X)) : Prop :=
  univ ∈ H ∧ (∀ x : X, {x} ∈ H) ∧ (∀ A ∈ H, A.Nonempty) ∧
    ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- The children of a cluster `A` in a family `H` of clusters: the maximal members of `H`
strictly contained in `A`. -/
def childClusters (H : Finset (Finset X)) (A : Finset X) : Finset (Finset X) :=
  H.filter fun B => B ⊂ A ∧ ∀ C ∈ H, B ⊂ C → ¬ C ⊂ A

/-- The unrooted tree of a rooted tree (or of a rooted forest) `G`: the sides of the splits
induced by its non-root clusters. -/
def unroot {L : Type*} [Fintype L] [DecidableEq L] (G : Finset (Finset L)) : Finset (Finset L) :=
  G.erase univ ∪ (G.erase univ).image compl

/-- A binary unrooted tree: it has a binary rooting, in which every cluster with at least two taxa
has exactly two children. -/
def IsBinaryTree (T : Finset (Finset X)) : Prop :=
  ∃ H : Finset (Finset X), IsHierarchy H ∧ unroot H = T ∧
    ∀ A ∈ H, 2 ≤ A.card → (childClusters H A).card = 2

/-- A resolved quartet tree `ab|cd`: the unordered pair of its cherries `{a,b}`, `{c,d}`. -/
def IsQuartetTree (s : Finset (Finset X)) : Prop :=
  s.card = 2 ∧ (∀ B ∈ s, B.card = 2) ∧ ∀ B ∈ s, ∀ C ∈ s, B ≠ C → Disjoint B C

/-- The resolved quartet trees on `X`. -/
abbrev QuartetTree (X : Type*) [DecidableEq X] := {s : Finset (Finset X) // IsQuartetTree s}

instance : Fintype (QuartetTree X) := Fintype.ofFinite _

/-- The four taxa of a quartet tree. -/
def QuartetTree.taxa (s : QuartetTree X) : Finset X := s.val.sup id

/-- The quartet trees on the same four taxa as `s`, other than `s`: the two alternatives. -/
def QuartetTree.alternatives (s : QuartetTree X) : Finset (QuartetTree X) :=
  univ.filter fun r => r.taxa = s.taxa ∧ r ≠ s

/-- The tree (given by the sides of its splits) displays the quartet tree `ab|cd`: some split
restricts to `ab|cd`. An unresolved quartet on `T` is one with no displayed quartet tree. -/
def Displays (T : Finset (Finset X)) (s : QuartetTree X) : Prop := ∃ A ∈ T, A ∩ s.taxa ∈ s.val

/-- The Maximum Quartet Support objective, or weighted quartet score of `T`: the sum, over the quartet
trees that `T` displays, of the weight `w`. -/
def quartetSupport (w : QuartetTree X → ℝ) (T : Finset (Finset X)) : ℝ :=
  ∑ s, if Displays T s then w s else 0

/-- An optimal solution of Weighted Quartet Consensus for the weights `c`: a binary tree of largest
quartet support. -/
def IsWQCOptimal (c : QuartetTree X → ℝ) (B : Finset (Finset X)) : Prop :=
  IsBinaryTree B ∧ ∀ T, IsBinaryTree T → quartetSupport c T ≤ quartetSupport c B

/-- `w(q, 𝒯)`: the number of trees of the list `𝒯` that display the quartet tree `q`. -/
def geneWeight {k : ℕ} (𝒯 : Fin k → Finset (Finset X)) (q : QuartetTree X) : ℝ :=
  ((univ.filter fun i => Displays (𝒯 i) q).card : ℝ)

/-- A vertex of degree at least three of the tree `T`: the partition of the taxa according to the
components of the tree with the vertex deleted. -/
structure IsVertexPartition (T P : Finset (Finset X)) : Prop where
  mem : ∀ B ∈ P, B ∈ T
  pairwiseDisjoint : ∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C
  cover : P.sup id = univ
  three_le : 3 ≤ P.card
  edge_in_block : ∀ C ∈ T, (∃ B ∈ P, C ⊆ B) ∨ ∃ B ∈ P, Cᶜ ⊆ B

/-- `s` is the quartet tree `ab|cd` with `a ∈ A`, `b ∈ B` and `c, d ∈ C`. -/
def IsSplitBy (A B C : Finset X) (s : QuartetTree X) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ({a, b} : Finset X) ∈ s.val ∧ s.taxa \ {a, b} ⊆ C

/-- The quartet tree `s` is associated to the tripartition `(A|B|C)` (Mirarab et al. 2014, Section 2): one
cherry has its taxa in two of the parts, and the other cherry lies in the third part. -/
def IsAnchoredAt (A B C : Finset X) (s : QuartetTree X) : Prop :=
  IsSplitBy A B C s ∨ IsSplitBy B C A s ∨ IsSplitBy C A B s

/-- The weight `W(A|B|C)` of a tripartition (Mirarab et al. 2014, Section 2): the total weight of the quartet
trees associated to it. -/
def tripartitionWeight (w : QuartetTree X → ℝ) (A B C : Finset X) : ℝ :=
  ∑ s, if IsAnchoredAt A B C s then w s else 0

/-- Every quartet tree of `S` has a larger weight than both alternatives on its four species: the
condition under which `S` is the unique optimum (Zhang and Mirarab 2022b, condition (6) of
Theorem 4). -/
def Dominates (w : QuartetTree X → ℝ) (S : Finset (Finset X)) : Prop :=
  ∀ s, Displays S s → ∀ r ∈ s.alternatives, w r < w s

/-- **A score statistically consistent for each quartet.** The random weights `W k` of the quartet
trees after `k` units of data are random variables, and for each quartet tree `s` of `S` and each
alternative `r` on its four species, the probability that `s` has the larger weight tends to one as
`k` grows. -/
structure IsQuartetConsistent (P : Measure Ω) (W : ℕ → Ω → QuartetTree X → ℝ)
    (S : Finset (Finset X)) : Prop where
  measurable : ∀ k s, Measurable fun ω => W k ω s
  tendsto : ∀ s, Displays S s → ∀ r ∈ s.alternatives,
    Tendsto (fun k => P {ω | W k ω r < W k ω s}) atTop (𝓝 1)

/-- The tripartitions of an unrooted tree `T`: the partitions of the species at its nodes of degree
at least three (three blocks in a binary tree). -/
def tripartitions (T : Finset (Finset X)) : Finset (Finset (Finset X)) :=
  univ.filter fun P => IsVertexPartition T P

/-- The tripartition `(A | B | S - (A ∪ B))` of the node of a rooted tree with children `A` and
`B`. -/
def nodeTripartition (A B : Finset X) : Finset (Finset X) := {A, B, (A ∪ B)ᶜ}

/-- The allowed splits of `C`: the nonempty `A ⊂ C` whose node, with children `A` and `C - A`, has
its tripartition in `𝔗`, or any split when `C` is all the taxa. Each unordered split appears in both
orders. -/
def tripSplits (𝔗 : Finset (Finset (Finset X))) (C : Finset X) : Finset (Finset X) :=
  C.powerset.filter fun A => A.Nonempty ∧ A ⊂ C ∧ (C = univ ∨ nodeTripartition A (C \ A) ∈ 𝔗)

/-- The recursion of the dynamic program, `V(C) = max {V(A) + V(C - A) + W(A | C - A | S - C)}`
over the allowed splits of `C`, with `V({x}) = 0`; `⊥` when `C` has no tree with allowed
tripartitions. -/
def tripValue (w : QuartetTree X → ℝ) (𝔗 : Finset (Finset (Finset X))) (C : Finset X) :
    WithBot ℝ :=
  if #C = 1 then 0 else
    (tripSplits 𝔗 C).attach.sup fun A =>
      tripValue w 𝔗 A.1 + tripValue w 𝔗 (C \ A.1) +
        ((tripartitionWeight w A.1 (C \ A.1) Cᶜ : ℝ) : WithBot ℝ)
termination_by #C
decreasing_by
  · exact card_lt_card (mem_filter.1 A.2).2.2.1
  · obtain ⟨-, hne, hAC, -⟩ := mem_filter.1 A.2
    exact card_lt_card (sdiff_ssubset hAC.subset hne)

/-- The allowed splits attaining the maximum, among which backtracking chooses. -/
def optimalTripSplits (w : QuartetTree X → ℝ) (𝔗 : Finset (Finset (Finset X))) (C : Finset X) :
    Finset (Finset X) :=
  (tripSplits 𝔗 C).filter fun A =>
    tripValue w 𝔗 C = tripValue w 𝔗 A + tripValue w 𝔗 (C \ A) +
      ((tripartitionWeight w A (C \ A) Cᶜ : ℝ) : WithBot ℝ)

/-- Backtracking, under any rule for breaking ties: `R` is a tree that backtracking can produce
from `C`. -/
inductive IsTripTraceback (w : QuartetTree X → ℝ) (𝔗 : Finset (Finset (Finset X))) :
    Finset X → Finset (Finset X) → Prop
  | leaf (x : X) : IsTripTraceback w 𝔗 {x} {{x}}
  | node {C A : Finset X} {R₁ R₂ : Finset (Finset X)} (hA : A ∈ optimalTripSplits w 𝔗 C)
      (h₁ : IsTripTraceback w 𝔗 A R₁) (h₂ : IsTripTraceback w 𝔗 (C \ A) R₂) :
      IsTripTraceback w 𝔗 C (insert C (R₁ ∪ R₂))

/-- The table of the dynamic program: the tripartitions of the initial trees `𝒮 0, …, 𝒮 (r-1)`. -/
def initialTripartitions {r : ℕ} (𝒮 : Fin r → Finset (Finset X)) : Finset (Finset (Finset X)) :=
  univ.biUnion fun i => tripartitions (𝒮 i)

/-- `T` is an optimum of the quartet score among the binary trees drawing their tripartitions from
`𝔗`. -/
structure IsTripOptimal (w : QuartetTree X → ℝ) (𝔗 : Finset (Finset (Finset X)))
    (T : Finset (Finset X)) : Prop where
  isBinaryTree : IsBinaryTree T
  subset : tripartitions T ⊆ 𝔗
  le : ∀ T', IsBinaryTree T' → tripartitions T' ⊆ 𝔗 → quartetSupport w T' ≤ quartetSupport w T

/-- The species `i` placed on the edge above the cluster `U` of the rooted tree `R`: a new node with
children `U` and `{i}`, and `i` added to every cluster containing `U`. -/
def place (R : Finset (Finset X)) (U : Finset X) (i : X) : Finset (Finset X) :=
  insert {i} (insert U (R.image fun V => if U ⊆ V then insert i V else V))

/-- The score of the rooted tree `R` on the species `Y`: the total weight of the quartet trees on four
species of `Y` that it displays, those with one cherry the trace of a cluster of `R`. -/
def subScore (w : QuartetTree X → ℝ) (Y : Finset X) (R : Finset (Finset X)) : ℝ :=
  ∑ s, if s.taxa ⊆ Y ∧ ∃ V ∈ R, V ∩ s.taxa ∈ s.val then w s else 0

/-- A greedy placement of the species `i` on the tree `R` on the species `Y`: on an edge where the
score of the new tree, on `Y` and `i`, is the largest. -/
def IsGreedyPlacement (w : QuartetTree X → ℝ) (Y : Finset X) (R : Finset (Finset X)) (i : X)
    (R' : Finset (Finset X)) : Prop :=
  ∃ U ∈ R, R' = place R U i ∧
    ∀ U' ∈ R, subScore w (insert i Y) (place R U' i) ≤ subScore w (insert i Y) R'

/-- Greedy sequential placement: `IsGreedyTree w l Y R` says that placing the species of the list
`l`, from its last to its first, greedily one by one from the tree with one species, can produce the
tree `R` on the species `Y`. -/
inductive IsGreedyTree (w : QuartetTree X → ℝ) : List X → Finset X → Finset (Finset X) → Prop
  | single (x : X) : IsGreedyTree w [x] {x} {{x}}
  | step {l : List X} {Y : Finset X} {R R' : Finset (Finset X)} {i : X} (h : IsGreedyTree w l Y R)
      (hi : i ∉ Y) (hp : IsGreedyPlacement w Y R i R') : IsGreedyTree w (i :: l) (insert i Y) R'

/-- The four subtrees around an internal edge of the tree `T`: sides `A`, `B`, `C`, `D` of `T`,
pairwise disjoint and covering the species, with `A ∪ B` a side of `T`. The edge splits the species
as `A ∪ B | C ∪ D`, with the subtrees `A`, `B` at one end and `C`, `D` at the other. -/
structure IsNNIQuad (T : Finset (Finset X)) (A B C D : Finset X) : Prop where
  mem_A : A ∈ T
  mem_B : B ∈ T
  mem_C : C ∈ T
  mem_D : D ∈ T
  mem_AB : A ∪ B ∈ T
  disjoint_AB : Disjoint A B
  disjoint_AC : Disjoint A C
  disjoint_AD : Disjoint A D
  disjoint_BC : Disjoint B C
  disjoint_BD : Disjoint B D
  disjoint_CD : Disjoint C D
  cover : A ∪ B ∪ C ∪ D = univ

/-- The nearest-neighbor interchange exchanging `B` and `C` across the edge `A ∪ B | C ∪ D`: that
split is replaced by `A ∪ C | B ∪ D`. -/
def nni (T : Finset (Finset X)) (A B C D : Finset X) : Finset (Finset X) :=
  insert (A ∪ C) (insert (B ∪ D) ((T.erase (A ∪ B)).erase (C ∪ D)))

/-- `T'` is one nearest-neighbor interchange away from `T`. -/
def IsNNI (T T' : Finset (Finset X)) : Prop :=
  ∃ A B C D, IsNNIQuad T A B C D ∧ T' = nni T A B C D

/-- An improving move: one nearest-neighbor interchange that raises the score. -/
def NNIStep (w : QuartetTree X → ℝ) (T T' : Finset (Finset X)) : Prop :=
  IsNNI T T' ∧ quartetSupport w T < quartetSupport w T'

/-- `T'` is obtained from `T` by a chain of improving moves (possibly none). -/
def IsNNIImprovement (w : QuartetTree X → ℝ) : Finset (Finset X) → Finset (Finset X) → Prop :=
  Relation.ReflTransGen (NNIStep w)

/-- No move improves `T`. -/
def IsNNILocalOptimum (w : QuartetTree X → ℝ) (T : Finset (Finset X)) : Prop :=
  ∀ T', IsNNI T T' → quartetSupport w T' ≤ quartetSupport w T

/-- An initial tree of the ASTER search on the weights `w`: greedy sequential placement of all the
species, in the order of a list, followed by a chain of improving NNI moves. -/
def IsInitialTree (w : QuartetTree X → ℝ) (T : Finset (Finset X)) : Prop :=
  ∃ (l : List X) (R : Finset (Finset X)), IsGreedyTree w l univ R ∧ IsNNIImprovement w (unroot R) T

/-- An output of the ASTER search on the weights `w`: the tree that the dynamic program produces,
under some rule for breaking ties, from the tripartitions of `r ≥ 1` initial trees. -/
def IsAsterOutput (w : QuartetTree X → ℝ) (T : Finset (Finset X)) : Prop :=
  ∃ (r : ℕ) (𝒮 : Fin r → Finset (Finset X)), 0 < r ∧ (∀ i, IsInitialTree w (𝒮 i)) ∧
    ∃ R, IsTripTraceback w (initialTripartitions 𝒮) univ R ∧ T = unroot R

end AsterChallenge
-- END SHARED DEFINITIONS

namespace AsterChallenge

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- **The quartets** (`intro:quartets`): there are `C(n, 4)` sets of four species. -/
theorem card_quartets :
    #(univ.filter fun q : Finset X => #q = 4) = (Fintype.card X).choose 4 := by
  sorry

/-- A binary tree displays exactly one quartet tree on each set of four species (`intro:quartets`),
so that its score is a sum of `C(n, 4)` terms. -/
theorem existsUnique_displays {T : Finset (Finset X)} (hT : IsBinaryTree T) {q : Finset X}
    (hq : #q = 4) : ∃! s : QuartetTree X, s.taxa = q ∧ Displays T s := by
  sorry

/-- **The unique optimum** (`intro:consistent-sum`). If every quartet tree of the binary tree `S`
has a larger weight than both alternatives, `S` has a larger score than every other binary
tree. -/
theorem quartetSupport_lt_of_dominates {w : QuartetTree X → ℝ} {S T : Finset (Finset X)}
    (hS : IsBinaryTree S) (hm : Dominates w S) (hT : IsBinaryTree T) (hne : T ≠ S) :
    quartetSupport w T < quartetSupport w S := by
  sorry

/-- **A score consistent for each quartet, summed over all quartets, is consistent**
(`intro:consistent-sum`). With probability tending to one, the binary species tree `S` is the only
binary tree of largest score. -/
theorem tendsto_optimal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → QuartetTree X → ℝ} {S : Finset (Finset X)} (hS : IsBinaryTree S)
    (h : IsQuartetConsistent P W S) :
    Tendsto (fun k => P {ω | ∀ T, IsWQCOptimal (W k ω) T ↔ T = S}) atTop (𝓝 1) := by
  sorry

/-- **Expected dominance per unit gives a score consistent for each quartet**
(`intro:consistent-sum`). Weights summed over independent, identically distributed, integrable
units, under which each quartet tree of `S` has a strictly larger expected weight than its
alternatives. -/
theorem isQuartetConsistent_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (x : ℕ → Ω → QuartetTree X → ℝ) (hmeas : ∀ j, Measurable (x j))
    (hint : ∀ q, Integrable (fun ω => x 0 ω q) P)
    (hindep : Pairwise fun i j => IndepFun (x i) (x j) P)
    (hident : ∀ j, IdentDistrib (x j) (x 0) P P) {S : Finset (Finset X)}
    (hgap : ∀ s, Displays S s → ∀ r ∈ s.alternatives,
      ∫ ω, x 0 ω r ∂P < ∫ ω, x 0 ω s ∂P) :
    IsQuartetConsistent P (fun k ω q => ∑ j ∈ range k, x j ω q) S := by
  sorry

/-- **What a run of the ASTER search returns** (`aster:dp`, with `aster:placement` and `aster:nni`).
For initial trees `𝒮 0, …, 𝒮 (r-1)`, each built by placement and improved by moves, the tree that
the dynamic program over their tripartitions produces, under any rule for breaking ties, is a binary
tree drawing its tripartitions from the initial trees, of largest score among such trees, and so at
least as good as each initial tree. -/
theorem aster_search {w : QuartetTree X → ℝ} {r : ℕ} {𝒮 : Fin r → Finset (Finset X)}
    (h𝒮 : ∀ i, IsInitialTree w (𝒮 i)) {R : Finset (Finset X)}
    (hR : IsTripTraceback w (initialTripartitions 𝒮) univ R) :
    IsTripOptimal w (initialTripartitions 𝒮) (unroot R) ∧
      ∀ i, quartetSupport w (𝒮 i) ≤ quartetSupport w (unroot R) := by
  sorry

/-- **Initial trees from any order of the species** (`aster:placement`, `aster:nni`): for every list
of all the species, each once, greedy placement in the order of the list builds a tree `R`, and
improving moves from `R` lead to a tree `T` that no move improves. -/
theorem exists_isInitialTree {w : QuartetTree X → ℝ} {l : List X} (hnd : l.Nodup)
    (hl : l.toFinset = univ) [Nonempty X] :
    ∃ R T, IsGreedyTree w l univ R ∧ IsNNIImprovement w (unroot R) T ∧
      IsNNILocalOptimum w T := by
  sorry

/-- **The search can run** (`aster:dp`): for every number `r ≥ 1` of initial trees, there are `r`
initial trees and an output of the dynamic program over their tripartitions. -/
theorem exists_aster_run (w : QuartetTree X → ℝ) [Nonempty X] {r : ℕ} (hr : 0 < r) :
    ∃ 𝒮 : Fin r → Finset (Finset X), (∀ i, IsInitialTree w (𝒮 i)) ∧
      ∃ R, IsTripTraceback w (initialTripartitions 𝒮) univ R := by
  sorry

/-- **The search returns a dominant tree that it meets**: if the quartet trees of the binary tree
`S` dominate and one of the initial trees is `S`, the dynamic program returns `S`. -/
theorem eq_of_dominates_of_initial {w : QuartetTree X → ℝ} {S : Finset (Finset X)}
    (hS : IsBinaryTree S) (hm : Dominates w S) {r : ℕ} {𝒮 : Fin r → Finset (Finset X)} (i : Fin r)
    (hi : 𝒮 i = S) {R : Finset (Finset X)}
    (hR : IsTripTraceback w (initialTripartitions 𝒮) univ R) : unroot R = S := by
  sorry

/-- **Under dominance the search returns the dominant tree** (`aster:dp`). If the quartet trees of
the binary tree `S` dominate, every output of the ASTER search, whatever its choices (the orders of
placement, the moves, the number of initial trees, the ties of the dynamic program), is `S`. -/
theorem isAsterOutput_eq_of_dominates {w : QuartetTree X → ℝ} {S : Finset (Finset X)}
    (hS : IsBinaryTree S) (hm : Dominates w S) {T : Finset (Finset X)} (hT : IsAsterOutput w T) :
    T = S := by
  sorry

/-- **The ASTER search is consistent for a score consistent for each quartet**
(`intro:consistent-sum`, `aster:dp`). With probability tending to one, the binary species tree `S`
is an output of the search on the weights after `k` units, and the only one. -/
theorem tendsto_aster_output {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℕ → Ω → QuartetTree X → ℝ} {S : Finset (Finset X)}
    (hS : IsBinaryTree S) (h : IsQuartetConsistent P W S) :
    Tendsto (fun k => P {ω | ∀ T, IsAsterOutput (W k ω) T ↔ T = S}) atTop (𝓝 1) := by
  sorry

/-- **Compared theorem.** On `k` copies of one binary gene tree, that tree has ASTRAL score
`k · C(n, 4)`: it displays the quartet tree of each gene tree on each quartet. -/
theorem score_self {T : Finset (Finset X)} (hT : IsBinaryTree T) (k : ℕ) :
    quartetSupport (geneWeight fun _ : Fin k => T) T = k * (Fintype.card X).choose 4 := by
  sorry

end AsterChallenge
