module

public import Mathlib

/-!
# The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Aster/Challenge.lean` (formalize-math-paper, `references/palomar.md`, Section 2): rooted
and unrooted trees and binary trees; quartet trees, their weights and the quartet score of a tree;
the weights of tripartitions; the framework of the ASTER tools (dominant quartet trees and scores
consistent for each quartet); and the ASTER search (the dynamic program over tripartitions and its
backtracking, greedy sequential placement, nearest-neighbor interchanges, initial trees and the
outputs of the search). They are in the namespace `AsterChallenge`, with the Challenge's theorems.

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project, from `Phylogenetics` or from any other repository of the collection. The library uses the
definitions of `Phylogenetics`, of lean4-phylo-astral, of lean4-astral and of its own modules, which
have the same text, and proves that the two agree (`Aster.Bridge`).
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
