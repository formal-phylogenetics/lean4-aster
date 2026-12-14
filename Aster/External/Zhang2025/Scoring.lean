module

public import Caster.Scoring

/-!
# CASTER's score from counters at the nodes of the tree

C. Zhang, R. Nielsen, S. Mirarab, *CASTER: Direct species tree inference from whole-genome
alignments*, Science 387 (2025) eadk9688, supplementary material, "Tripartition scoring",
Eqs. S5 to S10. Formalized in lean4-caster (namespace `Caster`), which this repository requires;
each statement below is written in lean4-caster's definitions and proved from its theorem there.

For a tripartition `(P₁|P₂|P₃)` of the species and a column `m` of the alignment,
`Caster.sideWeight w m P₁ P₂ P₃` (Eq. S5) is the total weight on `m` of the quartet trees `ad|bc`
with `{a, d} ⊆ P₁`, `b ∈ P₂` and `c ∈ P₃`, and `Caster.tripWeight w M P₁ P₂ P₃` (Eq. S6) adds the
three choices of the part holding the cherry and sums over the columns of `M`, column `j` with its
weights `w j`. `Caster.casterScore w M S` is CASTER's score (Eq. 1): the weights of the columns
summed over the quartet trees of `S`. The counter `Caster.count P m x` is the number of species of
`P` with the letter `x` in the column `m` (`Σ_j[i, x]` of Eq. S8), and `Caster.classCount κ P m c₁
c₂` the number of species of `P` whose pair of sites has its first site in the class `c₁` and its
second in `c₂` of the lumping `κ` (`none` for any class; Eq. S10).

* `caster_eq_S7` (`caster:supp:S7`): twice the score of the unrooted tree of a rooted binary tree
  is the sum of `W(P₁|P₂|P₃)` over the tripartitions of its internal nodes other than the root;
* `caster_eq_S8` (`caster:supp:S8`), `caster_eq_S9` (`caster:supp:S9`), `caster_eq_S10`,
  `caster_eq_S10_lm23` (`caster:supp:S10`): `W(P₁; P₂, P₃)` is a polynomial in the counters of the
  three parts, for the weights of JC69 (Fig. 1C), F84 (Eq. S9) and the LM models (fig. S2).

Together they compute the score of a tree from the counters of the parts at its nodes, without
listing quartets.
-/

@[expose] public noncomputable section

namespace External.Zhang2025

open Finset Phylogenetics Phylogenetics.Nucleotide
open scoped Classical

/-- **Eq. S7** (`caster:supp:S7`): "counting all quartets constrained to elements of `P(S*)` covers
`T(S*)` exactly twice". Let the weights `w j` of every column be symmetric under the relabellings
that fix the topology `ab|cd` (`Caster.IsQuartetSymmetric`), and let `H` be a rooted binary tree
whose cluster `U` with at least two species has the children `l U` and `r U`. Then CASTER's score
of the unrooted tree of `H` is half the sum, over the clusters `U` of `H` other than the leaves and
the root, of `W(l U | r U | Uᶜ)`. `Caster.eq_S7`. -/
theorem caster_eq_S7 {X : Type*} [Fintype X] [DecidableEq X] {α ι : Type*} [Fintype ι]
    {w : ι → α → α → α → α → ℝ} (hw : ∀ j, Caster.IsQuartetSymmetric (w j)) (M : ι → X → α)
    {H : Finset (Finset X)} (hH : IsHierarchy H) {l r : Finset X → Finset X}
    (hlr : ∀ U ∈ H, 2 ≤ U.card → l U ≠ r U ∧ childClusters H U = {l U, r U}) :
    Caster.casterScore w M (unroot H) =
      (1 / 2) * ∑ U ∈ H.filter (fun U => 2 ≤ U.card ∧ U ≠ univ),
        Caster.tripWeight w M (l U) (r U) Uᶜ :=
  Caster.eq_S7 hw M hH hlr

/-- **Eq. S8** (`caster:supp:S8`): for the JC69 weights of Fig. 1C, with the counters
`cⱼ = Caster.count Pⱼ m`, `W(P₁; P₂, P₃)` is
`Σ_X C(c₁ X, 2) Σ_{Y ≠ X} c₂ Y c₃ Y - 1/2 Σ_X C(c₁ X, 2) Σ_{Y ≠ X} Σ_{Z ∉ {X, Y}} c₂ Y c₃ Z
 - 1/2 Σ_X Σ_{{Y, Z} ⊆ Σ - {X}} c₁ Y c₁ Z c₂ X c₃ X`. `Caster.eq_S8`. -/
theorem caster_eq_S8 {X : Type*} [DecidableEq X] (m : X → Nucleotide) (P₁ P₂ P₃ : Finset X) :
    Caster.sideWeight Caster.jcWeight m P₁ P₂ P₃ =
      (∑ x, ((Caster.count P₁ m x).choose 2 : ℝ) *
          ∑ y ∈ univ.erase x, (Caster.count P₂ m y : ℝ) * Caster.count P₃ m y) -
        (1 / 2) * (∑ x, ((Caster.count P₁ m x).choose 2 : ℝ) *
          ∑ y ∈ univ.erase x, ∑ z ∈ (univ.erase x).erase y,
            (Caster.count P₂ m y : ℝ) * Caster.count P₃ m z) -
        (1 / 2) * (∑ x, ∑ yz ∈ (univ.erase x).powersetCard 2,
          (∏ y ∈ yz, (Caster.count P₁ m y : ℝ)) * Caster.count P₂ m x * Caster.count P₃ m x) :=
  Caster.eq_S8 m P₁ P₂ P₃

/-- **Eq. S9** (`caster:supp:S9`): for the F84 weights (`Caster.f84Weight π`), with the counters
`c P x = Caster.count P m x`, `W(P₁; P₂, P₃)` is
`(2 π_A π_G (C(c₁A, 2) + C(c₁G, 2)) - (π_A² + π_G²) c₁A c₁G)
   × (2 π_C π_T (c₂C c₃C + c₂T c₃T) - (π_C² + π_T²)(c₂C c₃T + c₂T c₃C))`
plus the same with the purines and the pyrimidines exchanged. `Caster.eq_S9`. -/
theorem caster_eq_S9 {X : Type*} [DecidableEq X] (π : Nucleotide → ℝ) (m : X → Nucleotide)
    (P₁ P₂ P₃ : Finset X) :
    let c := fun (P : Finset X) (x : Nucleotide) => (Caster.count P m x : ℝ)
    let ch := fun (P : Finset X) (x : Nucleotide) => ((Caster.count P m x).choose 2 : ℝ)
    Caster.sideWeight (Caster.f84Weight π) m P₁ P₂ P₃ =
      (2 * π A * π G * (ch P₁ A + ch P₁ G) - (π A ^ 2 + π G ^ 2) * c P₁ A * c P₁ G) *
          (2 * π C * π T * (c P₂ C * c P₃ C + c P₂ T * c P₃ T) -
            (π C ^ 2 + π T ^ 2) * (c P₂ C * c P₃ T + c P₂ T * c P₃ C)) +
        (2 * π C * π T * (ch P₁ C + ch P₁ T) - (π C ^ 2 + π T ^ 2) * c P₁ C * c P₁ T) *
          (2 * π A * π G * (c P₂ A * c P₃ A + c P₂ G * c P₃ G) -
            (π A ^ 2 + π G ^ 2) * (c P₂ A * c P₃ G + c P₂ G * c P₃ A)) :=
  Caster.eq_S9 π m P₁ P₂ P₃

/-- **Eq. S10** (`caster:supp:S10`): for the LM1 weights of fig. S2A (`Caster.lm1Weight π`), with
`RN_j, YN_j, NR_j, NY_j, NN_j` the counters of the part `j` (`Caster.classCount Caster.classRY`:
`R` or `Y` for the class of a site, `N` for any), `W(P₁; P₂, P₃)` is
`RN₁ YN₁ (NR₂ NY₃ + NY₂ NR₃) + NR₁ NY₁ (RN₂ YN₃ + YN₂ RN₃) - 4 π_R π_Y RN₁ YN₁ NN₂ NN₃
 - 4 π_R π_Y C(NN₁, 2) (RN₂ YN₃ + YN₂ RN₃)`. `Caster.eq_S10`. -/
theorem caster_eq_S10 {X : Type*} [DecidableEq X] (π : Nucleotide → ℝ)
    (m : X → Nucleotide × Nucleotide) (P₁ P₂ P₃ : Finset X) :
    let n := fun (P : Finset X) (c₁ c₂ : Option Bool) =>
      (Caster.classCount Caster.classRY P m c₁ c₂ : ℝ)
    let p := piR π * piY π
    Caster.sideWeight (Caster.lm1Weight π) m P₁ P₂ P₃ =
      n P₁ (some true) none * n P₁ (some false) none *
          (n P₂ none (some true) * n P₃ none (some false) +
            n P₂ none (some false) * n P₃ none (some true)) +
        n P₁ none (some true) * n P₁ none (some false) *
          (n P₂ (some true) none * n P₃ (some false) none +
            n P₂ (some false) none * n P₃ (some true) none) -
        4 * p * n P₁ (some true) none * n P₁ (some false) none * n P₂ none none * n P₃ none none -
        4 * p * ((P₁.card.choose 2 : ℕ) : ℝ) *
          (n P₂ (some true) none * n P₃ (some false) none +
            n P₂ (some false) none * n P₃ (some true) none) :=
  Caster.eq_S10 π m P₁ P₂ P₃

/-- **Eq. S10 for LM2 and LM3** (`caster:supp:S10`, "can be similarly computed"): the same formula
with the classes `W = {A, T}`, `S = {C, G}` of LM2 (`Caster.classWS`, the weights of fig. S2B) and
`M = {A, C}`, `K = {G, T}` of LM3 (`Caster.classMK`, fig. S2C), and `π_R π_Y` replaced by the
product of the frequencies of the two classes. `Caster.eq_S10_lm23`. -/
theorem caster_eq_S10_lm23 {X : Type*} [DecidableEq X] (π : Nucleotide → ℝ)
    (m : X → Nucleotide × Nucleotide) (P₁ P₂ P₃ : Finset X) :
    (let n := fun (P : Finset X) (c₁ c₂ : Option Bool) =>
       (Caster.classCount Caster.classWS P m c₁ c₂ : ℝ)
     let p := (π A + π T) * (π C + π G)
     Caster.sideWeight (Caster.lm2Weight π) m P₁ P₂ P₃ =
      n P₁ (some true) none * n P₁ (some false) none *
          (n P₂ none (some true) * n P₃ none (some false) +
            n P₂ none (some false) * n P₃ none (some true)) +
        n P₁ none (some true) * n P₁ none (some false) *
          (n P₂ (some true) none * n P₃ (some false) none +
            n P₂ (some false) none * n P₃ (some true) none) -
        4 * p * n P₁ (some true) none * n P₁ (some false) none * n P₂ none none * n P₃ none none -
        4 * p * ((P₁.card.choose 2 : ℕ) : ℝ) *
          (n P₂ (some true) none * n P₃ (some false) none +
            n P₂ (some false) none * n P₃ (some true) none)) ∧
    (let n := fun (P : Finset X) (c₁ c₂ : Option Bool) =>
       (Caster.classCount Caster.classMK P m c₁ c₂ : ℝ)
     let p := (π A + π C) * (π G + π T)
     Caster.sideWeight (Caster.lm3Weight π) m P₁ P₂ P₃ =
      n P₁ (some true) none * n P₁ (some false) none *
          (n P₂ none (some true) * n P₃ none (some false) +
            n P₂ none (some false) * n P₃ none (some true)) +
        n P₁ none (some true) * n P₁ none (some false) *
          (n P₂ (some true) none * n P₃ (some false) none +
            n P₂ (some false) none * n P₃ (some true) none) -
        4 * p * n P₁ (some true) none * n P₁ (some false) none * n P₂ none none * n P₃ none none -
        4 * p * ((P₁.card.choose 2 : ℕ) : ℝ) *
          (n P₂ (some true) none * n P₃ (some false) none +
            n P₂ (some false) none * n P₃ (some true) none)) :=
  Caster.eq_S10_lm23 π m P₁ P₂ P₃

end External.Zhang2025
