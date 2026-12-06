# Zhang, Nielsen, Mirarab 2025 (CASTER)

C. Zhang, R. Nielsen, S. Mirarab, *CASTER: Direct species tree inference from whole-genome
alignments*, Science 387 (2025) eadk9688,
[doi:10.1126/science.adk9688](https://doi.org/10.1126/science.adk9688), read in its First Release
version (23 January 2025), with its supplementary material (headed "Science 387, eadk9688 (2025)"):
the LM models (Eqs. S1, S2), the weight table (p. S5), the counting formulas (Eqs. S9, S10), and the
proof of Theorem 1, by Proposition 1 (the average over the coalescent) and Proposition 2 (one gene
tree). The weights are also those of the authors' implementation in ASTER
(<https://github.com/chaoszhang/ASTER>, `src/sequence.hpp`, `src/sequence-pair.hpp`).

## What ASTER says of CASTER

ASTER, Section "CASTER": "Like ASTRAL, CASTER is a score summed over all quartets; however, the
score for each quartet is a sum over all sites instead of a sum over all input gene trees. Its main
innovation is defining a way to weight site patterns for each quartet to enable a statistically
consistent estimator. ... The CASTER-site method uses site patterns, assumes the F84 model, and
allows any form of mutation rate heterogeneity across the alignment. CASTER-pair models patterns
across pairs of sites but assumes one of three 6-parameter 'lumpable' sub-models of GTR (one is a
generalization of TN93). While CASTER-pair allows a more general model ...".

CASTER, Theorem 1: "Maximizing W(S, M) given in Eq. 1 creates a statistically consistent
estimator for the topology of the true species tree under JC69, F84, LM models using the associated
site pattern weights defined in Fig. 1, C and D, and fig. S2A." Its proof, as the main text sums it
up: "for a quartet, the expected weight of the topology matching S is greater than the alternatives
in expectation for every gene. Without deep coalescence, the gene tree topology matches S and site
patterns have a higher expected weight for S than the alternatives. With deep coalescence, the
expected scores of all three topologies are the same."

## The statements

| Lean | Statement | Argument |
| --- | --- | --- |
| [`Site.lean`](Site.lean): `f84_expected_true`, `f84_expected_alt`, `f84_expected_lt` | on one gene tree `ab\|cd` under F84, the expected weight of `ab\|cd` is `8 π_A π_G π_C π_T Π_R Π_Y e^{-(1+κ)(ℓ_a+ℓ_b+ℓ_c+ℓ_d)}(1 - e^{-ℓ_e})` and those of the alternatives are `0` | direct computation, factoring the expectation through the two cherries; the supplement's Proposition 2 verifies the gap by computer algebra (Eqs. S31 to S33) |
| `jc69_expected_gap` | under JC69 (Fig. 1C) the alternatives have equal expected weights, exceeded by that of `ab\|cd` by `(3/4) e^{-(ℓ_a+ℓ_b+ℓ_c+ℓ_d)}(1 - e^{-ℓ_e})` | from F84, through the three lumpings of the bases; the supplement verifies it by computer algebra (Eqs. S22 to S30) |
| `printed_not_consistent` | with the weights of Fig. 1D and of the supplementary table as printed, an alternative can have the larger expected weight, under F81 and without incomplete lineage sorting | explicit parameters, exact arithmetic |
| [`Pair.lean`](Pair.lean): `pair_expected_true`, `pair_expected_alt`, `pair_expected_lt`, `isLumpedChain`, `IsLM.lumpedRates`, `lumpPattern_eq`, `pair_expected_LM` | for two independent sites under an LM model, the lumped letters at the leaves follow a two-letter chain on the gene tree, and the expected weight of `ab\|cd` is `8p²q² e^{-r(ℓ_a+ℓ_b+ℓ_c+ℓ_d)}`, of the alternatives `8p²q² e^{-r(ℓ_a+ℓ_b+ℓ_c+ℓ_d+2ℓ_e)}` | the supplement's route (Eqs. S36 to S46): the independence of the two sites and the two-state chain, whose lumping the supplement takes from Kemeny and Snell and which is proved here by uniqueness for a linear differential equation |
| [`Models.lean`](Models.lean): `isLM_RY_of_isTN93`, `exists_isLM_RY_not_isTN93`, `isTN93_of_isF84`, `isLM_RY_of_isF84`, `isLM_of_isF81`, `isLM_of_isK81`, `isF84_of_isJC69` | TN93 is strictly inside LM1, F84 inside TN93, F81 and K81 inside the three LM models, JC69 inside F84 | from the rate matrices |
| `hasDerivAt_f84` | the F84 transition probabilities of [`Site.lean`](Site.lean) solve the forward equation of the F84 rates | differentiation |

## How the Lean forms relate to the source

* Weights. The F84 weights are `φ_R(x_a, x_b) φ_Y(x_c, x_d) + φ_Y(x_a, x_b) φ_R(x_c, x_d)`: those of
  ASTER's implementation, and of the supplement's counting formula (Eq. S9) and proof (Eq. S31).
  Fig. 1D and the supplementary table (p. S5) print the weights of the columns `R₁R₂Y₁Y₁` and
  `R₁R₁Y₁Y₂` (with their mirror images) exchanged with respect to these, and with the printed
  weights the gene tree's topology does not always have the largest expected weight
  (`printed_not_consistent`). The two tables agree when `π_A π_G (π_C² + π_T²) = π_C π_T (π_A² +
  π_G²)`, for instance with equal base frequencies. The LM pair weights are those of ASTER's
  implementation, which differ from those of fig. S2A and of the supplementary table by terms whose
  expectation is the same for the three topologies.
* Models. The LM models are GTR models strongly two-lumpable for one of the three ways of pairing
  the bases, LM1 for purines and pyrimidines; the supplement writes LM1's rate matrix explicitly
  (Eq. S1) and obtains LM2 and LM3 "by swapping G with T" and "by swapping G with C" (p. S4). The
  Lean predicate `IsLM` is the first description; no bridge to Eq. S1 is proved. CASTER counts the
  overall rate among the parameters (GTR nine, LM seven: "the LM1 model has 7 free parameters ...,
  which would reduce by one if we force the expected number of substitutions per site per unit
  branch length to 1", p. S3); ASTER does not (LM six).
* Branch lengths. A branch length is the expected number of redraws of the base from `π` along the
  branch, so that a rate varying along a branch, across branches, genes or sites changes only the
  lengths: the statements on one gene tree hold for any lengths.

## Not formalized

The step of Theorem 1 that averages over the multispecies coalescent ("With deep coalescence, the
expected scores of all three topologies are the same"), the supplement's Proposition 1. It needs the
multispecies coalescent with branch lengths and with rates tied to the species tree, which
lean4-wastral provides for four species; CASTER's own formalization in the collection states it
there, and this repository will take Theorem 1 from it. The consequence for consistency, once each
gene favours the species tree in expectation, is proved in
[`Aster.caster_tendsto_optimal`](../../Tools/Caster.lean#L121).
