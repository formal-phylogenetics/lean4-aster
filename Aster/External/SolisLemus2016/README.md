# Solís-Lemus, Yang, Ané 2016: anomalous unrooted gene trees on four taxa under gene flow

**Source.** C. Solís-Lemus, M. Yang, C. Ané, *Inconsistency of species-tree methods under gene
flow*, Syst. Biol. 65(5) (2016) 843–851, <https://doi.org/10.1093/sysbio/syw030>. Read in the
accepted manuscript of Systematic Biology's Advance Access (published May 5, 2016), which is
unpaginated: the pages below are those of its PDF. ASTER's references give the title as
*Inconsistency of species tree methods under gene flow*.

**Use in the paper.** ASTER's Discussion: "the central theorem underpinning all of them, matching
of the quartet species tree and the most frequent quartet gene tree, does not hold true for some
gene flow scenarios (Solís-Lemus et al. 2016)".

## The statements

* p. 4, "Gene Tree Model with ILS and Gene Flow": at a reticulation a gene lineage inherits from
  one parent or the other with the inheritance probabilities `γ` and `1 - γ`, each allele
  independently of the others (the model of Yu et al. 2012, 2014); the main underlying tree
  suppresses the edges with `γ < 0.5`.
* p. 5, "Anomalous unrooted gene trees on 4 taxa", for the network of Fig. 1 (p. 18), citing
  Solís-Lemus and Ané 2016 for the formula:
  `CF_AB|CD = (1 - γ)² (1 - 2/3 e^{-t1-t2}) + 2γ(1 - γ)(1 - e^{-t1} + 1/3 e^{-t1-t4-t5})
  + γ² (1 - 2/3 e^{-t1-t3})` and `CF_CA|BD = CF_CB|AD = (1 - CF_AB|CD)/2`.
* Table 1 (p. 18), set 1 (`t1 = t2 = 0.1`, `t3 = 0`, `t4 = 2.0`, `t5 = 2.1`) with `γ = 0.3`:
  `CF_AB|CD = 0.300` and `0.350` for each minor quartet, although the major tree, which removes the
  gene flow arrow since `γ < 0.5`, displays `AB|CD` (Fig. 1, center and right).
* pp. 11-12, Discussion, "Explicit network models": in the model of Kubatko 2009 all alleles of a
  locus take the same parent, and "the appearance of anomalous gene trees on 4 taxa is contingent
  on this model with independent parental origins".

## In Lean

| File | Statements |
| --- | --- |
| [`PhyloNetwork.External.SolisLemus2016.Network`](https://github.com/formal-phylogenetics/lean4-phylo-network/blob/6aed3ba9d8bad383dbc1d65da8eb1ca54e4ef6aa/PhyloNetwork/External/SolisLemus2016/Network.lean), in lean4-phylo-network | the network `cycleNet` (`isPhylogenetic_cycleNet`, `indegree_cycleNet`), its valid parameters (`isMetric_cycleNet`), the cut edge (`inducedCutSplit_abcd`), the concordance factor of `AB\|CD` for every inheritance correlation `0 ≤ ρ ≤ 1` (`nmscCF_cycleNet_abcd`), and of the two other quartet trees (`nmscCF_alternative_eq`) |
| [`FourTaxa.lean`](FourTaxa.lean) | the paper's statements: `cf_abcd` (p. 5), `cf_alternatives` (p. 5), `no_anomaly_common` (pp. 11-12), `slMetric` and `isMetric_slMetric` (Table 1, set 1, `γ = 0.3`), `majorChoice` and `displays_major` (Fig. 1), `cf_slMetric` and `cf_slMetric_bounds` (Table 1), `anomaly` and `anomaly_displayCF` |

The main theorem, in the namespace `External.SolisLemus2016`:

```lean
theorem anomaly :
    cycleNet.IsMetric slMetric ∧ slMetric.inheritance .hy < 1 / 2 ∧
      Displays (cycleNet.displayedSides majorChoice) abcd ∧
      ∀ r ∈ abcd.alternatives, nmscCF cycleNet slMetric 0 abcd < nmscCF cycleNet slMetric 0 r
```

How the Lean forms relate to the paper's:

* **The network is Fig. 1.** The root `r` has the arcs `rx` (length `t4`) to `x`, the parent of
  `C`, and `ry` (length `t5`) to `y`, on the lineage of `D`. The reticulation `h` has the major
  parent `hx` from `x` (length `t2`, inheritance `1 - γ`) and the gene flow `hy` from `y` (length
  `t3`, inheritance `γ`), and the arc `cut` (length `t1`) to the parent of `A` and `B`. The taxa are
  `A = 0`, `B = 1`, `C = 2`, `D = 3`, so `abcd` is `AB|CD`, `acbd` is `CA|BD` and `adbc` is
  `CB|AD`. The pendant arcs have any positive length: one lineage on an arc does not coalesce.
* **Valid parameters** are `RootedNetwork.IsMetric`: positive lengths on the tree arcs (`t1`,
  `t4`, `t5`), nonnegative lengths on the hybrid arcs (`t2`, `t3`, so `t3 = 0` is allowed), and
  `0 < γ < 1`. The paper states the formula without a range.
* **`ρ = 0` is the paper's independent inheritance.** The network multispecies coalescent of
  lean4-phylogenetics ([`Phylogenetics.geneTreeDist`](https://github.com/formal-phylogenetics/lean4-phylogenetics/blob/20f36114cc17a2e4a40c12185693c7ceef19c1ce/Phylogenetics/NMSC/Defs.lean#L94)) has an inheritance correlation `ρ`: the
  lineages at a reticulation choose parents by a Pólya urn, independently at `ρ = 0`, which is the
  model of Yu et al. that the paper uses, and all together at `ρ = 1`, which is Kubatko's model of
  the Discussion.
* **The concordance factor** of a quartet tree is the probability that a gene tree displays it,
  `nmscCF`. It is, by definition, `displayCF (geneTreeDist cycleNet θ ρ) unroot`
  (`displayCF_eq_nmscCF`), the form in which lean4-astral states the consistency of ASTRAL
  ([`Astral.Approach.Theorem2`](https://github.com/formal-phylogenetics/lean4-astral/blob/12c264a12930243c7780894083317f297a0b315e/Astral/Approach/Theorem2.lean)), so `anomaly_displayCF` states the anomaly in that form.
* **The major tree** is the tree displayed by `majorChoice`, the parent choice that keeps `hx` at
  the reticulation (`RootedNetwork.displayedSides`); under `slMetric`, `hx` has inheritance
  `7/10 > 1/2` (`majorChoice_h`). The other displayed tree, which keeps `hy`, also displays
  `AB|CD`, as the caption of Fig. 1 says: `displays_displayedSides_of_inducedCutSplit` holds for
  every parent choice.

## The argument

1. **The concordance factor, from the coalescent.** `nmscCF_cycleNet_abcd`, in lean4-phylo-network,
   follows the lineages from the taxa to the root with the chain of [`PhyloNetwork.NMSCChain`](https://github.com/formal-phylogenetics/lean4-phylo-network/blob/6aed3ba9d8bad383dbc1d65da8eb1ca54e4ef6aa/PhyloNetwork/NMSCChain.lean).
   The formula's published form, for every `ρ`, is Example 1 of Ané, Fogg, Allman, Baños, Rhodes,
   J. Math. Biol. 88 (2024). The lineages of `A` and `B` coalesce on `cut` with
   probability `1 - e^{-t1}`, which gives `AB|CD`. Otherwise both take `hx` (probability
   `(1 - γ)²` at `ρ = 0`) and coalesce there with probability `1 - e^{-t2}`, or else meet `C` at `x`
   and give `AB|CD` with probability `1/3`; both take `hy` (probability `γ²`), likewise with `t3`
   and `D`; or they take different parents (probability `2γ(1 - γ)`), and then `A` or `B` meets
   `C` on `rx` and the other meets `D` on `ry`, a coalescence on either arc excludes `AB|CD`, and
   with probability `e^{-t4-t5}` the four lineages reach the root, where `AB|CD` has probability
   `1/3`. So
   `CF_AB|CD = (1 - e^{-t1}) + e^{-t1} ((1 - γ)² (1 - 2/3 e^{-t2}) + γ² (1 - 2/3 e^{-t3})
   + 2/3 γ(1 - γ) e^{-t4-t5})`, which `cf_abcd` rearranges into the paper's form.
2. **The minor quartets.** Exchanging `A` and `B`, which are on one side of the cut edge, exchanges
   `CA|BD` and `CB|AD` and preserves the distribution of gene trees (`NMSC.cut_alternatives`), and
   the three concordance factors sum to one (`sum_nmscCF`): each minor quartet has
   `(1 - CF_AB|CD)/2` (`cf_alternatives`). It is larger than `CF_AB|CD` exactly when
   `CF_AB|CD < 1/3`.
3. **The numbers of Table 1, set 1, `γ = 0.3`.** With `u = e^{-1/10}` and `w = e^{-2-21/10}`,
   `CF_AB|CD = 1 - 12/25 u - 49/150 u² + 7/50 u w` (`cf_slMetric`). From `1 + x ≤ e^x`,
   `9/10 ≤ u ≤ 10/11`, `e² ≥ 3` and `e^{2.1} ≥ 3.1`, so `0 ≤ w ≤ 1/9`, which gives
   `0.29 < CF_AB|CD < 0.319 < 1/3` (`cf_slMetric_bounds`); each minor quartet then has more than
   `(1 - 0.319)/2 > 1/3`. Numerically `CF_AB|CD = 0.30033` and `0.34984` for each minor quartet,
   which Table 1 rounds to `0.300` and `0.350`.
4. **Common inheritance.** At `ρ = 1` the term of different parents vanishes, and
   `CF_AB|CD = 1 - 2/3 e^{-t1} ((1 - γ) e^{-t2} + γ e^{-t3}) ≥ 1 - 2/3 e^{-t1} > 1/3` since
   `t1 > 0`: no anomaly, at any valid parameters (`no_anomaly_common`).

## Slips in the source

The values below are computed from the formulas of p. 5.

* Fig. 2, caption (p. 19): "When γ is in (0.212, 0.867)". The text (p. 5) has
  `0.212 < γ < 0.876`, and so does the axis of Fig. 2. At the lengths of set 1,
  `CF_AB|CD = 1/3` at `γ ≈ 0.21196` and `γ ≈ 0.87626`: `0.876` is right.
* Table 1 (p. 18), set 2, `γ = 0.3`: `CF_AB|CD` is printed `0.260`; the formula gives `0.26089`,
  which rounds to `0.261`. The minor quartets' `0.370` agrees (`0.36956`).
* Table 2 (p. 19), set 1, `γ = 0.1`: the major triplet is printed `0.401`; the formula of p. 5
  for `CF_C|AB` gives `0.40162`, which rounds to `0.402`. The minor triplets' `0.299` agrees
  (`0.29919`).
* Table 2 (p. 19), set 1, `γ = 0.3`: the minor triplets are printed `0.319`; the formula gives
  `(1 - 0.36301)/2 = 0.31849`, which rounds to `0.318`. The printed value is `(1 - 0.363)/2`,
  computed from the rounded major triplet.
* p. 5: "the minor triplets conflicting with the species tree, CA|B or AB|A": `AB|A` stands for
  `CB|A`, as the next line, `CF_CA|B = CF_CB|A`, has it.
