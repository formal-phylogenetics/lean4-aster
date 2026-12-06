module

public import Aster.External.Mirarab2014.Astral
public import Aster.External.SolisLemus2016.FourTaxa

/-!
# The central theorem, and gene flow

Zhang, Nielsen, Mirarab 2025, Discussion: "A significant limitation of all the tools integrated so
far is that none model gene flow and hybridization. In fact, the central theorem underpinning all
of them, matching of the quartet species tree and the most frequent quartet gene tree, does not
hold true for some gene flow scenarios (Solís-Lemus et al. 2016)."

* `central_theorem` (`disc:central`): under the multispecies coalescent on a binary species tree,
  each quartet tree of the species tree is strictly more probable, as the quartet tree of a gene
  tree, than either alternative (Allman, Degnan, Rhodes 2011; Degnan 2013;
  `External.Mirarab2014.thm2_quartet`);
* `central_theorem_fails_under_gene_flow` (`disc:gene-flow`): under the network multispecies
  coalescent, on the network of Solís-Lemus, Yang, Ané 2016, Fig. 1, with less than half of the
  genes inherited through the gene flow, the quartet tree of the major tree is strictly less
  probable than each alternative (`External.SolisLemus2016.anomaly_displayCF`).

The two statements use the same quantity, `displayCF` of the distribution of gene trees: the
probability that a gene tree displays a quartet tree.
-/

@[expose] public noncomputable section

namespace Aster

open Finset Phylogenetics

/-- **The central theorem** (`disc:central`): under the multispecies coalescent on a binary species
tree `σ`, each quartet tree `s` of `σ` is strictly more probable, as the quartet tree of a gene
tree, than either alternative `r` on its four species. -/
theorem central_theorem {X : Type*} [Fintype X] [DecidableEq X] {σ : SpeciesTree X}
    (hσ : σ.IsBinary) {s r : QuartetTree X} (hs : Displays (unroot σ.clusters) s)
    (hr : r ∈ s.alternatives) :
    displayCF (σ.rootedDist id) unroot r < displayCF (σ.rootedDist id) unroot s :=
  External.Mirarab2014.thm2_quartet hσ hs hr

open External.SolisLemus2016 in
/-- **The central theorem fails under gene flow** (`disc:gene-flow`). On the network of Solís-Lemus,
Yang, Ané 2016, Fig. 1 (`cycleNet`), with valid parameters under which less than half of the genes
come through the gene flow (`slMetric`), under the network multispecies coalescent with
independent inheritance, the major tree (`majorChoice`) displays `AB|CD`, and each alternative is
strictly more probable than `AB|CD` as the quartet tree of a gene tree. -/
theorem central_theorem_fails_under_gene_flow :
    cycleNet.IsMetric slMetric ∧ slMetric.inheritance .hy < 1 / 2 ∧
      Displays (cycleNet.displayedSides majorChoice) FinFour.abcd ∧
      ∀ r ∈ FinFour.abcd.alternatives,
        displayCF (geneTreeDist cycleNet slMetric 0) unroot FinFour.abcd <
          displayCF (geneTreeDist cycleNet slMetric 0) unroot r :=
  anomaly_displayCF

end Aster
