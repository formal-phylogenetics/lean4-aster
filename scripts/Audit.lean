module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Aster/`
-- (`Basic/`, `External/` and the paper's library), the paper's Solution in `palomar/`, and every
-- module of the libraries that this repository requires (`Phylogenetics`, `PhyloSpeciesTree`,
-- `PhyloNetwork`, `PhyloAstral`, `Astral`, `Allman2011`, `Wastral`, `AstralII`, `AstralIII`,
-- `AstralPro`, `AstralMulti`, `Caster` and `Complexity`) but the two of `Wastral` that `scripts/gen_audit.py` names in
-- `SKIP`, and no Challenge, which holds a copy of the paper's definitions. The lines are generated
-- by `scripts/gen_audit.py` from `scripts/Audit.lean.in`.
import all Aster.Bridge
import all Aster.Defs
import all Aster.Discussion
import all Aster.External.Mirarab2014.Astral
import all Aster.External.MirarabWarnow2015.Polytomies
import all Aster.External.RabieeEtAl2019.Consistency
import all Aster.External.SolisLemus2016.FourTaxa
import all Aster.External.Zhang2025.Bridge
import all Aster.External.Zhang2025.Models
import all Aster.External.Zhang2025.Pair
import all Aster.External.Zhang2025.Parameters
import all Aster.External.Zhang2025.Scoring
import all Aster.External.Zhang2025.Site
import all Aster.External.Zhang2025.Theorem1
import all Aster.External.ZhangEtAl2018.RunningTime
import all Aster.External.ZhangEtAl2020.Consistency
import all Aster.External.ZhangEtAl2020.Score
import all Aster.External.ZhangMirarab2022b.Consistency
import all Aster.External.ZhangMirarab2022b.Search
import all Aster.External.ZhangMirarab2022b.Weights
import all Aster.Framework.Consistency
import all Aster.Framework.Objective
import all Aster.Search.Algorithm
import all Aster.Search.DP
import all Aster.Search.Dominance
import all Aster.Search.NNI
import all Aster.Search.Placement
import all Aster.Tools.AstralIV
import all Aster.Tools.AstralIVFamily
import all Aster.Tools.AstralPro
import all Aster.Tools.Caster
import all Aster.Tools.Wastral
import all Aster.Solution
import all Phylogenetics
import all Phylogenetics.Coalescent.Absorption
import all Phylogenetics.Coalescent.BinaryForest
import all Phylogenetics.Coalescent.Defs
import all Phylogenetics.Coalescent.Factorization
import all Phylogenetics.Coalescent.Forest
import all Phylogenetics.Coalescent.Lump
import all Phylogenetics.Coalescent.Outcome
import all Phylogenetics.Coalescent.PMF
import all Phylogenetics.Coalescent.Relabel
import all Phylogenetics.Coalescent.Tavare
import all Phylogenetics.Coalescent.Times.DeathProcess
import all Phylogenetics.Coalescent.Times.Forest
import all Phylogenetics.Coalescent.Times.Kingman
import all Phylogenetics.Coalescent.Times.Measurable
import all Phylogenetics.Coalescent.Times.Population
import all Phylogenetics.Coalescent.Times.Sources
import all Phylogenetics.Coalescent.Times.Topology
import all Phylogenetics.Coalescent.Trace
import all Phylogenetics.Computation.Caterpillar5
import all Phylogenetics.Computation.Codes
import all Phylogenetics.Computation.Engine
import all Phylogenetics.Computation.FiveTaxa
import all Phylogenetics.Computation.FourTaxa
import all Phylogenetics.Computation.ThreeTaxa
import all Phylogenetics.Computation.Toolkit
import all Phylogenetics.ForMathlib.Algebra.BigOperators.List
import all Phylogenetics.ForMathlib.Analysis.AnalyticZeroSet
import all Phylogenetics.ForMathlib.Analysis.MatrixExponential
import all Phylogenetics.ForMathlib.Analysis.SpecialFunctions.GibbsInequality
import all Phylogenetics.ForMathlib.Combinatorics.SimpleGraph.DeleteEdges
import all Phylogenetics.ForMathlib.Data.Fin.Basic
import all Phylogenetics.ForMathlib.Data.Fin.VecNotation
import all Phylogenetics.ForMathlib.Data.Finset.Basic
import all Phylogenetics.ForMathlib.Data.Finset.Card
import all Phylogenetics.ForMathlib.Data.Matrix.Mul
import all Phylogenetics.ForMathlib.Data.Set.Card
import all Phylogenetics.ForMathlib.Logic.Relation
import all Phylogenetics.ForMathlib.MeasureTheory.CountablePiecewise
import all Phylogenetics.ForMathlib.MeasureTheory.HaarPreimage
import all Phylogenetics.ForMathlib.MeasureTheory.WithTop
import all Phylogenetics.ForMathlib.Probability.Distributions.Exponential
import all Phylogenetics.ForMathlib.Probability.Distributions.Gaussian
import all Phylogenetics.ForMathlib.Probability.Independence.Pi
import all Phylogenetics.ForMathlib.Probability.UniformOn
import all Phylogenetics.Graph.Basic
import all Phylogenetics.Graph.Blobs
import all Phylogenetics.Graph.BridgeCutLaminar
import all Phylogenetics.Graph.Connectivity
import all Phylogenetics.Graph.CutUniqueness
import all Phylogenetics.Graph.Defs
import all Phylogenetics.Graph.Degree
import all Phylogenetics.Graph.Tree
import all Phylogenetics.Hierarchy.Basic
import all Phylogenetics.Hierarchy.Counts
import all Phylogenetics.Hierarchy.Defs
import all Phylogenetics.Hierarchy.Quartets
import all Phylogenetics.Hierarchy.RootLocation
import all Phylogenetics.Hierarchy.SpeciesTree
import all Phylogenetics.MSC.Basic
import all Phylogenetics.MSC.Classify
import all Phylogenetics.MSC.Contract
import all Phylogenetics.MSC.Defs
import all Phylogenetics.MSC.History
import all Phylogenetics.MSC.Marginal
import all Phylogenetics.MSC.MultiSample
import all Phylogenetics.MSC.Relabel
import all Phylogenetics.MSC.Shapes
import all Phylogenetics.MSC.Small
import all Phylogenetics.MSC.Times.Basic
import all Phylogenetics.MSC.Times.Defs
import all Phylogenetics.MSC.Times.Marginal
import all Phylogenetics.MSC.Times.Topology
import all Phylogenetics.Models.Distribution
import all Phylogenetics.Models.Pruning
import all Phylogenetics.Models.SiteLaw
import all Phylogenetics.Models.Substitution
import all Phylogenetics.NMSC.Analytic
import all Phylogenetics.NMSC.Basic
import all Phylogenetics.NMSC.ChoiceMetric
import all Phylogenetics.NMSC.Defs
import all Phylogenetics.NMSC.DisplayedTreeModel
import all Phylogenetics.NMSC.Exchangeability
import all Phylogenetics.NMSC.Factor
import all Phylogenetics.NMSC.Generic
import all Phylogenetics.NMSC.Glue
import all Phylogenetics.NMSC.History
import all Phylogenetics.NMSC.Induced
import all Phylogenetics.NMSC.InducedAbove
import all Phylogenetics.NMSC.InducedParams
import all Phylogenetics.NMSC.InducedRestrict
import all Phylogenetics.NMSC.InducedSuppress
import all Phylogenetics.NMSC.Inheritance
import all Phylogenetics.NMSC.Level1.Arms
import all Phylogenetics.NMSC.Level1.Basic
import all Phylogenetics.NMSC.Level1.Consistency
import all Phylogenetics.NMSC.Level1.Context
import all Phylogenetics.NMSC.Level1.Cycle
import all Phylogenetics.NMSC.Level1.Defs
import all Phylogenetics.NMSC.Level1.Displays
import all Phylogenetics.NMSC.Level1.GeneTrees
import all Phylogenetics.NMSC.Level1.General
import all Phylogenetics.NMSC.Level1.MetricCycle.Basic
import all Phylogenetics.NMSC.Level1.MetricCycle.Instance
import all Phylogenetics.NMSC.Level1.MetricCycle.RationalLengths
import all Phylogenetics.NMSC.Level1.MetricCycle.Realization
import all Phylogenetics.NMSC.Level1.MetricCycle.Reflection
import all Phylogenetics.NMSC.Level1.Process
import all Phylogenetics.NMSC.Level1.Sampling
import all Phylogenetics.NMSC.Level1.Symmetry
import all Phylogenetics.NMSC.Marginal
import all Phylogenetics.NMSC.SpeciesTree
import all Phylogenetics.NMSC.Symmetry
import all Phylogenetics.NMSC.TreeCF
import all Phylogenetics.NMSC.Witness
import all Phylogenetics.Network.AncestralRestriction
import all Phylogenetics.Network.Basic
import all Phylogenetics.Network.CutHierarchy
import all Phylogenetics.Network.Cuts
import all Phylogenetics.Network.Defs
import all Phylogenetics.Network.DeletedArcs
import all Phylogenetics.Network.Induced
import all Phylogenetics.Network.InducedMetric
import all Phylogenetics.Network.Level1.CyclicOrder
import all Phylogenetics.Network.Level1.Defs
import all Phylogenetics.Network.Level1.Digraph.Basic
import all Phylogenetics.Network.Level1.Digraph.Complete
import all Phylogenetics.Network.Level1.Digraph.CompleteCycle
import all Phylogenetics.Network.Level1.Digraph.CompleteDesc
import all Phylogenetics.Network.Level1.Digraph.CompleteEmbed
import all Phylogenetics.Network.Level1.Digraph.Correspondence
import all Phylogenetics.Network.Level1.Digraph.CycleHybrid
import all Phylogenetics.Network.Level1.Digraph.Defs
import all Phylogenetics.Network.Level1.Digraph.Invariance
import all Phylogenetics.Network.Level1.Digraph.Invariant
import all Phylogenetics.Network.Level1.Digraph.InvariantCycle
import all Phylogenetics.Network.Level1.Digraph.InvariantSide
import all Phylogenetics.Network.Level1.Digraph.InvariantTree
import all Phylogenetics.Network.Level1.Digraph.OfNet
import all Phylogenetics.Network.Level1.Digraph.Sound
import all Phylogenetics.Network.Level1.LevelOne
import all Phylogenetics.Network.Level1.ToRootedNetwork
import all Phylogenetics.Network.OfHierarchy
import all Phylogenetics.Network.PendantCuts
import all Phylogenetics.Network.Quartets
import all Phylogenetics.Network.Semidirected
import all Phylogenetics.Network.TreeOfBlobs
import all Phylogenetics.Tree.AstralDP
import all Phylogenetics.Tree.Defs
import all Phylogenetics.Tree.Detach
import all Phylogenetics.Tree.FourPoint
import all Phylogenetics.Tree.GeneTree.AnchorNode
import all Phylogenetics.Tree.GeneTree.Annotate
import all Phylogenetics.Tree.GeneTree.Basic
import all Phylogenetics.Tree.GeneTree.Quartets
import all Phylogenetics.Tree.GeneTree.Timed
import all Phylogenetics.Tree.GeneTree.TimedInduce
import all Phylogenetics.Tree.GeneTree.TimedPaths
import all Phylogenetics.Tree.GeneTree.Vertices
import all Phylogenetics.Tree.Metric
import all Phylogenetics.Tree.NNI
import all Phylogenetics.Tree.NeighborJoining
import all Phylogenetics.Tree.RobinsonFoulds
import all Phylogenetics.Tree.Splice
import all Phylogenetics.Tree.Splits
import all Phylogenetics.Tree.SplitsEquivalence
import all Phylogenetics.Tree.Star
import all Phylogenetics.Tree.XTree
import all PhyloSpeciesTree
import all PhyloNetwork
import all PhyloNetwork.External.HuberEtAl2025.Theorem51
import all PhyloNetwork.External.MitchellAllmanRhodes2019.CutModel
import all PhyloNetwork.External.MitchellAllmanRhodes2019.T1Limit
import all PhyloNetwork.External.MitchellAllmanRhodes2019.T3Density
import all PhyloNetwork.External.MitchellAllmanRhodes2019.T3Limit
import all PhyloNetwork.External.MitchellAllmanRhodes2019.T3Test
import all PhyloNetwork.External.Rhodes2020.Theorem2
import all PhyloNetwork.External.SolisLemus2016.Network
import all PhyloNetwork.ForMathlib.Analysis.SpecialFunctions.EntropyExcess
import all PhyloNetwork.ForMathlib.Analysis.SpecialFunctions.Erf
import all PhyloNetwork.ForMathlib.Probability.GaussianPlane
import all PhyloNetwork.ForMathlib.Probability.GaussianStrip
import all PhyloNetwork.ForMathlib.Probability.GaussianTail
import all PhyloNetwork.ForMathlib.Probability.Transfer
import all PhyloNetwork.InducedSplits
import all PhyloNetwork.Level1Blobs
import all PhyloNetwork.Level1Blocks
import all PhyloNetwork.Level1CF
import all PhyloNetwork.NMSCChain.AtRoot
import all PhyloNetwork.NMSCChain
import all PhyloNetwork.Testing.Combining
import all PhyloNetwork.Testing.Defs
import all PhyloNetwork.Testing.IID
import all PhyloNetwork.Testing.Limits
import all PhyloNetwork.Testing.MissingTaxa
import all PhyloNetwork.Testing.Tails
import all PhyloNetwork.Testing.Trinomial.Bridge
import all PhyloNetwork.Testing.Trinomial.CLT
import all PhyloNetwork.Testing.Trinomial.Gaussian
import all PhyloNetwork.Testing.Trinomial.Statistics
import all PhyloNetwork.Testing.Trinomial.Tests
import all PhyloNetwork.Testing.Trinomial.Whiten
import all PhyloNetwork.Wedge
import all PhyloAstral
import all PhyloAstral.Dominance
import all PhyloAstral.External.SayyariMirarab2016.LocalPP
import all PhyloAstral.ForMathlib.Probability.Distributions.Beta
import all PhyloAstral.NodeDP
import all PhyloAstral.Placement
import all Astral.Approach.Coalescent
import all Astral.Approach.Hardness
import all Astral.Approach.MQSST
import all Astral.Approach.Median
import all Astral.Approach.NPHard
import all Astral.Approach.Nonbinary
import all Astral.Approach.Recursion
import all Astral.Approach.Relabel
import all Astral.Approach.RunningTime
import all Astral.Approach.Theorem1
import all Astral.Approach.Theorem2
import all Astral.Approach.Tripartitions
import all Astral.Approach.Weights
import all Astral.Basic.Finset
import all Astral.Bridge
import all Astral.Defs
import all Astral.External.Allman2011.Lemma5
import all Astral.External.Degnan2013.FourTaxa
import all Astral.External.GalilMegiddo1977.NPComplete
import all Astral.External.LafondScornavacca2019.Caterpillar
import all Astral.External.LafondScornavacca2019.Construction
import all Astral.External.LafondScornavacca2019.Counting
import all Astral.External.LafondScornavacca2019.PolyTime
import all Astral.External.LafondScornavacca2019.Reduction
import all Astral.External.LafondScornavacca2019.Threshold
import all Allman2011.AppendixA
import all Allman2011.AppendixC.Ac1Classes
import all Allman2011.AppendixC.FiveTaxa
import all Allman2011.AppendixC.Shapes
import all Allman2011.AppendixC.StarOneSplit
import all Allman2011.AppendixC.Tables
import all Allman2011.AppendixC.TwoSplits
import all Allman2011.Basic.Algebra.BigOperators.Group.List
import all Allman2011.Basic.Analysis.SpecialFunctions.Exp
import all Allman2011.Basic.Data.Fin.Basic
import all Allman2011.Basic.Data.Finset.Basic
import all Allman2011.Basic.Data.Fintype.Sigma
import all Allman2011.Basic.Data.Nat.Bitwise
import all Allman2011.Basic.Order.Interval.Finset.Nat
import all Allman2011.Bridge
import all Allman2011.Defs
import all Allman2011.Discussion
import all Allman2011.External.Cayley1857.Shapes
import all Allman2011.External.Steel1992.Quartets
import all Allman2011.External.Tavare1984.Formula
import all Allman2011.FiveTaxa.Balanced
import all Allman2011.FiveTaxa.Basic
import all Allman2011.FiveTaxa.Caterpillar
import all Allman2011.FiveTaxa.Explanations
import all Allman2011.FiveTaxa.Lemma4
import all Allman2011.FiveTaxa.Pseudocaterpillar
import all Allman2011.FourTaxa.Analysis
import all Allman2011.FourTaxa.Formulas
import all Allman2011.FourTaxa.Proposition3
import all Allman2011.Identifiability.Corollary10
import all Allman2011.Identifiability.Corollary6
import all Allman2011.Identifiability.FiveTaxa.Binary
import all Allman2011.Identifiability.FiveTaxa.Classes
import all Allman2011.Identifiability.FiveTaxa.Common
import all Allman2011.Identifiability.Lemma5
import all Allman2011.Identifiability.Proposition8
import all Allman2011.Identifiability.Quartets
import all Allman2011.Identifiability.Theorem9
import all Allman2011.Introduction.Equation1
import all Allman2011.Introduction.Proposition1
import all Allman2011.Model
import all Allman2011.Nonbinary.FourTaxa
import all Allman2011.Nonbinary.Limits
import all Allman2011.Nonbinary.Proposition11
import all Allman2011.Nonbinary.Theorem9
import all Allman2011.Nonbinary.Triples
import all Allman2011.Nonbinary.Unrooted
import all Allman2011.Rootings.Proofs
import all Allman2011.Rootings.Statements
import all Allman2011.Rootings.Support
import all Wastral.Algorithm.AstralPro2Bridge
import all Wastral.Algorithm.Consistency
import all Wastral.Algorithm.Cost
import all Wastral.Algorithm.Counters
import all Wastral.Algorithm.DAC
import all Wastral.Algorithm.DP
import all Wastral.Algorithm.GeneTreeClusters
import all Wastral.Algorithm.NaivePlacement
import all Wastral.Algorithm.Place
import all Wastral.Algorithm.Quartets
import all Wastral.Basic.Algebra.BigOperators.List
import all Wastral.Basic.Algebra.BigOperators.PowersetCard
import all Wastral.Basic.Analysis.SpecialFunctions.ExpBounds
import all Wastral.Basic.Data.List.Foldl
import all Wastral.Basic.MeasureTheory.CountablePiecewise
import all Wastral.Basic.MeasureTheory.Integral.PiFinThree
import all Wastral.Basic.MeasureTheory.Integral.SignChange
import all Wastral.Basic.MeasureTheory.IntervalIntegralParam
import all Wastral.Basic.MeasureTheory.Measure.Prod
import all Wastral.Basic.MeasureTheory.ProdDirac
import all Wastral.Basic.Probability.ConcentratedIcc
import all Wastral.Basic.Probability.Distributions.Beta
import all Wastral.Basic.Probability.Distributions.Exponential
import all Wastral.Basic.Probability.ExponentialIntegrals
import all Wastral.Basic.Probability.ExponentialMixture
import all Wastral.Basic.Probability.IdentDistrib
import all Wastral.Basic.Probability.IndepSplit
import all Wastral.Basic.Probability.LaplaceDerivative
import all Wastral.Basic.Probability.Moments.ExpNeg
import all Wastral.Basic.Probability.Moments.IntegralOfField
import all Wastral.Basic.Probability.Moments.Variance
import all Wastral.BranchSupport.Defs
import all Wastral.BranchSupport.LocalPP
import all Wastral.ChallengeBridge
import all Wastral.Defs
import all Wastral.External.BerryEsseen.Concentration
import all Wastral.External.BerryEsseen.IndicatorSolution
import all Wastral.External.BerryEsseen.Leaves
import all Wastral.External.BerryEsseen.Statement
import all Wastral.External.BerryEsseen.Uniform
import all Wastral.External.Degnan2013.FourTaxa
import all Wastral.Length.Coalescent
import all Wastral.Length.Densities
import all Wastral.Length.Evaluation
import all Wastral.Length.GeneTrees
import all Wastral.Length.HTree
import all Wastral.Length.Identities
import all Wastral.Length.MSCTimes.Forest
import all Wastral.Length.MSCTimes.GeneTree
import all Wastral.Length.MSCTimes.GoodForest
import all Wastral.Length.MSCTimes.Induce
import all Wastral.Length.MSCTimes.InducedForests
import all Wastral.Length.MSCTimes.Kingman
import all Wastral.Length.MSCTimes.Lineages
import all Wastral.Length.MSCTimes.Marginal
import all Wastral.Length.MSCTimes.Naive
import all Wastral.Length.MSCTimes.Paths
import all Wastral.Length.MSCTimes.Population
import all Wastral.Length.MSCTimes.Quartet
import all Wastral.Length.MSCTimes.QuartetForests
import all Wastral.Length.MSCTimes.QuartetSide
import all Wastral.Length.MSCTimes.Remark1
import all Wastral.Length.MSCTimes.Restrict
import all Wastral.Length.MSCTimes.Sources
import all Wastral.Length.MSCTimes.Valid
import all Wastral.Length.MSCTimes.Variable
import all Wastral.Length.MSCTimes.VariableLaw
import all Wastral.Length.Model
import all Wastral.Length.Moments
import all Wastral.Length.Proposition2
import all Wastral.Length.Proposition3.AeFacts
import all Wastral.Length.Proposition3.Balanced
import all Wastral.Length.Proposition3.Caterpillar
import all Wastral.Length.Proposition3.Explicit
import all Wastral.Length.Proposition3.Join
import all Wastral.Length.Proposition3.Measurable
import all Wastral.Length.Proposition3.PickSymmetry
import all Wastral.Length.Proposition3.Rates
import all Wastral.Length.Proposition3.SymAlternatives
import all Wastral.Length.Proposition3.SymBalanced
import all Wastral.Length.Proposition3.SymCaterpillar
import all Wastral.Length.Proposition3.Weights
import all Wastral.Length.Proposition3
import all Wastral.Length.Remark1
import all Wastral.Length.Sources
import all Wastral.Length.Symmetry
import all Wastral.Length.Theorem2
import all Wastral.Length.TimedTree
import all Wastral.Score.Bridge
import all Wastral.Score.Condition6
import all Wastral.Score.Defs
import all Wastral.Score.Quartets
import all Wastral.Support.Consistency
import all Wastral.Support.Figure1
import all Wastral.Support.Model
import all Wastral.Support.Necessity
import all Wastral.Support.Remark1
import all Wastral.Support.Theorem1
import all AstralII.Background.Score
import all AstralII.Background.Theorem1
import all AstralII.Background.Tripartitions
import all AstralII.Bridge
import all AstralII.Defs
import all AstralII.External.Allman2011.FourTaxa
import all AstralII.External.Mirarab2014.Theorems
import all AstralII.External.Mirarab2014.Tripartitions
import all AstralII.Method.Additions
import all AstralII.Method.Consensus
import all AstralII.Method.Consistency
import all AstralII.Method.Polytomies
import all AstralII.Method.Resolve
import all AstralII.Method.RunningTime
import all AstralII.Method.Similarity
import all AstralII.Method.Upgma
import all AstralII.Method.Weight
import all AstralII.Trees
import all AstralIII.AlphaPruning
import all AstralIII.AlphaTrimming
import all AstralIII.AlphaTrimmingCode
import all AstralIII.Background
import all AstralIII.Bridge
import all AstralIII.Defs
import all AstralIII.Evaluation
import all AstralIII.External.Allman2011.FourTaxa
import all AstralIII.External.KaneTao2017.Defs
import all AstralIII.External.KaneTao2017.Sharpness
import all AstralIII.External.KaneTao2017.Theorem1
import all AstralIII.External.Mirarab2014.Results
import all AstralIII.External.MirarabWarnow2015.WeightFormula
import all AstralIII.Notation
import all AstralIII.Polytomies
import all AstralIII.Polytree
import all AstralIII.RunningTime
import all AstralIII.SearchSpace
import all AstralIII.Trees
import all AstralIII.Trimming
import all AstralPro.Algorithm.Claim2
import all AstralPro.Algorithm.DP
import all AstralPro.Algorithm.RunningTime
import all AstralPro.Algorithm.SearchSpace
import all AstralPro.Algorithm.TagAndRoot
import all AstralPro.Algorithm.Theorem1
import all AstralPro.Algorithm.TreeWeight
import all AstralPro.Bridge
import all AstralPro.Consistency.MSC
import all AstralPro.Defs
import all AstralPro.Examples.Decide
import all AstralPro.Examples.Dependence
import all AstralPro.Examples.Figures
import all AstralPro.External.LafondScornavacca2019.NPHard
import all AstralPro.External.ZhangEtAl2018.PartitionBound
import all AstralPro.GDL.Law
import all AstralPro.GDL.Model
import all AstralPro.GDL.Prop3
import all AstralPro.GDL.Quiet
import all AstralPro.GDL.Rooting
import all AstralPro.GDL.Theorem2
import all AstralPro.Hardness.PolyTime
import all AstralPro.Hardness
import all AstralPro.LocalPP
import all AstralPro.Rooting.Claim1
import all AstralPro.Rooting.Outputs
import all AstralPro.Score.AnchorLCA
import all AstralPro.Score.Defs
import all AstralPro.Score.Lemma2
import all AstralPro.Score.Lemmas
import all AstralPro.Score.Loci
import all AstralPro.Score.Quartets
import all AstralMulti.Background
import all AstralMulti.BranchLength
import all AstralMulti.Bridge
import all AstralMulti.Consistency
import all AstralMulti.DefaultMode
import all AstralMulti.Defs
import all AstralMulti.Evaluation
import all AstralMulti.Examples
import all AstralMulti.Extend
import all AstralMulti.External.Allman2011.Extend
import all AstralMulti.External.Allman2011.FourTaxa
import all AstralMulti.External.Allman2011.Quartets
import all AstralMulti.External.Mirarab2014.Consistency
import all AstralMulti.External.Mirarab2014.Lemma1
import all AstralMulti.External.SayyariMirarab2016.BranchLength
import all AstralMulti.Figure1
import all AstralMulti.Introduction
import all AstralMulti.Model
import all AstralMulti.QuartetScore
import all AstralMulti.Recursion
import all AstralMulti.SearchSpace
import all Caster.Basic.MatrixExp
import all Caster.Basic.MeasureTheory.CloseLaws
import all Caster.Bridge
import all Caster.BridgeData
import all Caster.BridgeTrees
import all Caster.Consistency
import all Caster.ConsistencyAux
import all Caster.Cost
import all Caster.DAC
import all Caster.Defs
import all Caster.Examples
import all Caster.External.Astral.Quartet
import all Caster.External.KemenySnell1976.Lumpability
import all Caster.FigS1
import all Caster.Foundations.SiteLaw
import all Caster.Foundations.SiteLawAux
import all Caster.Foundations.Substitution
import all Caster.Hudson.AtomAssembly
import all Caster.Hudson.AtomCfg
import all Caster.Hudson.AtomDecomp
import all Caster.Hudson.AtomFK
import all Caster.Hudson.AtomFKChain
import all Caster.Hudson.AtomKill
import all Caster.Hudson.AtomLocal
import all Caster.Hudson.AtomMerge
import all Caster.Hudson.AtomPeel
import all Caster.Hudson.AtomPersist
import all Caster.Hudson.AtomProfile
import all Caster.Hudson.AtomQuartet
import all Caster.Hudson.AtomRoot
import all Caster.Hudson.AtomTiling
import all Caster.Hudson.AtomTree
import all Caster.Hudson.Clocks
import all Caster.Hudson.Close
import all Caster.Hudson.Consistency
import all Caster.Hudson.Equilibrium
import all Caster.Hudson.Genome
import all Caster.Hudson.Kingman
import all Caster.Hudson.Marginal
import all Caster.Hudson.Measurable
import all Caster.Hudson.Model
import all Caster.Hudson.PairCanon
import all Caster.Hudson.PairDecode
import all Caster.Hudson.PairGenome
import all Caster.Hudson.PairLump
import all Caster.Hudson.PairMarginal
import all Caster.Hudson.PairPopulation
import all Caster.Hudson.PairSteps
import all Caster.Hudson.PairTree
import all Caster.Hudson.PairUnit.Bridge
import all Caster.Hudson.PairUnit.BridgeH3
import all Caster.Hudson.PairUnit.Chain
import all Caster.Hudson.PairUnit.Generator
import all Caster.Hudson.PairUnit.Internal
import all Caster.Hudson.PairUnit.Limit
import all Caster.Hudson.PairUnit.Lumped
import all Caster.Hudson.PairUnit.Lumping
import all Caster.Hudson.PairUnit.Margin
import all Caster.Hudson.PairUnit.MarginLimit
import all Caster.Hudson.PairUnit.Offset
import all Caster.Hudson.PairUnit.Operators
import all Caster.Hudson.PairUnit.Premise
import all Caster.Hudson.PairUnit.StepApprox
import all Caster.Hudson.PairUnit.StepField
import all Caster.Hudson.PairUnitHudson
import all Caster.Hudson.PairsEquilibrium
import all Caster.Hudson.PairsKernel
import all Caster.Hudson.PairsPopulation
import all Caster.Hudson.PairsSteps
import all Caster.Hudson.PairsTree
import all Caster.Hudson.Population
import all Caster.Hudson.QuartetDist
import all Caster.Hudson.Sources
import all Caster.Hudson.Steps
import all Caster.Hudson.Tree
import all Caster.Hudson.Valid
import all Caster.Linkage
import all Caster.Measurability
import all Caster.Model
import all Caster.Models
import all Caster.MultiSite
import all Caster.Prop2
import all Caster.Scoring
import all Caster.Search
import all Caster.SearchAux
import all Caster.Switching.Core
import all Caster.Switching.Degenerate
import all Caster.Switching.Gene
import all Caster.Switching.PerTree
import all Caster.Switching.Rules
import all Caster.Switching.Score
import all Caster.Switching.TreeLaw
import all Caster.Switching
import all Caster.Weights
import all Complexity
import all Complexity.CyclicOrdering.Basic
import all Complexity.CyclicOrdering.Bridge
import all Complexity.CyclicOrdering.Defs
import all Complexity.CyclicOrdering.GalilMegiddo.Gadget
import all Complexity.CyclicOrdering.GalilMegiddo.NPComplete
import all Complexity.CyclicOrdering.GalilMegiddo.Reduction
import all Complexity.CyclicOrdering.Problem
import all Complexity.CyclicOrdering.Statement
import all Complexity.SAT.Defs

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every claim of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result and of every result from prior work to
`.lake/route_deps.tsv`: the other such results that its proof uses, found by following the proof
through the library's helper lemmas and stopping at those results, together with the label that the
result's docstring names in backticks. `route_check.py` (in the skill's `scripts/`) compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

To adapt: generate the `import all` lines, fill in the three lists, and set `isLibraryModule`:
with one paper, every module under the root `PaperName` but the Challenge; with several, the root
`ProjectName` and each paper's Solution module.
Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("ASTRAL, four-taxon theorem", ``External.Mirarab2014.thm2_quartet),
   ("ASTRAL, margins", ``External.Mirarab2014.thm2_margin),
   ("ASTRAL, Thm 2 exact", ``External.Mirarab2014.thm2_exact),
   ("ASTRAL, Thm 2 default", ``External.Mirarab2014.thm2_default),
   ("ASTRAL, weights W", ``External.Mirarab2014.supp_W),
   ("Solís-Lemus 2016, CF", ``External.SolisLemus2016.cf_abcd),
   ("Solís-Lemus 2016, anomaly", ``External.SolisLemus2016.anomaly_displayCF),
   ("CASTER, F84 expected weight", ``External.Zhang2025.f84_expected_true),
   ("CASTER, F84 alternatives", ``External.Zhang2025.f84_expected_alt),
   ("CASTER, F84 gap", ``External.Zhang2025.f84_expected_lt),
   ("CASTER, Fig. 1D printed", ``External.Zhang2025.printed_not_consistent),
   ("CASTER, JC69 gap", ``External.Zhang2025.jc69_expected_gap),
   ("CASTER, LM pairs", ``External.Zhang2025.pair_expected_LM),
   ("CASTER, TN93 in LM1", ``External.Zhang2025.isLM_RY_of_isTN93),
   ("CASTER, F84 in TN93", ``External.Zhang2025.isTN93_of_isF84),
   ("CASTER, F81 in LM", ``External.Zhang2025.isLM_of_isF81),
   ("CASTER, K81 in LM", ``External.Zhang2025.isLM_of_isK81),
   ("CASTER, F84 forward eq.", ``External.Zhang2025.hasDerivAt_f84),
   ("CASTER, Prop 1, sites", ``External.Zhang2025.caster_prop1_site),
   ("CASTER, Prop 1, pairs", ``External.Zhang2025.caster_prop1_pair),
   ("CASTER, Thm 1, sites", ``External.Zhang2025.caster_theorem1_site),
   ("CASTER, Thm 1, pairs", ``External.Zhang2025.caster_theorem1_pair),
   ("CASTER, several sites per gene", ``External.Zhang2025.caster_multiSite_consistent),
   ("CASTER, Eq. S7", ``External.Zhang2025.caster_eq_S7),
   ("CASTER, Eq. S8", ``External.Zhang2025.caster_eq_S8),
   ("CASTER, Eq. S9", ``External.Zhang2025.caster_eq_S9),
   ("CASTER, Eq. S10", ``External.Zhang2025.caster_eq_S10),
   ("CASTER, Eq. S10, LM2 and LM3", ``External.Zhang2025.caster_eq_S10_lm23),
   ("CASTER, LM1 parameters", ``External.Zhang2025.caster_lm1_params),
   ("CASTER, LM2 and LM3 parameters", ``External.Zhang2025.caster_lm23_params),
   ("wASTRAL, special weights", ``External.ZhangMirarab2022b.hybrid_special),
   ("wASTRAL, unweighted is ASTRAL", ``External.ZhangMirarab2022b.score_unweighted),
   ("wASTRAL, Thm 3", ``External.ZhangMirarab2022b.thm3),
   ("wASTRAL, Thm 4", ``External.ZhangMirarab2022b.thm4),
   ("wASTRAL, Thm 4, weightings", ``External.ZhangMirarab2022b.thm4_weighting),
   ("wASTRAL, Prop 4", ``External.ZhangMirarab2022b.prop4),
   ("wASTRAL, Thm 5", ``External.ZhangMirarab2022b.thm5),
   ("wASTRAL, Thm 6", ``External.ZhangMirarab2022b.thm6),
   ("wASTRAL, Thm 1", ``External.ZhangMirarab2022b.thm1_consistency),
   ("wASTRAL, strict D", ``External.ZhangMirarab2022b.consistent_DStrict),
   ("wASTRAL, Rem 1, support", ``External.ZhangMirarab2022b.rem1_support),
   ("wASTRAL, Rem 2, support", ``External.ZhangMirarab2022b.rem2_support),
   ("wASTRAL, Rem 1, naive", ``External.ZhangMirarab2022b.rem1_mscNaive),
   ("wASTRAL, Rem 2, naive", ``External.ZhangMirarab2022b.rem2_mscNaive),
   ("wASTRAL, Rem 1, variable", ``External.ZhangMirarab2022b.rem1_mscVariable),
   ("wASTRAL, Rem 2, variable", ``External.ZhangMirarab2022b.rem2_mscVariable),
   ("ASTRAL-Pro, Prop 1", ``External.ZhangEtAl2020.prop1),
   ("ASTRAL-Pro, Prop 1, unrooted", ``External.ZhangEtAl2020.prop1_unrooted),
   ("ASTRAL-Pro, Lemma 2", ``External.ZhangEtAl2020.lemma2),
   ("ASTRAL-Pro, Lemma 4", ``External.ZhangEtAl2020.lemma4),
   ("ASTRAL-Pro, w_pro", ``External.ZhangEtAl2020.wProNode_eq),
   ("ASTRAL-Pro, Thm 1", ``External.ZhangEtAl2020.thm1),
   ("ASTRAL-Pro, single-copy score", ``External.ZhangEtAl2020.plScore_eq_score),
   ("ASTRAL-Pro, Claim 2", ``External.ZhangEtAl2020.claim2),
   ("ASTRAL-Pro, Prop 3", ``External.ZhangEtAl2020.prop3),
   ("ASTRAL-Pro, Thm 2", ``External.ZhangEtAl2020.thm2),
   ("ASTRAL-Pro, Thm 2, returns", ``External.ZhangEtAl2020.thm2_returns),
   ("ASTRAL-Pro, MSC single-copy", ``External.ZhangEtAl2020.consistent_msc),
   ("ASTRAL-III, |X|", ``External.ZhangEtAl2018.X_linear),
   ("ASTRAL-III, D", ``External.ZhangEtAl2018.D_linear),
   ("ASTRAL-III, Thm 1", ``External.ZhangEtAl2018.thm1),
   ("ASTRAL-III, Thm 1, default", ``External.ZhangEtAl2018.thm1_default),
   ("ASTRAL-III, Thm 1, nk", ``External.ZhangEtAl2018.thm1_nk),
   ("ASTRAL-III, Thm 1, search", ``External.ZhangEtAl2018.thm1_enumeration),
   ("ASTRAL-II, polytomies", ``External.MirarabWarnow2015.poly_weight),
   ("ASTRAL-multi, consistency", ``External.RabieeEtAl2019.multi_consistent),
   ("ASTRAL-multi, default mode", ``External.RabieeEtAl2019.multi_consistent_default)]

/-- The claims of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("intro:quartets", ``Aster.card_quartets),
   ("intro:quartets, sum", ``Aster.quartetSupport_eq_sum_quartets),
   ("intro:consistent-sum, max", ``Aster.quartetSupport_lt_of_dominates),
   ("intro:consistent-sum", ``Aster.IsQuartetConsistent.tendsto_optimal),
   ("intro:consistent-sum, iid", ``Aster.isQuartetConsistent_of_iid),
   ("intro:consistent-sum, ASTRAL", ``Aster.astral_isQuartetConsistent),
   ("intro:consistent-sum, CASTER", ``Aster.caster_tendsto_optimal),
   ("intro:consistent-sum, wASTRAL-s", ``Aster.wastral_support_isQuartetConsistent),
   ("intro:consistent-sum, wASTRAL-s, search", ``Aster.wastral_consistent_support),
   ("intro:consistent-sum, wASTRAL-bl", ``Aster.wastral_length_isQuartetConsistent),
   ("intro:consistent-sum, wASTRAL-bl, search", ``Aster.wastral_consistent_length),
   ("intro:consistent-sum, wASTRAL-bl, rates", ``Aster.wastral_length_variable_isQuartetConsistent),
   ("intro:consistent-sum, wASTRAL-bl, rates, search", ``Aster.wastral_consistent_length_variable),
   ("intro:consistent-sum, ASTRAL-Pro, GDL", ``Aster.astralpro_consistency_gdl),
   ("intro:consistent-sum, ASTRAL-Pro, MSC", ``Aster.astralpro_consistency_msc),
   ("intro:no-enumeration", ``Aster.two_mul_quartetSupport_eq_sum_nodes),
   ("intro:no-enumeration, ASTRAL", ``Aster.astral_score_from_gene_tree_nodes),
   ("intro:no-enumeration, ASTRAL-Pro", ``Aster.astralpro_score_from_nodes),
   ("intro:no-enumeration, CASTER", ``Aster.caster_score_from_counters),
   ("aster:same-strategy", ``Aster.astral_score_eq),
   ("aster:same-strategy, wASTRAL", ``Aster.wastral_score_eq),
   ("aster:same-strategy, ASTRAL-IV", ``Aster.astraliv_score_eq),
   ("aster:same-strategy, wASTRAL's search", ``Aster.aster_search_eq),
   ("aster:placement", ``Phylogenetics.IsBinaryClusterTree.place),
   ("aster:placement, any order", ``Aster.exists_isGreedyTree),
   ("aster:placement, optimal", ``Aster.aster_placement_optimal),
   ("aster:placement, wASTRAL's rounds", ``Aster.aster_placement_round),
   ("aster:nni", ``Phylogenetics.IsBinaryTree.nni),
   ("aster:nni, stops", ``Aster.exists_isNNIImprovement_isNNILocalOptimum),
   ("aster:dp", ``Aster.aster_dp),
   ("aster:dp, search", ``Aster.aster_search),
   ("aster:dp, runs", ``Aster.exists_aster_run),
   ("aster:dp, dominance", ``Aster.isAsterOutput_eq_of_dominates),
   ("aster:dp, consistent", ``Aster.IsQuartetConsistent.tendsto_aster_output),
   ("aster:dp, ASTRAL", ``Aster.astral_tendsto_aster_output),
   ("aster:dac", ``Aster.aster_dac),
   ("astraliv:consistency", ``Aster.astraliv_consistency),
   ("astraliv:multi", ``Aster.astraliv_multi),
   ("astraliv:linear", ``Aster.astraliv_linear_in_genes),
   ("astraliv:linear, ASTRAL-III", ``Aster.astral3_running_time),
   ("astraliv:linear, ASTRAL-III in k", ``Aster.astral3_running_time_k),
   ("sec-wastral:weights", ``Aster.wastral_weights),
   ("astralpro:score", ``Aster.sqClassesOn_disjoint),
   ("astralpro:aster", ``Aster.plScore_eq_quartetSupport),
   ("astralpro:aster, optimum", ``Aster.isMLQSTOptimal_iff_isWQCOptimal),
   ("astralpro:aster, search", ``Aster.astralpro_aster_search),
   ("astralpro:single-copy", ``Aster.astralpro_single_copy),
   ("astralpro:polytomies", ``Aster.astraliv_polytomies),
   ("sec-caster:quartet-sum", ``Aster.casterScore_eq_sum_quartets),
   ("sec-caster:consistent, sec-caster:site", ``Aster.caster_site_consistent),
   ("sec-caster:pair", ``Aster.caster_pair_consistent),
   ("sec-caster:pair, LM1 and TN93", ``External.Zhang2025.exists_isLM_RY_not_isTN93),
   ("sec-caster:general", ``External.Zhang2025.isLM_RY_of_isF84),
   ("disc:central", ``Aster.central_theorem),
   ("disc:gene-flow", ``Aster.central_theorem_fails_under_gene_flow)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Aster/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``AsterChallenge.card_quartets, ``AsterChallenge.existsUnique_displays,
   ``AsterChallenge.quartetSupport_lt_of_dominates, ``AsterChallenge.tendsto_optimal,
   ``AsterChallenge.isQuartetConsistent_of_iid, ``AsterChallenge.aster_search,
   ``AsterChallenge.exists_isInitialTree, ``AsterChallenge.exists_aster_run,
   ``AsterChallenge.eq_of_dominates_of_initial, ``AsterChallenge.isAsterOutput_eq_of_dominates,
   ``AsterChallenge.tendsto_aster_output, ``AsterChallenge.score_self]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `PaperName` (`Basic/`, `External/`,
the paper's library and the Solution), but not the Challenge. With several papers, under the root
`ProjectName` or a paper's Solution:
`` (`ProjectName).isPrefixOf m || [`PaperA.Solution, `PaperB.Solution].contains m ``. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`Aster).isPrefixOf m && m != `Aster.Challenge

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. An external result may be declared in a
library that this repository requires (`External.Mirarab2014.supp_W`, in lean4-astral-ii). `deps`
caches the constants of the library, and the external results, that each constant uses, across
calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter fun d => library.contains d || externals.contains d
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := (paperResults ++ externalResults).foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults ++ externalResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
