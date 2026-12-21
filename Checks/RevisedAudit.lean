/- SPDX-License-Identifier: Apache-2.0 -/
module

import Lean
-- Load every project module at the private level. A single import of
-- an umbrella module would hide private lemmas in its dependencies.
import all AllowedBackend
import all Ascent
import all Backend
import all BlockBackend
import all BlockExpansion
import all CapacityGraph
import all ChoosePair
import all Components
import all ContractionBackend
import all Descent
import all EarLoop
import all EndpointBackend
import all EvenSolver
import all Expansion
import all ExpansionBackend
import all FlexBackend
import all FlexEndpoint
import all FlexLoop
import all FourCut
import all HalfDecode
import all HalfLoop
import all HalfSolver
import all HalfState
import all Incidence
import all Input
import all JoinBackend
import all LabelsBackend
import all LocalGraph
import all MAP.AllSupports
import all MAP.Allowed
import all MAP.Assembly
import all MAP.Assignment
import all MAP.Attach
import all MAP.AttachmentArcs
import all MAP.AttachmentArm
import all MAP.AttachmentBudget
import all MAP.AttachmentBuy
import all MAP.AttachmentCorners
import all MAP.AttachmentCuts
import all MAP.AttachmentFull
import all MAP.AttachmentGraph
import all MAP.AttachmentGraphFree
import all MAP.AttachmentGraphFull
import all MAP.AttachmentGraphMatching
import all MAP.AttachmentGraphOptima
import all MAP.AttachmentGraphPaid
import all MAP.AttachmentGraphShore
import all MAP.AttachmentLifting
import all MAP.AttachmentNetwork
import all MAP.AttachmentPrices
import all MAP.AttachmentProjection
import all MAP.AttachmentRatio
import all MAP.AttachmentRows
import all MAP.AttachmentShade
import all MAP.AttachmentThreshold
import all MAP.BaseCase
import all MAP.BasicPoint
import all MAP.BasicPointCore
import all MAP.BasicPointDirection
import all MAP.BlockComponent
import all MAP.BlockPayment
import all MAP.Blocks
import all MAP.BoundaryPairs
import all MAP.BoundedPrices
import all MAP.BoundedRound
import all MAP.BoundedRoundCore
import all MAP.BoundedRoundHalf
import all MAP.BoxRepair
import all MAP.BridgeComponents
import all MAP.BridgeRank
import all MAP.BridgeRows
import all MAP.Caterpillar
import all MAP.Charge
import all MAP.ClassEar
import all MAP.ClassPath
import all MAP.CliqueLift
import all MAP.CloneHall
import all MAP.CommonLink
import all MAP.CompressLaw
import all MAP.ConfinedCut
import all MAP.ConfinedCycle
import all MAP.ContactBlock
import all MAP.Contacts
import all MAP.ContractEndpoint
import all MAP.Contraction
import all MAP.Cost
import all MAP.CriticalCost
import all MAP.CutBasis
import all MAP.CutBasisCore
import all MAP.CycleAlternating
import all MAP.CycleAsymptotic
import all MAP.CycleBuy
import all MAP.CycleBuyBound
import all MAP.CycleBuyCuts
import all MAP.CycleBuyLinks
import all MAP.CycleBuyPoints
import all MAP.CycleContract
import all MAP.CycleContractLift
import all MAP.CycleCounts
import all MAP.CycleDegrees
import all MAP.CycleEar
import all MAP.CycleJoin
import all MAP.CycleJoinCapacity
import all MAP.CycleJoinCore
import all MAP.CycleJoinMass
import all MAP.CycleJoinPrice
import all MAP.CycleJoinReduction
import all MAP.CycleNoShort
import all MAP.CycleOmitted
import all MAP.CyclePacking
import all MAP.CyclePieces
import all MAP.CycleProtect
import all MAP.CycleSavings
import all MAP.CycleShort
import all MAP.CycleSums
import all MAP.CycleSumsBase
import all MAP.Deletion
import all MAP.DiscardSolver
import all MAP.DoubleCut
import all MAP.EarDecomposition
import all MAP.EarPayment
import all MAP.EarToMatching
import all MAP.EightPairs
import all MAP.Elementary
import all MAP.ElementaryBarrier
import all MAP.ElementaryCore
import all MAP.Endpoint
import all MAP.EndpointCharge
import all MAP.EndpointComponent
import all MAP.EvenCuts
import all MAP.EvenPrism
import all MAP.EvenRounding
import all MAP.Expose
import all MAP.ExtensionSolvers
import all MAP.Extensions
import all MAP.FirstCycle
import all MAP.FirstCycleCount
import all MAP.FirstCycleGraph
import all MAP.FirstPayment
import all MAP.FirstPaymentEars
import all MAP.FirstPaymentTough
import all MAP.FixedLift
import all MAP.Flexibility
import all MAP.ForestBound
import all MAP.ForestBudget
import all MAP.ForestCopies
import all MAP.ForestCore
import all MAP.ForestDecomposition
import all MAP.ForestEars
import all MAP.ForestEndpoint
import all MAP.ForestLift
import all MAP.ForestLiftCore
import all MAP.ForestLiftCut
import all MAP.ForestLiftFree
import all MAP.ForestLimit
import all MAP.ForestParameters
import all MAP.ForestPaths
import all MAP.ForestPeel
import all MAP.ForestProjection
import all MAP.ForestReduction
import all MAP.ForestRoots
import all MAP.ForestScaleRound
import all MAP.ForestScales
import all MAP.ForestScatter
import all MAP.ForestStrict
import all MAP.ForestStrictSharp
import all MAP.ForestSuppressed
import all MAP.ForestThreshold
import all MAP.ForestToughness
import all MAP.Gallai
import all MAP.GallaiConnected
import all MAP.GapFormula
import all MAP.GapSequence
import all MAP.Half
import all MAP.HalfBound
import all MAP.Hall
import all MAP.HeavyBoundary
import all MAP.Induced
import all MAP.IntervalOrder
import all MAP.IntervalRuns
import all MAP.IntervalSaving
import all MAP.IntervalSolver
import all MAP.Iteration
import all MAP.Jain
import all MAP.JainCount
import all MAP.JainStep
import all MAP.JoinBasic
import all MAP.JoinCost
import all MAP.JoinDominant
import all MAP.JoinDominantContract
import all MAP.JoinDominantCore
import all MAP.JoinDominantGlue
import all MAP.JoinDominantLeaf
import all MAP.JoinDominantLocal
import all MAP.JoinDominantOdd
import all MAP.JoinExtract
import all MAP.LaminarBasis
import all MAP.LaminarBasisCore
import all MAP.LaminarCharge
import all MAP.LaminarCount
import all MAP.LaminarCover
import all MAP.LawDenominator
import all MAP.LawEncoding
import all MAP.LawEncodingBasis
import all MAP.LawEncodingCore
import all MAP.Lift
import all MAP.LiftGraph
import all MAP.LiftRun
import all MAP.LiftRuns
import all MAP.LiftSpace
import all MAP.LocalTwins
import all MAP.LowerConnected
import all MAP.LowerCost
import all MAP.LowerGraph
import all MAP.LowerOpt
import all MAP.LowerRows
import all MAP.LowerSimple
import all MAP.LowerSufficient
import all MAP.LowerToggle
import all MAP.LowerTriangles
import all MAP.MainBound
import all MAP.MarkedCuts
import all MAP.Mass
import all MAP.Matching
import all MAP.Merge
import all MAP.MergeExposure
import all MAP.MergeLift
import all MAP.MergePath
import all MAP.MergeUnused
import all MAP.MinimalShore
import all MAP.Near
import all MAP.Nested
import all MAP.OddCycle
import all MAP.OddEar
import all MAP.OptimalSaving
import all MAP.PairCoverage
import all MAP.PerfectLift
import all MAP.PerfectProjection
import all MAP.PerfectReduction
import all MAP.PerfectRepair
import all MAP.PerfectSize
import all MAP.PerfectSplit
import all MAP.PositiveSupport
import all MAP.PrefixPrices
import all MAP.Prescribe
import all MAP.Preserve
import all MAP.Prism
import all MAP.Promote
import all MAP.Protection
import all MAP.Quarter
import all MAP.Realize
import all MAP.Reassign
import all MAP.Recurrence
import all MAP.Recursion
import all MAP.Regions
import all MAP.Repair
import all MAP.Residual
import all MAP.Restart
import all MAP.RestartMap
import all MAP.RevAppCycles
import all MAP.RevAppDeletion
import all MAP.RevAppJoin
import all MAP.RevAppRepair
import all MAP.RevCompress
import all MAP.RevCompressCard
import all MAP.RevCompressMatching
import all MAP.RevContacts
import all MAP.RevCount
import all MAP.RevCountBasic
import all MAP.RevEarBasic
import all MAP.RevEarBudget
import all MAP.RevEarMinimum
import all MAP.RevEarProject
import all MAP.RevExchange
import all MAP.RevExchangeAllowed
import all MAP.RevExchangeCertificate
import all MAP.RevExchangeCharge
import all MAP.RevExchangeFlexibility
import all MAP.RevExchangeRun
import all MAP.RevHalfMove
import all MAP.RevHalfPairs
import all MAP.RevHalfRun
import all MAP.RevHalfSlack
import all MAP.RevLift
import all MAP.RevLiftGraph
import all MAP.RevLiftLocal
import all MAP.RevLiftSuffix
import all MAP.RevLowerAttachment
import all MAP.RevLowerBound
import all MAP.RevLowerStars
import all MAP.RevLowerWeights
import all MAP.RevPayment
import all MAP.RevPotential
import all MAP.Revisions
import all MAP.RootAssignment
import all MAP.RoundIso
import all MAP.RoundMove
import all MAP.RoundRun
import all MAP.Saturation
import all MAP.SavingAlgebra
import all MAP.SavingBound
import all MAP.SavingRecursion
import all MAP.SavingStep
import all MAP.SectorRefine
import all MAP.Segment
import all MAP.SegmentChains
import all MAP.SegmentCount
import all MAP.SegmentCuts
import all MAP.SegmentMass
import all MAP.SegmentRank
import all MAP.SegmentWhole
import all MAP.Separator
import all MAP.SeparatorChoice
import all MAP.SharpCharge
import all MAP.SharpChargeN
import all MAP.SharpHit
import all MAP.SharpHitBlocks
import all MAP.SharpHitCore
import all MAP.SharpSparse
import all MAP.SharperQuarter
import all MAP.SimpleGap
import all MAP.SingleSector
import all MAP.SingletonRank
import all MAP.SparseAverage
import all MAP.SparseAverageCore
import all MAP.SparseBound
import all MAP.SparseCharge
import all MAP.SparseChargeCount
import all MAP.SparseCore
import all MAP.SparseCuts
import all MAP.SparseCutsCore
import all MAP.SparseHit
import all MAP.SparseLimit
import all MAP.SparseRegion
import all MAP.SparseRound
import all MAP.SparseRoundAux
import all MAP.SparseSequence
import all MAP.SparseWindow
import all MAP.Spec
import all MAP.Split
import all MAP.SplitPath
import all MAP.SplitRuns
import all MAP.Structure
import all MAP.ThreeSectors
import all MAP.TightHalf
import all MAP.TightRows
import all MAP.TightRowsCore
import all MAP.ToughGraph
import all MAP.TwoForests
import all MAP.TwoPriceSavings
import all MAP.TwoPriceSolver
import all MAP.TwoPrices
import all MAP.UniformGap
import all MAP.UniformHalf
import all MAP.UniformQuarter
import all MAP.UniformQuarterSolver
import all MAP.UniformRuns
import all MAP.UniformSolver
import all MAP.Unused
import all MAP.Visited
import all MAP.WeightedArms
import all MAP.WeightedBipartite
import all MAP.WeightedBridges
import all MAP.WeightedColoring
import all MAP.WeightedCompact
import all MAP.WeightedComponents
import all MAP.WeightedContraction
import all MAP.WeightedCoupling
import all MAP.WeightedDistribution
import all MAP.WeightedGlue
import all MAP.WeightedHalf
import all MAP.WeightedLeaves
import all MAP.WeightedMain
import all MAP.WeightedMatroid
import all MAP.WeightedMatroidKernel
import all MAP.WeightedMatroidRows
import all MAP.WeightedMatroidStep
import all MAP.WeightedOrder
import all MAP.WeightedPairs
import all MAP.WeightedPalette
import all MAP.WeightedRecursion
import all MAP.WeightedSeparated
import all MAP.WeightedShort
import all MAP.WeightedShortPairs
import all MAP.WeightedShortReduction
import all MAP.WeightedShortSide
import all MAP.WeightedShortWeak
import all MAP.WeightedSplit
import all MAP.WeightedThree
import all MAP.WeightedThreeLaw
import all MateBackend
import all MaxAdj
import all MinCut
import all MoveLabels
import all MovePairs
import all PairTest
import all Pendant
import all PieceBackend
import all PotentialBackend
import all ProjectionBackend
import all QuarterSolver
import all QuarterTable
import all QuarterWeights
import all Queries
import all QueriesSpec
import all RepairAll
import all RepairBackend
import all RevisedRounding
import all RevisedSolver
import all SaturationBackend
import all ScaledWeight
import all Solver
import all SplitBackend
import all TraceBackend
import all VisitedBackend
import all WBound
import all WContract
import all WeightChange
import all WeightSum
import all WeightTable
import all WeightTrials
import all WeightUpdate
import all WeightedData

/-!
# Regression checks for the revised proofs

Trace actual declaration dependencies through the project. This catches
an accidental return to an earlier proof even when the theorem statements
agree. AuditAll separately checks transitive axiom dependencies.
-/

open Lean

private meta partial def reachable (decls : NameMap ConstantInfo) (n : Name) (seen : NameSet) :
    NameSet := Id.run do
  if seen.contains n then return seen
  let some ci := decls.find? n | return seen
  let mut result := seen.insert n
  for dep in ci.getUsedConstantsAsSet do
    result := reachable decls dep result
  return result

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut decls : NameMap ConstantInfo := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless (`MAP).isPrefixOf name || name == `Solution do
      unless name.getPrefix.isAnonymous do continue
      unless ← System.FilePath.pathExists ("Algorithms/" ++ name.toString ++ ".lean") do continue
    for ci in data.constants do
      decls := decls.insert ci.name ci
  let checks : List (Name × List Name) := [
    (`MAP.Network.three_halves,
      [`MAP.RevEar.Decomp.critical, `MAP.RevEar.of_projection,
       `MAP.RevLift.factorCritical_suffix_lift, `MAP.RevExchange.shift,
       `MAP.Matching.Splits.perfect, `MAP.Network.goodOn_realized,
       `MAP.RevExchange.prepare_bound, `MAP.Revised.representatives,
       `MAP.Revised.potential_mono]),
    (`MAP.Backend.three_halves_polytime,
      [`MAP.RevExchange.shift, `MAP.Revised.representatives, `MAP.Revised.potential_mono,
       `MAP.RevExchange.sink_of_minimal, `MAP.RevExchange.choose_exposure]),
    (`MAP.Endpoint.restart_gain, [`MAP.RevExchange.certify_charge, `MAP.RevExchange.shift]),
    (`MAP.Network.strict_even_matched, [`MAP.RevExchange.allowed_edges_of_nonexposable]),
    (`MAP.Backend.endpointFlags_sink, [`MAP.RevExchange.sink_of_minimal]),
    (`MAP.Backend.minimum_even_ears_polytime,
      [`MAP.RevCompress.reroute, `MAP.RevCount.crossing_bound, `MAP.RevEar.of_projection,
       `MAP.Backend.expansionGraph_spec, `MAP.Backend.descentCost_polytime]),
    (`MAP.Backend.optimal_expansion_polytime,
      [`MAP.Backend.minimum_even_ears_polytime, `MAP.Backend.expansionGraph_polytime,
       `MAP.Backend.descent_budget]),
    (`MAP.Backend.computed_block_minimum,
      [`MAP.Backend.descent_lower, `MAP.RevEar.Decomp.critical]),
    (`MAP.Lower.Revised.exact_family,
      [`MAP.Lower.star_capacity_lower, `MAP.Lower.multiplier_identity,
       `MAP.Lower.CaterpillarRows.pairing_lower]),
    (`MAP.EvenCuts.RevHalf.half_bound,
      [`MAP.EvenCuts.RevHalf.unique_partner, `MAP.EvenCuts.RevHalf.two_slack]),
    (`MAP.Backend.RevisedRounding.half_polytime, [`MAP.EvenCuts.RevHalf.move_exists]),
    (`MAP.Backend.RevisedRounding.even_polytime, [`MAP.EvenCuts.RevHalf.move_exists]),
    (`MAP.Backend.RevisedRounding.quarter_polytime, [`MAP.EvenCuts.RevHalf.move_exists]),
    (`MAP.CycleJoin.simultaneous_bound, [`MAP.CycleJoin.sum_price]),
    (`MAP.Attachment.Graph.weighted_optima, [`MAP.Lower.multiplier_identity])]
  let mut count : Nat := 0
  for (root, required) in checks do
    let used := reachable decls root {}
    for dep in required do
      unless used.contains dep do
        logError m!"Missing proof dependency {root} → {dep}"
      count := count + 1
  logInfo m!"Checked {count} proof dependencies for {checks.length} results"
