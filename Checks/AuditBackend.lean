/- SPDX-License-Identifier: Apache-2.0 -/
module

import PieceBackend
import Components
import SaturationBackend
import Incidence
import AllowedBackend
import Input
import BlockBackend
import ContractionBackend
import ExpansionBackend
import LocalGraph
import MateBackend
import RepairBackend
import JoinBackend
import FlexBackend
import RepairAll
import Descent
import Ascent
import ProjectionBackend
import Expansion
import BlockExpansion
import EndpointBackend
import FlexLoop
import SplitBackend
import FlexEndpoint
import PotentialBackend
import PairTest
import EarLoop
import TraceBackend
import VisitedBackend
import LabelsBackend
import ChoosePair
import Solver
import FourCut
import ScaledWeight
import CapacityGraph
import MovePairs
import MoveLabels
import HalfState
import HalfDecode
import HalfLoop
import HalfSolver
import WeightedData
import WeightSum
import Pendant
import MaxAdj
import WContract
import WBound
import WeightTable
import MinCut
import WeightChange
import WeightTrials
import WeightUpdate
import EvenSolver
import QuarterTable
import QuarterWeights
import QuarterSolver
import CyclePotential
import CyclePairs
import SelectSolution
import RootSolver
import CycleMatching
import CycleBackend
import CycleLoop
import CycleSolver
import StrictSolver
import ForestCompress
import ForestSpec
import ForestSolver
import ReverseDelete
import FastSolver
import StrictDecode
import KernelCore
import KernelDirection
import KernelTime
import FaceBisection
import CutWitness
import FaceCore
import FaceOps
import FaceNorm
import FaceContact
import FaceContactSpec
import FaceContactTime
import FaceRank
import FaceOrient
import FaceBox
import FaceCutRows
import FaceCuts
import FaceSeparation
import FaceDecode
import FaceWalk
import FaceWalkSpec
import FaceGrowth
import FaceTime
import FaceReduce
import FaceFrozen
import FacePinnedDecode
import JainLoop
import JainChosen
import JainPinned
import JainGrowth
import JainTime
import JainCorrect
import JainSolver
import ReserveGraph
import NearInput
import NearHalf
import NearSolver
import RootSolver
import SavingTerminal
import EndpointTransport
import MergeInput
import MergeInputIso
import SavingLift
import SavingWeights
import SavingMatching
import SavingComponent
import SavingCycle
import SavingBuy
import SavingExit
import SavingSeparator
import SavingPlan
import SparseInput
import SparseRemoval
import SparseTriples
import SparseClasses
import SparseCopies
import SparseDuplicate
import SparseJain
import SparseSupplement
import SparsePick
import SparseCover
import SparseDyadic
import SavingPurchase
import SavingLoop
import SavingTransfer
import SavingRun
import SavingSolver
import SparseDesignated
import SparseHit
import SparseRounds
import SparseFinish
import SparseSelect
import SparseSolver
import SupportSolver
import SavingMargin
import GridCore
import GridDecode
import GridInvariant
import GridTime
import GridCorrect
import GridSolver
#print axioms MAP.Backend.solver_size
#print axioms MAP.Backend.solver_edges
#print axioms MAP.Backend.size_polytime
#print axioms MAP.Backend.decomposition_count
#print axioms Cslib.Complexity.Graph.computableInPolyTime_maximumMatching
#print axioms Cslib.Complexity.Graph.computableInPolyTime_perfectMatching
#print axioms Cslib.Complexity.Graph.maximumMatchingSubgraph_adj_iff
#print axioms Cslib.Complexity.Graph.perfectMatching_spec
#print axioms Cslib.Complexity.Graph.perfectMatching_eq_none_iff
#print axioms Cslib.Complexity.Graph.perfectMatchingProblem_mem_P

#print axioms MAP.Backend.exposableTest_spec
#print axioms MAP.Backend.allowedTest_spec
#print axioms MAP.Backend.exposableTest_polytime
#print axioms MAP.Backend.allowedTest_polytime
#print axioms MAP.Backend.exposableTest_witness
#print axioms MAP.Backend.allowedTest_witness
#print axioms MAP.Backend.mem_dNames
#print axioms MAP.Backend.mem_aNames
#print axioms MAP.Backend.mem_cNames
#print axioms MAP.Backend.dNames_polytime
#print axioms MAP.Backend.aNames_polytime
#print axioms MAP.Backend.cNames_polytime

#print axioms MAP.Backend.Separator.size_spec
#print axioms MAP.Backend.Separator.solve_spec
#print axioms MAP.Backend.Separator.solve_polytime

#print axioms MAP.Backend.componentFrom_spec
#print axioms MAP.Backend.componentRows_spec
#print axioms MAP.Backend.dComponents_spec
#print axioms MAP.Backend.dComponents_count
#print axioms MAP.Backend.dComponents_polytime
#print axioms MAP.Backend.componentRows_polytime
#print axioms MAP.Backend.Separator.uniqueRows_of_isolate
#print axioms MAP.Backend.Separator.incidence_spec
#print axioms MAP.Backend.Separator.incidence_eq
#print axioms MAP.Backend.Separator.solveRows_spec
#print axioms MAP.Backend.Separator.confinedRows_spec
#print axioms MAP.Backend.Separator.incidenceData_polytime
#print axioms MAP.Backend.Separator.solveRows_polytime
#print axioms MAP.Backend.Separator.confinedRows_polytime
#print axioms MAP.Backend.barrier_spec
#print axioms MAP.Backend.allowedDecomposition_spec
#print axioms MAP.Backend.allowedRows_spec
#print axioms MAP.Backend.allowedRows_witness
#print axioms MAP.Backend.allowedRegion_spec
#print axioms MAP.Backend.allowedDecomposition_polytime
#print axioms MAP.Backend.allowedRows_polytime
#print axioms MAP.Backend.allowedRegion_polytime
#print axioms MAP.Backend.forcedNames_empty
#print axioms MAP.Backend.criticalTest_spec
#print axioms MAP.Backend.localPlan_piece
#print axioms MAP.Backend.localPlan_spec
#print axioms MAP.Backend.localPlan_critical
#print axioms MAP.Backend.localPlan_polytime

#print axioms MAP.Backend.network_representable
#print axioms MAP.Backend.PolySolver.decode
#print axioms MAP.Backend.selection_card
#print axioms MAP.Backend.blockGraph_polytime
#print axioms MAP.Backend.blockEquiv_adj
#print axioms MAP.Backend.blockEquiv_blockName
#print axioms MAP.Backend.contract_adj
#print axioms MAP.Backend.contract_connected
#print axioms MAP.Backend.contract_card
#print axioms MAP.Backend.contract_polytime
#print axioms MAP.Backend.ContractionBound.length
#print axioms MAP.Backend.iterate_contractions_polytime
#print axioms MAP.Backend.contractionTrace_polytime
#print axioms MAP.Backend.twinGraph_adj
#print axioms MAP.Backend.nameAt_polytime
#print axioms MAP.Backend.twinGraph_polytime
#print axioms MAP.Backend.localNames_polytime
#print axioms MAP.Backend.localNames_length
#print axioms MAP.Backend.localNames_critical
#print axioms MAP.Backend.decode_localNames
#print axioms MAP.Backend.matching_except_root
#print axioms MAP.Backend.mate_spec
#print axioms MAP.Backend.mate_polytime
#print axioms MAP.Backend.repairGraph_adj
#print axioms MAP.Backend.repairStep_spec
#print axioms MAP.Backend.repairStep_polytime
#print axioms MAP.Backend.repairStep_keys
#print axioms MAP.Backend.repairStep_nodup

#print axioms MAP.Backend.joinNames_length
#print axioms MAP.Backend.joinOuter_name
#print axioms MAP.Backend.joinNames_critical
#print axioms MAP.Backend.charge_spec
#print axioms MAP.Backend.chargeGain_iff
#print axioms MAP.Backend.chooseFlag_step
#print axioms MAP.Backend.chargeData_polytime
#print axioms MAP.Backend.chargeGain_polytime
#print axioms MAP.Backend.chooseFlag_polytime

#print axioms MAP.Backend.repairAll_polytime
#print axioms MAP.Backend.repairAll_spec
#print axioms MAP.Backend.repairAll_nodup
#print axioms MAP.Backend.repairAll_goodOutput
#print axioms MAP.Backend.polySolver_of_preparation

#print axioms MAP.Backend.descent_budget
#print axioms MAP.Backend.descent_stopped
#print axioms MAP.Backend.descentHistory_polytime
#print axioms MAP.Backend.descentCost_polytime
#print axioms MAP.Backend.ascent_spec
#print axioms MAP.Backend.ascent_polytime
#print axioms MAP.Backend.mergeNames_cover
#print axioms MAP.Backend.mergeNames_critical
#print axioms MAP.Backend.mergeNames_polytime
#print axioms MAP.Backend.merge_spec
#print axioms MAP.Backend.expansionMap_surjective
#print axioms MAP.Backend.expansionGraph_spec
#print axioms MAP.Backend.expansionNames_polytime
#print axioms MAP.Backend.expansionGraph_polytime

#print axioms MAP.Backend.computed_block_expansion
#print axioms MAP.Backend.computed_block_expansion_polytime
#print axioms MAP.Backend.endpointGraph_polytime
#print axioms MAP.Backend.endpointGraph_adj
#print axioms MAP.Backend.linkPairs_spec
#print axioms MAP.Backend.endpointFamily_connected
#print axioms MAP.Backend.endpointFamily_supply
#print axioms MAP.Backend.endpointGraph_spec
#print axioms MAP.Backend.endpointCandidates_polytime
#print axioms MAP.Backend.flexLoop_spec
#print axioms MAP.Backend.flexLoop_polytime
#print axioms MAP.Backend.flexLoop_critical

#print axioms MAP.Backend.splitGraph_polytime
#print axioms MAP.Backend.splitGraph_adj
#print axioms MAP.Backend.labelGraph_project
#print axioms MAP.Backend.endpointFlags_spec
#print axioms MAP.Backend.endpointFlags_polytime
#print axioms MAP.Backend.endpointFlags_singleton
#print axioms MAP.Backend.earPotential_spec
#print axioms MAP.Backend.blockPotential_initial
#print axioms MAP.Backend.blockPaymentTest_ear
#print axioms MAP.Backend.blockPaymentTest_polytime
#print axioms MAP.Backend.pairTest_iff
#print axioms MAP.Backend.pairTest_polytime
#print axioms MAP.Backend.pairTest_matching

#print axioms MAP.Backend.purchases_polytime
#print axioms MAP.Backend.buyStep_progress
#print axioms MAP.Backend.purchases_spec
#print axioms MAP.Backend.solveWith_spec
#print axioms MAP.Backend.tracePath_spec
#print axioms MAP.Backend.contactPath_realized
#print axioms MAP.Backend.contactPath_polytime

#print axioms MAP.Backend.visitedKeys_contactPath
#print axioms MAP.Backend.visitedPayment_ear
#print axioms MAP.Backend.visitedPayment_contactPath_polytime
#print axioms MAP.Backend.earKeys_spec
#print axioms MAP.Backend.earKeys_polytime
#print axioms MAP.Backend.choosePair_spec
#print axioms MAP.Backend.choosePair_polytime

#print axioms MAP.Backend.pickEar_polytime
#print axioms MAP.Backend.pickEar_spec
#print axioms MAP.Backend.solveMAP_spec
#print axioms MAP.Backend.three_halves_polytime
#print axioms MAP.Backend.solveMAP_decode

#print axioms MAP.Backend.fourCut_spec
#print axioms MAP.Backend.fourCut_polytime
#print axioms MAP.Backend.rawCap_scaledGraph
#print axioms MAP.Backend.scaledTest_spec
#print axioms MAP.Backend.scaledTest_polytime
#print axioms MAP.Backend.trials_polytime
#print axioms MAP.Backend.trials_complete_labels
#print axioms MAP.Backend.trials_sound_labels
#print axioms MAP.Backend.updateHalf_polytime
#print axioms MAP.Backend.scaledWeight_updateHalf
#print axioms MAP.Backend.finished_correct
#print axioms MAP.Backend.decodeHalf_feasible_iff

#print axioms MAP.Backend.halfStep_polytime
#print axioms MAP.Backend.halfRun_polytime
#print axioms MAP.Backend.halfRun_spec
#print axioms MAP.Backend.roundHalf_polytime
#print axioms MAP.Backend.half_representation
#print axioms MAP.Backend.half_integral_polytime

#print axioms MAP.Backend.WCut.attach_polytime
#print axioms MAP.Backend.WCut.capacityList_polytime
#print axioms MAP.Backend.WCut.Invariant.pendant
#print axioms MAP.Backend.WCut.order_greedy
#print axioms MAP.Backend.WCut.order_covers
#print axioms MAP.Backend.WCut.order_polytime
#print axioms MAP.Backend.WCut.safe_contract
#print axioms MAP.Backend.WCut.Bounded.length
#print axioms MAP.Backend.WCut.asGraph_safe
#print axioms MAP.Backend.WCut.weights_representable

#print axioms MAP.Backend.WCut.testCut_spec
#print axioms MAP.Backend.WCut.testCut_polytime
#print axioms MAP.Backend.WCut.updated_polytime
#print axioms MAP.Backend.WCut.oddKeys_polytime
#print axioms MAP.Backend.WCut.weight_trials_sound
#print axioms MAP.Backend.WCut.weight_trials_complete
#print axioms MAP.Backend.WCut.current_extend
#print axioms MAP.Backend.WCut.Legal.extend

#print axioms MAP.Backend.WCut.even_rounding_polytime
#print axioms MAP.Backend.WCut.run_spec
#print axioms MAP.Backend.WCut.roundWeights_polytime

#print axioms MAP.Backend.combined_valid
#print axioms MAP.Backend.combined_endpoints
#print axioms MAP.Backend.combinedTable_polytime
#print axioms MAP.Backend.lookupW_quarterWeights
#print axioms MAP.Backend.mem_levelKeys
#print axioms MAP.Backend.quarter_representation
#print axioms MAP.Backend.quarter_integral_polytime

#print axioms MAP.Backend.cyclePotential_spec
#print axioms MAP.Backend.pickCycleEar_spec
#print axioms MAP.Backend.pickCycleEar_polytime
#print axioms MAP.Backend.bestSolution_spec
#print axioms MAP.Backend.bestSolution_polytime

#print axioms MAP.Backend.rootSolutions_polytime
#print axioms MAP.Backend.rootSolutions_spec
#print axioms MAP.Backend.fullInput_allowed
#print axioms MAP.Backend.cycleMatch_perfect
#print axioms MAP.Backend.cycle_start
#print axioms MAP.Backend.cycleBlocks_polytime
#print axioms MAP.Backend.cycleKeys_polytime

#print axioms MAP.Backend.cycleRun
#print axioms MAP.Backend.finishCycle_spec
#print axioms MAP.Backend.finishCycle_polytime
#print axioms MAP.Backend.cycleSolutions_spec
#print axioms MAP.Backend.cycleSolutions_polytime
#print axioms MAP.Backend.strictCandidates_spec
#print axioms MAP.Backend.strict_polytime

#print axioms MAP.Backend.compress_valid
#print axioms MAP.Backend.compress_polytime
#print axioms MAP.Backend.compress_spec
#print axioms MAP.Backend.compressed_selection
#print axioms MAP.Backend.forest_polytime

#print axioms MAP.Backend.solutionTest_spec
#print axioms MAP.Backend.prune_spec
#print axioms MAP.Backend.prune_polytime
#print axioms MAP.Backend.fast_polytime

#print axioms MAP.Backend.solveStrict_decode
#print axioms MAP.Backend.strict_exists
#print axioms MAP.Backend.strict_bound
#print axioms MAP.Backend.sample_strict
#print axioms MAP.Backend.near_sequence

#print axioms MAP.Backend.Face.kernelVec_spec
#print axioms MAP.Backend.Face.kernelVec_polytime
#print axioms MAP.Backend.Face.kernelBound_poly
#print axioms MAP.Backend.Face.kernelVec_length_le
#print axioms MAP.Backend.Face.bisect_spec
#print axioms MAP.Backend.Face.bisect_polytime
#print axioms MAP.Backend.WCut.witness_spec
#print axioms MAP.Backend.WCut.witness_polytime
#print axioms MAP.Backend.Face.dot_eq
#print axioms MAP.Backend.Face.slack_polytime
#print axioms MAP.Backend.Face.move_polytime
#print axioms MAP.Backend.Face.dot_abs
#print axioms MAP.Backend.Face.norm_combine

#print axioms MAP.Backend.Face.contact_spec
#print axioms MAP.Backend.Face.contact_polytime
#print axioms MAP.Backend.Face.advance_polytime
#print axioms MAP.Backend.Face.advance_norm
#print axioms MAP.Backend.Face.Independent.length_le
#print axioms MAP.Backend.Face.direction_spec
#print axioms MAP.Backend.Face.direction_polytime
#print axioms MAP.Backend.Face.boxSep_spec
#print axioms MAP.Backend.Face.boxSep_polytime
#print axioms MAP.Backend.Face.cutSep_spec
#print axioms MAP.Backend.Face.cutSep_polytime

#print axioms MAP.Backend.Face.separate_spec
#print axioms MAP.Backend.Face.separate_polytime
#print axioms MAP.Backend.Face.rows_bound
#print axioms MAP.Backend.Face.valid_iff
#print axioms MAP.Backend.Face.decode_basis
#print axioms MAP.Backend.Face.decode_dot
#print axioms MAP.Backend.Face.advance_value
#print axioms MAP.Backend.Face.step_spec
#print axioms MAP.Backend.Face.run_spec

#print axioms MAP.Backend.Face.walk_denominator
#print axioms MAP.Backend.Face.run_denominator
#print axioms MAP.Backend.Face.walk_bounded
#print axioms MAP.Backend.Face.run_polytime
#print axioms MAP.Backend.Face.reduce_spec
#print axioms MAP.Backend.Face.reduce_time
#print axioms MAP.Backend.Face.sparsify_spec
#print axioms MAP.Backend.Face.sparsify_time
#print axioms MAP.Backend.Face.freeze_spec
#print axioms MAP.Backend.Face.freeze_polytime
#print axioms MAP.Backend.Face.decode_pinned
#print axioms MAP.Backend.Face.Basic.unpin

#print axioms MAP.Backend.Face.decode_roundUp
#print axioms MAP.Backend.Face.chosen_spec
#print axioms MAP.Backend.Face.pinned_spec
#print axioms MAP.Backend.Face.integral_bounded
#print axioms MAP.Backend.Face.roundStep_spec
#print axioms MAP.Backend.Face.jain_spec
#print axioms MAP.Backend.Face.jain_polytime

#print axioms MAP.Backend.Face.reserved_free
#print axioms MAP.Backend.Face.reserved_polytime
#print axioms MAP.Backend.Face.reserve_decode
#print axioms MAP.Backend.Face.nearPoint_decode
#print axioms MAP.Backend.Face.nearCosts_decode
#print axioms MAP.Backend.Face.halfKeys_spec
#print axioms MAP.Backend.Face.halfKeys_polytime
#print axioms MAP.Backend.Face.reserved_sum

#print axioms MAP.Backend.Face.supplement_spec
#print axioms MAP.Backend.Face.near_polytime

#print axioms MAP.Backend.atRoot_cost_nonneg
#print axioms MAP.Backend.Saving.done_iff
#print axioms MAP.Backend.Saving.done_polytime
#print axioms MAP.Backend.Saving.terminal_spec
#print axioms MAP.Backend.Saving.terminal_polytime
#print axioms MAP.Backend.Saving.collapse_length
#print axioms MAP.Backend.Saving.collapse_polytime
#print axioms MAP.Backend.Saving.collapseIso_e_key
#print axioms MAP.Backend.Saving.collapse_lift
#print axioms MAP.Backend.Saving.collapse_root
#print axioms MAP.Backend.Saving.collapse_card_lt
#print axioms MAP.Backend.Saving.collapse_block_card
#print axioms MAP.Backend.Saving.value_decode
#print axioms MAP.Backend.Saving.weights_polytime
#print axioms MAP.Backend.Saving.prescribed_polytime
#print axioms MAP.Backend.Saving.prescribed_spec
#print axioms MAP.Backend.Saving.buyCycle_spec
#print axioms MAP.Backend.Saving.buyCycle_polytime
#print axioms MAP.Backend.Saving.heavyExit_polytime
#print axioms MAP.Backend.Saving.heavyExit_spec

#print axioms MAP.Backend.Saving.chooseShore_spec
#print axioms MAP.Backend.Saving.chooseShore_polytime
#print axioms MAP.Backend.Saving.action_time
#print axioms MAP.Backend.Thin.away_spec
#print axioms MAP.Backend.Thin.triples_spec
#print axioms MAP.Backend.Thin.triples_polytime
#print axioms MAP.Backend.Thin.big_spec
#print axioms MAP.Backend.Thin.mid_spec
#print axioms MAP.Backend.Thin.scaled_decode
#print axioms MAP.Backend.Thin.light_spec

#print axioms MAP.Backend.Thin.aux_valid
#print axioms MAP.Backend.Thin.aux_free_cut
#print axioms MAP.Backend.Thin.aux_polytime
#print axioms MAP.Backend.Thin.decode_dup
#print axioms MAP.Backend.Thin.dup_sum
#print axioms MAP.Backend.Thin.dup_cut
#print axioms MAP.Backend.Thin.supplement_polytime
#print axioms MAP.Backend.Thin.supplement_spec
#print axioms MAP.Backend.Thin.cover_spec
#print axioms MAP.Backend.Thin.cover_polytime
#print axioms MAP.Backend.Thin.denoms_polytime
#print axioms MAP.Backend.Thin.denoms_spec

#print axioms MAP.Network.Iso.remaining
#print axioms MAP.Network.Iso.candidates_card

#print axioms MAP.Backend.Saving.action_spec
#print axioms MAP.Backend.Saving.loop_time
#print axioms MAP.Backend.Saving.loop_next
#print axioms MAP.Backend.Saving.loop_sub
#print axioms MAP.Backend.Saving.transfer

#print axioms MAP.Backend.Saving.loop_spec
#print axioms MAP.Backend.Saving.solve_time
#print axioms MAP.Backend.Saving.quadratic_polytime

#print axioms MAP.Backend.Thin.designated_spec
#print axioms MAP.Backend.Thin.hit_spec
#print axioms MAP.Backend.Thin.hit_polytime
#print axioms MAP.Backend.Thin.three_spec
#print axioms MAP.Backend.Thin.second_spec
#print axioms MAP.Backend.Thin.finish_spec
#print axioms MAP.Backend.Thin.solveWith_spec
#print axioms MAP.Backend.Thin.atThreshold_spec
#print axioms MAP.Backend.Thin.sparse_polytime
#print axioms MAP.Backend.Thin.sparse_sequence
#print axioms MAP.Backend.Support.subtable_spec
#print axioms MAP.Backend.Support.positive_support_polytime

#print axioms MAP.Backend.Saving.solve_budget
#print axioms MAP.Backend.Saving.solve_margin
#print axioms MAP.Backend.Grid.cut_bad
#print axioms MAP.Backend.Grid.cut_ok
#print axioms MAP.Backend.Grid.run_inv
#print axioms MAP.Backend.Grid.iterate_bounds
#print axioms MAP.Backend.Grid.approx_time
#print axioms MAP.Backend.Grid.progress
#print axioms MAP.Backend.Grid.target_bound
#print axioms MAP.Backend.Grid.approx_spec

#print axioms MAP.Backend.Grid.simultaneous_polytime
