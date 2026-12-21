/- SPDX-License-Identifier: Apache-2.0 -/
module

import MAP
import Mathlib.Combinatorics.SimpleGraph.Tutte
import CslibFrontier.Foundations.Combinatorics.WeightedCut.RealCut
import CslibFrontier.Foundations.Combinatorics.WeightedCut.Multigraph

#print axioms MAP.Network.support_feasible
#print axioms MAP.Network.sum_excess
#print axioms MAP.Network.degree_bound
#print axioms MAP.Network.two_vertices
#print axioms MAP.Network.one_block
#print axioms MAP.Separator.Minimal.surplus
#print axioms MAP.Separator.Minimal.assign_avoiding
#print axioms MAP.Matching.maximum_edges
#print axioms MAP.Matching.near_perfect_count
#print axioms MAP.Matching.terminal_path
#print axioms MAP.Matching.pay_ear
#print axioms MAP.initial_bound
#print axioms MAP.total_ear_cost
#print axioms MAP.combine_budgets
#print axioms MAP.Network.repair
#print axioms Cslib.Combinatorics.HamiltonianAndGallai.edmonds_gallai_decomposition
#print axioms SimpleGraph.tutte
#print axioms Cslib.WeightedCut.cutWeight_union_add_cutWeight_inter_le_of_nonneg
#print axioms Cslib.Multigraph.cutWeight_weightMatrix

#print axioms MAP.Matching.maxOn_induce_iff
#print axioms MAP.Matching.factorCritical_induce_iff
#print axioms MAP.Separator.search_spec
#print axioms MAP.Matching.separator_assignment
#print axioms MAP.Network.card_block
#print axioms MAP.Network.blockOf_paid_isDiag_iff

#print axioms MAP.Gallai.perfect_C
#print axioms MAP.Gallai.delete_in_component
#print axioms MAP.Separator.Minimal.reassign
#print axioms MAP.Matching.assemble_max
#print axioms MAP.Matching.assemble_perfect
#print axioms MAP.Network.blockGraph_connected
#print axioms MAP.Network.blockGraph_weights

#print axioms MAP.Matching.allowed_iff_keep
#print axioms MAP.Matching.mem_gallaiD_iff_keep
#print axioms MAP.Matching.nonexposable_count
#print axioms MAP.Matching.prescribe
#print axioms MAP.Matching.gallai_confined_assignment
#print axioms MAP.Matching.gallai_outside_neighbor
#print axioms MAP.Gallai.exists_nonexposable
#print axioms MAP.Gallai.separator_nonempty
#print axioms MAP.Separator.saturates_iff_size
#print axioms MAP.Separator.search_of_size

#print axioms MAP.Matching.barrier_of_nonexposable
#print axioms MAP.Matching.allowed_edges
#print axioms MAP.Mass.internal_lower_simple
#print axioms MAP.Mass.contractGraph_weights
#print axioms MAP.Mass.order_budget
#print axioms MAP.Separator.Minimal.assign_delete_one
#print axioms MAP.Separator.Minimal.assign_delete_twins

#print axioms MAP.Matching.factorCritical_add_odd_ear
#print axioms MAP.Matching.factorCritical_add_runs
#print axioms MAP.Matching.pad_odd_run
#print axioms MAP.Matching.odd_run_budget
#print axioms MAP.Matching.choose_exposure
#print axioms MAP.Matching.exists_charge_set
#print axioms MAP.Matching.gallaiD_mono_near

#print axioms MAP.Matching.external_exit
#print axioms MAP.Matching.contact_partition
#print axioms MAP.Flexibility.flexibility

#print axioms MAP.Twins.Piece.expansion
#print axioms MAP.Twins.expansion_of_lift
#print axioms MAP.Twins.block_expansion_of_lift
#print axioms MAP.Matching.ear_decomposition
#print axioms MAP.Matching.factorCritical_iff_ear_decomposition
#print axioms MAP.Matching.paying_partition
#print axioms MAP.Matching.total_paid_cost

#print axioms MAP.Flexibility.ChargeSet.charge_free_paid
#print axioms MAP.Endpoint.prepare
#print axioms MAP.Endpoint.orientation_exists
#print axioms MAP.Lift.graph_space
#print axioms MAP.Lift.inner_critical
#print axioms MAP.Lift.lift_run
#print axioms MAP.Matching.split_runs_budget
#print axioms MAP.Lift.lift_ear

#print axioms MAP.Endpoint.prepare_bound
#print axioms MAP.Matching.factorCritical_contract
#print axioms MAP.Endpoint.factorCritical_mono
#print axioms MAP.Endpoint.matching_coverage
#print axioms MAP.Matching.split_path

#print axioms MAP.Twins.liftExpansion
#print axioms MAP.Twins.expansion
#print axioms MAP.Twins.block_expansion
#print axioms MAP.Network.block_component
#print axioms MAP.Twins.connected_lift_inside
#print axioms MAP.Matching.Splits.perfect

#print axioms MAP.Endpoint.contact_nontrivial
#print axioms MAP.Endpoint.contact_of_adj
#print axioms MAP.Endpoint.link_of_contact_component
#print axioms MAP.Endpoint.contact_of_link
#print axioms MAP.Endpoint.component_connected
#print axioms MAP.Endpoint.component_exit
#print axioms MAP.Endpoint.realize_path
#print axioms MAP.Endpoint.Realized.card_extension
#print axioms MAP.Endpoint.Realized.visited_connected
#print axioms MAP.Network.goodOn_singleton
#print axioms MAP.Network.goodOn_realized
#print axioms MAP.Network.protected_of_goodOn

#print axioms MAP.Matching.class_path
#print axioms MAP.Endpoint.block_payment
#print axioms MAP.Network.buy_ears
#print axioms MAP.Network.root_protection
#print axioms MAP.Network.goodOutput_of_step

#print axioms MAP.Endpoint.class_ear_labels
#print axioms MAP.Endpoint.class_ear
#print axioms MAP.Network.paying_step
#print axioms MAP.Network.exists_goodOutput
#print axioms MAP.Network.three_halves

#print axioms MAP.Matching.factorCritical_fixed_lift

#print axioms MAP.Twins.factorCritical_attach
#print axioms MAP.Twins.attach_surjective

#print axioms MAP.Matching.matchable_of_split_path
#print axioms MAP.Matching.split_path_iff

#print axioms MAP.Network.paying_pair
#print axioms MAP.Lower.free_loopless
#print axioms MAP.Lower.paid_loopless

#print axioms MAP.Lower.p_succ
#print axioms MAP.Lower.fractional_optimum
#print axioms MAP.Lower.integral_optimum
#print axioms MAP.Lower.CaterpillarRows.fractional_unique
#print axioms MAP.Lower.least_common_denominator_paid
#print axioms MAP.Lower.fractional_formula_links
#print axioms MAP.Lower.integral_formula_real
#print axioms MAP.Lower.ratio_limit
#print axioms MAP.Lower.regression_three
#print axioms MAP.Lower.caterpillar_rows
#print axioms MAP.Lower.caterpillar_rows_iff

#print axioms MAP.Lower.simple
#print axioms MAP.Lower.perfect
#print axioms MAP.Lower.card_vertex
#print axioms MAP.Lower.Unsplit.eq_or_compl
#print axioms MAP.Lower.arm_free
#print axioms MAP.Lower.triangle_rows
#print axioms MAP.Lower.triangle_weight_eq
#print axioms MAP.Lower.toggle_split
#print axioms MAP.Lower.integralCost_le
#print axioms MAP.Lower.fractionalCost_unique
#print axioms MAP.Lower.fractionalPoint_sum
#print axioms MAP.Lower.integralSet_card

#print axioms MAP.Lower.Unsplit.paid_one
#print axioms MAP.Lower.sufficient
#print axioms MAP.Lower.fractionalPoint_feasible
#print axioms MAP.Lower.integralSet_feasible
#print axioms MAP.Lower.unique_optimum
#print axioms MAP.Lower.exact_family
#print axioms MAP.Lower.gap_witness

#print axioms MAP.EvenCuts.cap_parity
#print axioms MAP.EvenCuts.Crossing.sides
#print axioms MAP.EvenCuts.Crossing.not_both
#print axioms MAP.EvenCuts.cap_change
#print axioms MAP.EvenCuts.round_of_moves
#print axioms MAP.EvenCuts.nested_or_crossing
#print axioms MAP.EvenCuts.sector_promotion
#print axioms MAP.EvenCuts.refine_sector

#print axioms MAP.EvenCuts.boundary_choice
#print axioms MAP.EvenCuts.boundary_pair_move
#print axioms MAP.EvenCuts.double_inside
#print axioms MAP.EvenCuts.three_sectors
#print axioms MAP.EvenCuts.boundary_quad_move
#print axioms MAP.EvenCuts.move_exists
#print axioms MAP.EvenCuts.round_even
#print axioms MAP.EvenCuts.finish_iterate

#print axioms MAP.Half.safe
#print axioms MAP.Half.round_correct
#print axioms MAP.Prism.exact_optima
#print axioms MAP.Half.half_integral_bound
#print axioms MAP.Half.four_thirds
#print axioms MAP.Half.sharp_gap

#print axioms MAP.Quarter.finished_half
#print axioms MAP.Quarter.finished_bound
#print axioms MAP.Quarter.round_bound
#print axioms MAP.Quarter.quarter_integral_bound

#print axioms MAP.EvenCuts.safe_relabel
#print axioms MAP.EvenCuts.Finished.relabel

#print axioms MAP.Mass.connected_of_cut
#print axioms MAP.Mass.tough_of_mass
#print axioms MAP.Network.fullGraph_tough
#print axioms MAP.Network.blockGraph_tough

#print axioms MAP.Matching.Tough.perfect
#print axioms MAP.Matching.Tough.factorCritical
#print axioms MAP.Matching.Tough.allowed_connected
#print axioms MAP.Matching.Tough.allowed_iff
#print axioms MAP.Network.common_link
#print axioms MAP.Endpoint.restart_bound
#print axioms MAP.Endpoint.restart_exists
#print axioms MAP.Twins.first_payment
#print axioms MAP.Twins.double_critical
#print axioms MAP.Network.first_ears

#print axioms MAP.Network.cycle_paid_exists
#print axioms MAP.Network.cycle_labels_spec
#print axioms MAP.Network.first_cycle
#print axioms MAP.Network.fullGraph_matchable

#print axioms MAP.Forest.isForest_iff_count
#print axioms MAP.Forest.IsForest.pathForest
#print axioms MAP.Forest.PathForest.path
#print axioms MAP.Forest.PathForest.partner
#print axioms MAP.Forest.Compression.lpFeasible
#print axioms MAP.Forest.Compression.isInstance
#print axioms MAP.Forest.Compression.sum_weights
#print axioms MAP.Forest.Compression.lift

#print axioms MAP.Laminar.exists_spanning
#print axioms MAP.Laminar.exists_basis
#print axioms MAP.Laminar.card_bound
#print axioms MAP.Laminar.sum_nodes
#print axioms MAP.TightRows.oriented_image
#print axioms MAP.TightRows.uncross
#print axioms MAP.TightRows.uncross_on

#print axioms MAP.BasicPoint.exists_spanning
#print axioms MAP.BasicPoint.exists_spanning_nonneg
#print axioms MAP.BasicPoint.exists_box_spanning

#print axioms MAP.TightRows.exists_basis
#print axioms MAP.TightRows.exists_basis_box
#print axioms MAP.TightRows.exists_sparse
#print axioms MAP.TightRows.jain_count

#print axioms MAP.Residual.Jain.reserve
#print axioms MAP.Residual.safe_after
#print axioms MAP.Residual.lift_after
#print axioms MAP.Residual.cost_after
#print axioms MAP.Residual.HeavyPoint.round
#print axioms MAP.Residual.supported_heavy
#print axioms MAP.Residual.jain
#print axioms MAP.Near.bound
#print axioms MAP.Near.no_small
#print axioms MAP.Near.necessary

#print axioms MAP.Laminar.mark_cover
#print axioms MAP.Laminar.mark_cover_chains
#print axioms MAP.Sparse.mem_irregular

#print axioms MAP.Sparse.Designated.not_crossing
#print axioms MAP.Sparse.AtThree.laminar
#print axioms MAP.Sparse.mark_designated

#print axioms MAP.Sparse.get_three
#print axioms MAP.Sparse.get_four
#print axioms MAP.Sparse.charge_bound
#print axioms MAP.Sparse.support_card_le
#print axioms MAP.Sparse.irregular_window
#print axioms MAP.Sparse.average_threshold
#print axioms MAP.Sparse.limit_bound
#print axioms MAP.Sparse.eventually_branching

#print axioms MAP.Laminar.card_le_charge
#print axioms MAP.Sparse.Designated.region
#print axioms MAP.Sparse.hit_bound
#print axioms MAP.Sparse.threshold_bound
#print axioms MAP.Sparse.finite_bound
#print axioms MAP.Sparse.Sample.optimum_attained
#print axioms MAP.Sparse.Sample.optimum_le
#print axioms MAP.Sparse.sparse_support
#print axioms MAP.Sparse.branching_lower

#print axioms MAP.Near.value_atTop
#print axioms MAP.Near.eventually_necessary_mul
#print axioms MAP.Near.eventually_necessary
#print axioms MAP.Near.necessary_sequence

#print axioms MAP.Network.critical_cost
#print axioms MAP.Endpoint.confined_paid
#print axioms MAP.Flexibility.ChargeSet.confined_cycle
#print axioms MAP.Endpoint.charge_unboxed
#print axioms MAP.Endpoint.remaining_le
#print axioms MAP.Endpoint.remaining_drop
#print axioms MAP.Saving.tangent
#print axioms MAP.Saving.optimize
#print axioms MAP.Saving.normalized
#print axioms MAP.Saving.slack_limit

#print axioms MAP.Network.merge_surjective
#print axioms MAP.Network.merge_instance
#print axioms MAP.Network.merge_card_lt
#print axioms MAP.Network.merge_block_card
#print axioms MAP.Network.merge_lift
#print axioms MAP.Endpoint.merge_excess
#print axioms MAP.Endpoint.merge_unused
#print axioms MAP.Endpoint.heavy_boundary

#print axioms MAP.Endpoint.separator_choice
#print axioms MAP.Matching.merge_exposed
#print axioms MAP.Endpoint.merge_exposure
#print axioms MAP.Endpoint.cycle_buy

#print axioms MAP.Bridgeless.two_cut_iff
#print axioms MAP.Network.feasible_iff_connected
#print axioms MAP.Network.three_halves_on
#print axioms MAP.Network.positive_support

#print axioms MAP.Endpoint.saving_step
#print axioms MAP.Saving.recurse
#print axioms MAP.Saving.mass_bounds
#print axioms MAP.Saving.bound
#print axioms MAP.Saving.quadratic
#print axioms MAP.Saving.sample_bound
#print axioms MAP.Saving.sample_normalized
#print axioms MAP.Saving.relative_slack
#print axioms MAP.Saving.necessary_branching

#print axioms MAP.Face.first_contact
#print axioms MAP.Face.first_contact_bounds
#print axioms MAP.Face.basis_of_annihilator
#print axioms MAP.Face.length_le_card

#print axioms MAP.Residual.fractional_heavy
#print axioms MAP.JainProgress.potential_bumped
#print axioms MAP.JainProgress.fractional_lt
#print axioms MAP.JainProgress.selection_cost
#print axioms MAP.JainProgress.selection_safe

#print axioms MAP.Network.Iso.blockOf
#print axioms MAP.Network.Iso.isInstance
#print axioms MAP.Network.Iso.cutBounds
#print axioms MAP.Network.Iso.feasible
#print axioms MAP.Network.Iso.excess

#print axioms MAP.Flexibility.ChargeSet.old_exit
#print axioms MAP.Flexibility.ChargeSet.prescribed_exists
#print axioms MAP.Endpoint.cycle_buy_of_realizes

#print axioms MAP.Sparse.average_dyadic
#print axioms MAP.Sparse.marked_bound
#print axioms MAP.Sparse.three_cut
#print axioms MAP.Sparse.four_cut

#print axioms MAP.Endpoint.saving_step_cost

#print axioms MAP.Approx.cut_progress
#print axioms MAP.Approx.cost_progress
#print axioms MAP.Approx.initial_bound
#print axioms MAP.Saving.grid_error
#print axioms MAP.Saving.optimize_approx
#print axioms MAP.Saving.integral_suffices
#print axioms MAP.Saving.trivial_suffices
