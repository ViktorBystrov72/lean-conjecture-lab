import ConjectureLab.ShiftedArraysRowSeries
import ConjectureLab.ShiftedArraysRowAlgorithm
import ConjectureLab.ShiftedArraysPartitions
import ConjectureLab.ShiftedArraysModular
import ConjectureLab.ShiftedArraysCoprime
import ConjectureLab.ShiftedArraysReciprocal
import ConjectureLab.ShiftedArraysSignature
import ConjectureLab.ShiftedArraysCompression
import ConjectureLab.ShiftedArraysIndex
import ConjectureLab.ShiftedArraysBinaryBound
import ConjectureLab.ShiftedArraysChannels
import ConjectureLab.ShiftedArraysSeries

open ConjectureLab.ShiftedArraysTable

-- Transport the published order-six theorem to the general count.
example (n : ℕ) :
    count (n + 6) 3 + 2 * count (n + 3) 3 + 5 * count (n + 2) 3 =
      4 * count (n + 5) 3 + count n 3 := by
  simpa only [column_three] using ConjectureLab.ShiftedArrays.recurrence n

#print axioms valid_iff
#print axioms column_three
#print axioms inclusion_exclusion
#print axioms Partitions.class_sum
#print axioms Partitions.count_eq_partition_sum
#print axioms count_eq_row
#print axioms row_monic_degree
#print axioms row_of_certificate
#print axioms Ramps.count_run
#print axioms Ramps.count_boundary
#print axioms Ramps.no_room
#print axioms Ramps.marked
#print axioms Ramps.common_falling
#print axioms Ramps.count_falling
#print axioms Ramps.row_eq
#print axioms Ramps.row_horner
#print axioms Ramps.support
#print axioms Ramps.boundary_lower
#print axioms Ramps.coefficient_lower
#print axioms Ramps.forward_at
#print axioms Ramps.forward_lower
#print axioms state_count
#print axioms count_eq_transfer
#print axioms Channels.channel_zero
#print axioms Channels.transition
#print axioms Channels.truncation
#print axioms Channels.binary_gate
#print axioms Channels.binary_step
#print axioms Channels.orbit
#print axioms Channels.coeff_eq
#print axioms Channels.fixed
#print axioms Channels.edge
#print axioms Channels.odd_count_even
#print axioms Channels.order_of_half_witness
#print axioms recurrence_of_certificate
#print axioms characteristic_recurrence
#print axioms stable_rank
#print axioms Stable.kernel_layers
#print axioms RankIndex.weight_ne_zero
#print axioms RankIndex.weight_prime
#print axioms RankIndex.rank_gt
#print axioms stable_rank_iff
#print axioms rank_before_three
#print axioms rank_before_prime
#print axioms Common.rank
#print axioms rank_char_two
#print axioms rank_char_odd
#print axioms uniform_stable_rank
#print axioms uniform_stable_rank_iff
#print axioms uniform_exponent_iff
#print axioms charpoly_trailing
#print axioms stable_matrix
#print axioms stable_certificate
#print axioms stable_recurrence
#print axioms order_of_witness
#print axioms boundary_identity
#print axioms sharp_cutoff
#print axioms row_generating_function
#print axioms row_recurrence_cutoff
#print axioms RowSeries.a250354
#print axioms RowSeries.a250355
#print axioms Orbit.adjoint
#print axioms Orbit.stable_back
#print axioms Orbit.start_preimage
#print axioms Orbit.moment_zero
#print axioms Orbit.moment_vanish
#print axioms Orbit.moment_count
#print axioms Orbit.moment_recurrence
#print axioms column_determinant
#print axioms column_denominator
#print axioms column_generating_function
#print axioms column_order_lower_bound
#print axioms Binary.kernel_step
#print axioms Binary.prev_spec
#print axioms Binary.tau_run
#print axioms Binary.tau_one
#print axioms Binary.seq_zero
#print axioms Binary.seq_vanish
#print axioms Binary.seq_count
#print axioms Binary.column_tail
#print axioms Binary.minor
#print axioms odd_column_lower_bound
#print axioms odd_binary_gap
#print axioms Certificate.initial_rows
#print axioms Certificate.row1
#print axioms Certificate.row2
#print axioms Certificate.row3
#print axioms Certificate.row4
#print axioms Certificate.row5
#print axioms Certificate.row6
#print axioms Certificate.row7
#print axioms Certificate.column1
#print axioms Certificate.column2
#print axioms Certificate.column3
#print axioms Certificate.column4
#print axioms Certificate.column5
#print axioms Certificate.column6
#print axioms Certificate.column7
#print axioms Certificate.minimal1
#print axioms Certificate.minimal2
#print axioms Certificate.minimal3
#print axioms Certificate.minimal4
#print axioms Certificate.minimal5
#print axioms Certificate.minimal6
#print axioms Certificate.minimal7
#print axioms order_iff_coprime
#print axioms column_order_formula
#print axioms column_fraction_of_prefix
#print axioms order_iff_hankel_rank
#print axioms order_iff_hankel
#print axioms hankel_square
#print axioms Hankel.block_one
#print axioms Hankel.block_two
#print axioms Hankel.pick_lift
#print axioms Hankel.projection
#print axioms Hankel.restricted_denominator
#print axioms Hankel.block_congruence
#print axioms Hankel.signed_square
#print axioms Hankel.stable_signature
#print axioms column_leading_sign
#print axioms order_iff_cyclic
#print axioms Hankel.shifted_square
#print axioms Reciprocal.fixed_square
#print axioms Reciprocal.prefix_splits
#print axioms Reciprocal.signed_det
#print axioms Reciprocal.signed_square
#print axioms Reciprocal.abs_det
#print axioms Reciprocal.rank
#print axioms Reciprocal.order_iff_rank
#print axioms Reciprocal.minimal_iff
#print axioms Compression.moments
#print axioms Compression.pairing_unit
#print axioms Compression.complement
#print axioms Compression.IsComplement.rows
#print axioms Compression.IsComplement.cols
#print axioms Compression.numerator
#print axioms Compression.IsComplement.evolve
#print axioms Compression.reciprocal
#print axioms Modular.det_bound
#print axioms Modular.independent_iff
#print axioms Modular.lift_order
#print axioms Modular.prime_test
#print axioms Modular.primes
#print axioms Modular.full_order
#print axioms Modular.exists_witness
#print axioms Modular.order_iff_witness
#print axioms Modular.minimal_iff_witness
