import ConjectureLab.Orourke.Distant

/-! Axiom audit of the distant-turn result and supporting statements. -/

-- ConjectureLab.Orourke.RemoteGrid
#print axioms OrourkeSofa.RemoteGrid.grid_pair_error
#print axioms OrourkeSofa.RemoteGrid.imag_le_norm
#print axioms OrourkeSofa.RemoteGrid.lower_transfer
#print axioms OrourkeSofa.RemoteGrid.upper_transfer
#print axioms OrourkeSofa.RemoteGrid.both_iff
#print axioms OrourkeSofa.RemoteGrid.lower_support
#print axioms OrourkeSofa.RemoteGrid.upper_support
#print axioms OrourkeSofa.RemoteGrid.shrink
#print axioms OrourkeSofa.RemoteGrid.parent_tolerance
#print axioms OrourkeSofa.RemoteGrid.two_errors
#print axioms OrourkeSofa.RemoteGrid.series

-- ConjectureLab.Orourke.RemoteGraph
#print axioms OrourkeSofa.RemoteGraph.walk_of_cover
#print axioms OrourkeSofa.RemoteGraph.parent_walk
#print axioms OrourkeSofa.RemoteGraph.passage_of_walk
#print axioms OrourkeSofa.RemoteGraph.leading_digit

-- ConjectureLab.Orourke.Translation
#print axioms OrourkeSofa.Translation.four_point_translation
#print axioms OrourkeSofa.Translation.press
#print axioms OrourkeSofa.Translation.clip_top
#print axioms OrourkeSofa.Translation.interval_criterion
#print axioms OrourkeSofa.Translation.shift_intersection
#print axioms OrourkeSofa.Translation.eroded_placement
#print axioms OrourkeSofa.Translation.clearance_placement

-- ConjectureLab.Orourke.RemoteRounding
#print axioms OrourkeSofa.Remote.transfer
#print axioms OrourkeSofa.Remote.factor

-- ConjectureLab.Orourke.RemoteMatrix
#print axioms OrourkeSofa.Remote.rotation_matrix
#print axioms OrourkeSofa.Remote.column_error

-- ConjectureLab.Orourke.RemotePassage
#print axioms OrourkeSofa.Remote.one_label
#print axioms OrourkeSofa.Remote.place_fits
#print axioms OrourkeSofa.Remote.switch
#print axioms OrourkeSofa.Remote.approach
#print axioms OrourkeSofa.Remote.depart

-- ConjectureLab.Orourke.RemoteCells
#print axioms OrourkeSofa.Remote.encode_trace
#print axioms OrourkeSofa.Remote.encode

-- ConjectureLab.Orourke.RemoteIntervals
#print axioms OrourkeSofa.Remote.ends_cover
#print axioms OrourkeSofa.Remote.ends_parent

-- ConjectureLab.Orourke.RemoteMaterial
#print axioms OrourkeSofa.Remote.material
#print axioms OrourkeSofa.Remote.cube_parent
#print axioms OrourkeSofa.Remote.site_parent
#print axioms OrourkeSofa.Remote.parent_count

-- ConjectureLab.Orourke.RemoteFacets
#print axioms OrourkeSofa.Remote.orientations
#print axioms OrourkeSofa.Remote.facet_parent
#print axioms OrourkeSofa.Remote.center_parent

-- ConjectureLab.Orourke.RemoteDecode
#print axioms OrourkeSofa.Remote.fill_cells
#print axioms OrourkeSofa.Remote.decode
#print axioms OrourkeSofa.Remote.realize

-- ConjectureLab.Orourke.RemoteRefinement
#print axioms OrourkeSofa.Remote.accepted_parent
#print axioms OrourkeSofa.Remote.refinement

-- ConjectureLab.Orourke.RemoteLine
#print axioms OrourkeSofa.Remote.First.row_lower
#print axioms OrourkeSofa.Remote.First.row_upper

-- ConjectureLab.Orourke.RemoteCorridor
#print axioms OrourkeSofa.Remote.rigid
#print axioms OrourkeSofa.Remote.entry_narrow

-- ConjectureLab.Orourke.RemoteChord
#print axioms OrourkeSofa.Remote.world_near
#print axioms OrourkeSofa.Remote.line_barrier
#print axioms OrourkeSofa.Remote.diagonal_barrier

-- ConjectureLab.Orourke.RemoteCritical
#print axioms OrourkeSofa.Remote.critical
#print axioms OrourkeSofa.Remote.corner

-- ConjectureLab.Orourke.RemoteDiameter
#print axioms OrourkeSofa.Remote.diameter_bound
#print axioms OrourkeSofa.Remote.long_event
#print axioms OrourkeSofa.Remote.support_chord
#print axioms OrourkeSofa.Remote.first_diameter

-- ConjectureLab.Orourke.RemoteNormalization
#print axioms OrourkeSofa.RemoteNormalization.continuous_place
#print axioms OrourkeSofa.RemoteNormalization.place_displacement
#print axioms OrourkeSofa.RemoteNormalization.place_fits_contacts
#print axioms OrourkeSofa.RemoteNormalization.mixed_contact_gaps_zero

-- ConjectureLab.Orourke.RemoteLength
#print axioms OrourkeSofa.Remote.relocated
#print axioms OrourkeSofa.Remote.change_length
#print axioms OrourkeSofa.Remote.change_strong
#print axioms OrourkeSofa.Remote.stabilized

-- ConjectureLab.Orourke.RemoteVolume
#print axioms OrourkeSofa.Remote.union_vol
#print axioms OrourkeSofa.Remote.cover_vol
#print axioms OrourkeSofa.Remote.solid_vol

-- ConjectureLab.Orourke.RemoteOrigin
#print axioms OrourkeSofa.Remote.recenter_vol
#print axioms OrourkeSofa.Remote.recenter_moves
#print axioms OrourkeSofa.Remote.support_inside

-- ConjectureLab.Orourke.RemoteFirst
#print axioms OrourkeSofa.Remote.First.full_row
#print axioms OrourkeSofa.Remote.first_count

-- ConjectureLab.Orourke.RemoteBounds
#print axioms OrourkeSofa.Remote.occupied_bound
#print axioms OrourkeSofa.Remote.bound_all
#print axioms OrourkeSofa.Remote.build
#print axioms OrourkeSofa.Remote.enclosure
#print axioms OrourkeSofa.Remote.gap
#print axioms OrourkeSofa.Remote.equality_cost

-- ConjectureLab.Orourke.RemoteExact
#print axioms OrourkeSofa.Remote.exact_series
#print axioms OrourkeSofa.Remote.finite_error
#print axioms OrourkeSofa.Remote.remainder_bound
#print axioms OrourkeSofa.Remote.approaching
#print axioms OrourkeSofa.Remote.sharp_bound

-- ConjectureLab.Orourke.RemoteEquality
#print axioms OrourkeSofa.Remote.occupancy_limit
#print axioms OrourkeSofa.Remote.equality_limit
#print axioms OrourkeSofa.Remote.equality_iff

-- ConjectureLab.Orourke.RemoteTheorem
#print axioms OrourkeSofa.Remote.universal
#print axioms OrourkeSofa.Remote.exact_value
#print axioms OrourkeSofa.Remote.sharp_finite
#print axioms OrourkeSofa.Remote.necessary_and_sufficient
#print axioms OrourkeSofa.Remote.passing_sequence
#print axioms OrourkeSofa.Remote.sharp_remainder

-- ConjectureLab.Orourke.RemoteSO3
#print axioms OrourkeSofa.Remote.matrix_action
#print axioms OrourkeSofa.Remote.matrix_mem
#print axioms OrourkeSofa.Remote.matrix_scale

-- ConjectureLab.Orourke.RemoteCharts
#print axioms OrourkeSofa.Remote.inverse_charts
#print axioms OrourkeSofa.Remote.matrix_inverse_chart

-- ConjectureLab.Orourke.RemoteSigns
#print axioms OrourkeSofa.Remote.rep_matrix
#print axioms OrourkeSofa.Remote.rep_sign
#print axioms OrourkeSofa.Remote.rep_cont

-- ConjectureLab.Orourke.RemoteLift
#print axioms OrourkeSofa.Remote.lift_reachability

-- ConjectureLab.Orourke.RemotePhysical
#print axioms OrourkeSofa.Remote.corridor_iff
#print axioms OrourkeSofa.Remote.to_physical
#print axioms OrourkeSofa.Remote.to_physical_strong
#print axioms OrourkeSofa.Remote.from_identity

-- ConjectureLab.Orourke.RemoteRotated
#print axioms OrourkeSofa.Remote.rotated_volume
#print axioms OrourkeSofa.Remote.allowed_rotated
#print axioms OrourkeSofa.Remote.travels.strong

-- ConjectureLab.Orourke.RemoteResult
#print axioms OrourkeSofa.Remote.physical_diameter
#print axioms OrourkeSofa.Remote.physical_upper
#print axioms OrourkeSofa.Remote.physical_value
#print axioms OrourkeSofa.Remote.physical_strong_value
#print axioms OrourkeSofa.Remote.physical_enclosure
#print axioms OrourkeSofa.Remote.physical_equality
#print axioms OrourkeSofa.Remote.physical_witness
#print axioms OrourkeSofa.Remote.physical_sequence
#print axioms OrourkeSofa.Remote.physical_error

-- ConjectureLab.Orourke.RemoteFinite
#print axioms OrourkeSofa.Remote.FiniteSearch.reachable_iff

-- ConjectureLab.Orourke.RemoteIncidence
#print axioms OrourkeSofa.Remote.Discrete.neighbors_iff
#print axioms OrourkeSofa.Remote.Discrete.touches_iff
#print axioms OrourkeSofa.Remote.Discrete.starts_iff

-- ConjectureLab.Orourke.RemoteGates
#print axioms OrourkeSofa.Remote.Discrete.rotation_delta
#print axioms OrourkeSofa.Remote.Discrete.gate_iff
#print axioms OrourkeSofa.Remote.Discrete.retained_iff

-- ConjectureLab.Orourke.RemoteCount
#print axioms OrourkeSofa.Remote.Discrete.success_iff
#print axioms OrourkeSofa.Remote.Discrete.integer_count

-- ConjectureLab.Orourke.RemoteSeries
#print axioms OrourkeSofa.Remote.Discrete.base_count
#print axioms OrourkeSofa.Remote.Discrete.integer_refinement
#print axioms OrourkeSofa.Remote.Discrete.integer_enclosure
#print axioms OrourkeSofa.Remote.Discrete.integer_witness
#print axioms OrourkeSofa.Remote.Discrete.integer_upper
#print axioms OrourkeSofa.Remote.Discrete.integer_sequence
#print axioms OrourkeSofa.Remote.Discrete.integer_series
#print axioms OrourkeSofa.Remote.Discrete.integer_lub
#print axioms OrourkeSofa.Remote.Discrete.certified_error
#print axioms OrourkeSofa.Remote.Discrete.integer_equality

-- ConjectureLab.Orourke.RemoteArithmetic
#print axioms OrourkeSofa.Remote.Arithmetic.arithmetic_count
#print axioms OrourkeSofa.Remote.Arithmetic.digit_range
#print axioms OrourkeSofa.Remote.Arithmetic.expansion
#print axioms OrourkeSofa.Remote.Arithmetic.binary_lub
#print axioms OrourkeSofa.Remote.Arithmetic.binary_error

-- ConjectureLab.Orourke.RemoteNested
#print axioms OrourkeSofa.Remote.Limit.coherent
#print axioms OrourkeSofa.Remote.Limit.nested_connected
#print axioms OrourkeSofa.Remote.Limit.branch
#print axioms OrourkeSofa.Remote.Limit.core_connected
#print axioms OrourkeSofa.Remote.Limit.core_volume
#print axioms OrourkeSofa.Remote.Limit.shell_distance

-- ConjectureLab.Orourke.RemoteHomothety
#print axioms OrourkeSofa.Remote.Limit.contraction_moves
#print axioms OrourkeSofa.Remote.Limit.copy_volume_nonneg
#print axioms OrourkeSofa.Remote.Limit.core_moves
#print axioms OrourkeSofa.Remote.Limit.homothetic_family
#print axioms OrourkeSofa.Remote.Limit.every_smaller_volume
#print axioms OrourkeSofa.Remote.Limit.volume_interval

-- ConjectureLab.Orourke.RemoteTrace
#print axioms OrourkeSofa.Remote.Limit.nested_reach
#print axioms OrourkeSofa.Remote.Limit.frames_of_moves
#print axioms OrourkeSofa.Remote.Limit.trace_limit
#print axioms OrourkeSofa.Remote.Limit.trace_iff_tests
#print axioms OrourkeSofa.Remote.Limit.trace_iff_copies
#print axioms OrourkeSofa.Remote.Limit.trace_maximum

-- ConjectureLab.Orourke.RemoteContinuum
#print axioms OrourkeSofa.Remote.Limit.lift_legal
#print axioms OrourkeSofa.Remote.Limit.path_iff
#print axioms OrourkeSofa.Remote.Limit.from_trace
#print axioms OrourkeSofa.Remote.Limit.trace_diameter
#print axioms OrourkeSofa.Remote.Limit.trace_physical
#print axioms OrourkeSofa.Remote.Limit.single_shape

-- ConjectureLab.Orourke.RemoteLabelPaths
#print axioms OrourkeSofa.Labels.separate
#print axioms OrourkeSofa.Labels.split_label
#print axioms OrourkeSofa.Labels.chain_of_closed_parts
#print axioms OrourkeSofa.Labels.finite_switch_cover

-- ConjectureLab.Orourke.RemoteCompactLift
#print axioms OrourkeSofa.Remote.Limit.lift_component
#print axioms OrourkeSofa.Remote.Limit.lift_spans
#print axioms OrourkeSofa.Remote.Limit.align_continuum

-- ConjectureLab.Orourke.RemoteRelaxed
#print axioms OrourkeSofa.Remote.Limit.forced
#print axioms OrourkeSofa.Remote.Limit.continuum_chord
#print axioms OrourkeSofa.Remote.Limit.continuum_box
#print axioms OrourkeSofa.Remote.Limit.continuum_trace
#print axioms OrourkeSofa.Remote.Limit.normalize_continuum
#print axioms OrourkeSofa.Remote.Limit.relaxed_maximum
#print axioms OrourkeSofa.Remote.Limit.relaxed_interval

-- ConjectureLab.Orourke.RemoteMaxima
#print axioms OrourkeSofa.Remote.Limit.code_floor
#print axioms OrourkeSofa.Remote.Limit.code_maximizes
#print axioms OrourkeSofa.Remote.Limit.read_encode
#print axioms OrourkeSofa.Remote.Limit.maximal_code
#print axioms OrourkeSofa.Remote.Limit.maximizers_iff
#print axioms OrourkeSofa.Remote.Limit.codes_exist
#print axioms OrourkeSofa.Remote.Limit.normalized_physical_code
#print axioms OrourkeSofa.Remote.Limit.attainment_iff

-- ConjectureLab.Orourke.RemoteClearance
#print axioms OrourkeSofa.Remote.Clearance.eroded_corridor
#print axioms OrourkeSofa.Remote.Clearance.passage_iff
#print axioms OrourkeSofa.Remote.Clearance.protected_volumes
#print axioms OrourkeSofa.Remote.Clearance.protected_lub
#print axioms OrourkeSofa.Remote.Clearance.protected_attainment
#print axioms OrourkeSofa.Remote.Clearance.robust_interval

-- ConjectureLab.Orourke.RemoteWallContact
#print axioms OrourkeSofa.Remote.Clearance.protect_cuts
#print axioms OrourkeSofa.Remote.Clearance.interior_passes
#print axioms OrourkeSofa.Remote.Clearance.open_interval
#print axioms OrourkeSofa.Remote.Clearance.wall_contact

-- ConjectureLab.Orourke.RemoteOpposition
#print axioms OrourkeSofa.Remote.Opposition.balance
#print axioms OrourkeSofa.Remote.Opposition.corrected_guard
#print axioms OrourkeSofa.Remote.Opposition.redistribute
#print axioms OrourkeSofa.Remote.Opposition.spaced_iff
#print axioms OrourkeSofa.Remote.Opposition.spaced_volumes
#print axioms OrourkeSofa.Remote.Opposition.spaced_lub
#print axioms OrourkeSofa.Remote.Opposition.opposed_bound

-- ConjectureLab.Orourke.RemoteWallPair
#print axioms OrourkeSofa.Remote.Opposition.trace_bound
#print axioms OrourkeSofa.Remote.Opposition.minimum_pair
#print axioms OrourkeSofa.Remote.Opposition.faces_of_zero
#print axioms OrourkeSofa.Remote.Opposition.unit_pair
#print axioms OrourkeSofa.Remote.Opposition.opposed_contacts
#print axioms OrourkeSofa.Remote.Opposition.weak_alternative

-- ConjectureLab.Orourke.Distant
#print axioms OrourkeSofa.Remote.Distant.profile
#print axioms OrourkeSofa.Remote.Distant.profile_lub
#print axioms OrourkeSofa.Remote.Distant.one_critical_copy
#print axioms OrourkeSofa.Remote.Distant.all_critical_copies
#print axioms OrourkeSofa.Remote.Distant.distant_turns
