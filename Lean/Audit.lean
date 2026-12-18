import CubicSepticRankRays

/-!
# Kernel Axiom Audit for `CubicSepticRankRays`

Verifies that every audited theorem in `CubicSepticRankRays` depends only on the standard Lean axioms
(`propext`, `Classical.choice`, and `Quot.sound`), with zero `sorryAx`, zero `native_decide`,
and zero custom axioms.
-/

-- Pillar 1: Shifted Septic Last-Height Exponents and Uniform Tube Cutoff
#print axioms CubicSepticRankRays.exterior_minor_pos
#print axioms CubicSepticRankRays.exterior_minor_exponents_at_two
#print axioms CubicSepticRankRays.exterior_minor_eq_at_two
#print axioms CubicSepticRankRays.septic_proper_subspace_exp
#print axioms CubicSepticRankRays.septic_full_space_exp
#print axioms CubicSepticRankRays.septic_sharp_exponents
#print axioms CubicSepticRankRays.general_subspace_exponent_bounds
#print axioms CubicSepticRankRays.shifted_tube_height_compression
#print axioms CubicSepticRankRays.uniform_shifted_last_height_on_space
#print axioms CubicSepticRankRays.septic_uniform_shifted_last_height
#print axioms CubicSepticRankRays.septic_moving_objective_budget

-- Shared Cubic Algebra
#print axioms CubicSepticRankRays.normForm_factorization
#print axioms CubicSepticRankRays.normForm_nonneg
#print axioms CubicSepticRankRays.normForm_eq_zero_iff
#print axioms CubicSepticRankRays.int_normForm_eq_zero_iff
#print axioms CubicSepticRankRays.cbrt_basis_linIndep
#print axioms CubicSepticRankRays.cbrt_not_in_cbrt_field

-- Pillar 2: Sharp Rank-9 / Rank-10 Logarithmic Power-Law Boundary
#print axioms CubicSepticRankRays.SymmetricTrilinearForm.cubic_add
#print axioms CubicSepticRankRays.SymmetricTrilinearForm.cubic_add_smul
#print axioms CubicSepticRankRays.SymmetricTrilinearForm.cubic_expand_three
#print axioms CubicSepticRankRays.SymmetricTrilinearForm.local_nonneg_cubic_grad_hessian
#print axioms CubicSepticRankRays.SymmetricTrilinearForm.polar_trilinear_annihilation_diag
#print axioms CubicSepticRankRays.SymmetricTrilinearForm.polar_trilinear_annihilation
#print axioms CubicSepticRankRays.rank_nine_block_bound
#print axioms CubicSepticRankRays.geom_times_poly_sum_bound
#print axioms CubicSepticRankRays.power_law_aggregation
#print axioms CubicSepticRankRays.unitU_norm_and_gt_one
#print axioms CubicSepticRankRays.unitV_norm_and_gt_one
#print axioms CubicSepticRankRays.int_cube_sub_two_cube_ne_zero
#print axioms CubicSepticRankRays.cbrt2_rational_elimination_identity
#print axioms CubicSepticRankRays.log_unit_ratio_irrational
#print axioms CubicSepticRankRays.dirichlet_infinitely_many
#print axioms CubicSepticRankRays.baker_wustholz_index_separation
#print axioms CubicSepticRankRays.no_logarithmic_power_law
#print axioms CubicSepticRankRays.rank_ten_counterexample_structure
#print axioms CubicSepticRankRays.rank_ten_unconditional_loglog_peaks
#print axioms CubicSepticRankRays.pure_cubic_unit_coord_approx
#print axioms CubicSepticRankRays.rank_ten_integer_unit_loglog_peaks

-- Pillar 3: Dependent-Block Ternary Distance-5 Code, Golay 11-Block Recovery, and Obstruction
#print axioms CubicSepticRankRays.pure_cubic_polars_vanish
#print axioms CubicSepticRankRays.injOn_ball_iff_minDist
#print axioms CubicSepticRankRays.minDist_ge_five_iff_ball2_inj
#print axioms CubicSepticRankRays.card_hammingBall_two
#print axioms CubicSepticRankRays.quadratic_recovery_coord_lower_bound
#print axioms CubicSepticRankRays.D_conf_sq_and_symm
#print axioms CubicSepticRankRays.extended_golay_wt_dvd3
#print axioms CubicSepticRankRays.extended_golay_minDist_six
#print axioms CubicSepticRankRays.golay_minDist_five
#print axioms CubicSepticRankRays.golay_exact_weight_five
#print axioms CubicSepticRankRays.golay_bijective_on_ball2
#print axioms CubicSepticRankRays.golay_explicit_radicands
#print axioms CubicSepticRankRays.obs_codeword_weight_three
#print axioms CubicSepticRankRays.transverseHess_pos_def
#print axioms CubicSepticRankRays.obs_exact_critical_identity
#print axioms CubicSepticRankRays.obs_no_rational_block_alignment
