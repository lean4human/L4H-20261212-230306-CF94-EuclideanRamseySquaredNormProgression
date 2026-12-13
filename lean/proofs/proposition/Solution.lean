import Target

open scoped InnerProductSpace

private theorem squaredNormAffine {n : ℕ} (a d : EuclideanSpace ℝ (Fin n))
    (t : ℝ) :
    ‖a + t • d‖ ^ 2 =
      ‖d‖ ^ 2 * t ^ 2 + (2 * ⟪a, d⟫_ℝ) * t + ‖a‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · intro n M a d U _ hU
    refine ⟨2 * ⟪a, d⟫_ℝ, ‖a‖ ^ 2, fun k => ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, squaredNormAffine, hU]
  · intro n a d R hR
    have ht : (2 : ℕ) • d = (2 : ℝ) • d := by
      simpa only [Nat.cast_ofNat] using (Nat.cast_smul_eq_nsmul ℝ 2 d).symm
    rw [ht, squaredNormAffine, norm_add_sq_real, ← hR]
    ring
