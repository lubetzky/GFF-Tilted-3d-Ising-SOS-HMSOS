-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeDyadicTraceDilation
public import TiltedIsing.Impl.RG.ReferenceLatticeBubbleAngular

/-! # Annular cutoff difference for arbitrary lattice dilation -/

public section

open Bornology Filter MeasureTheory
open scoped Topology BigOperators Pointwise

namespace TiltedIsing.Impl.RG

/-- The difference of the two squared cutoff weights vanishes near the origin. -/
theorem referenceLattice_dilated_cutoff_difference_inner
    (χ : ReferenceLatticeProfile) (a : ℝ) (ha : 0 < a) (q : ℝ × ℝ)
    (hq : momentumNorm q ≤ min 1 a) :
    χ.chi (a⁻¹ • q) ^ 2 - χ.chi q ^ 2 = 0 := by
  have hs : momentumNorm (a⁻¹ • q) ≤ 1 := by
    change momentumNorm (a⁻¹ * q.1, a⁻¹ * q.2) ≤ 1
    rw [momentumNorm_scale q a⁻¹ (inv_pos.mpr ha)]
    have hqa : momentumNorm q ≤ a := le_trans hq (min_le_right _ _)
    have := mul_le_mul_of_nonneg_left hqa (le_of_lt (inv_pos.mpr ha))
    simpa [ne_of_gt ha] using this
  rw [χ.chi_one _ hs, χ.chi_one _ (le_trans hq (min_le_left _ _))]
  ring

/-- The same difference vanishes outside a bounded momentum disk. -/
theorem referenceLattice_dilated_cutoff_difference_outer
    (χ : ReferenceLatticeProfile) (a : ℝ) (ha : 0 < a) (q : ℝ × ℝ)
    (hq : max 2 (2 * a) ≤ momentumNorm q) :
    χ.chi (a⁻¹ • q) ^ 2 - χ.chi q ^ 2 = 0 := by
  have hs : 2 ≤ momentumNorm (a⁻¹ • q) := by
    change 2 ≤ momentumNorm (a⁻¹ * q.1, a⁻¹ * q.2)
    rw [momentumNorm_scale q a⁻¹ (inv_pos.mpr ha)]
    have hqa : 2 * a ≤ momentumNorm q := le_trans (le_max_right _ _) hq
    have := mul_le_mul_of_nonneg_left hqa (le_of_lt (inv_pos.mpr ha))
    have heq : a⁻¹ * (2 * a) = 2 := by field_simp
    rwa [heq] at this
  rw [χ.chi_zero _ hs, χ.chi_zero _ (le_trans (le_max_left _ _) hq)]
  ring

/-- The annular squared-cutoff difference in physical momentum coordinates. -/
noncomputable def referenceLatticeDilatedCutoffDifference
    (χ : ReferenceLatticeProfile) (a : ℝ) (q : ℝ × ℝ) : ℂ :=
  ((χ.chi (a⁻¹ • q) ^ 2 - χ.chi q ^ 2 : ℝ) : ℂ)

/-- The annular cutoff difference is continuous. -/
theorem referenceLatticeDilatedCutoffDifference_continuous
    (χ : ReferenceLatticeProfile) (a : ℝ) :
    Continuous (referenceLatticeDilatedCutoffDifference χ a) := by
  apply Complex.continuous_ofReal.comp
  exact ((χ.chi_contDiff.continuous.comp ((continuous_const : Continuous (fun _ : ℝ × ℝ => a⁻¹)).smul continuous_id)).pow 2).sub
    (χ.chi_contDiff.continuous.pow 2)

/-- The annular cutoff difference has compact support. -/
theorem referenceLatticeDilatedCutoffDifference_hasCompactSupport
    (χ : ReferenceLatticeProfile) (a : ℝ) (ha : 0 < a) :
    HasCompactSupport (referenceLatticeDilatedCutoffDifference χ a) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ × ℝ) (max 2 (2 * a)))
  apply Function.support_subset_iff'.mpr
  intro q hq
  have hd : max 2 (2 * a) < ‖q‖ := by
    have hq' : ¬ ‖q‖ ≤ max 2 (2 * a) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hq
    exact lt_of_not_ge hq'
  have hm : max 2 (2 * a) ≤ momentumNorm q :=
    le_trans (le_of_lt hd) (momentumProductNorm_le q)
  simp [referenceLatticeDilatedCutoffDifference,
    referenceLattice_dilated_cutoff_difference_outer χ a ha q hm]

/-- The continuum annular quadratic trace integrand. -/
noncomputable def referenceLatticeDilatedTraceIntegrand
    (χ : ReferenceLatticeProfile) (a : ℝ) (ω : Bool) (q : ℝ × ℝ) : ℂ :=
  referenceLatticeDilatedCutoffDifference χ a q *
    (referenceDensityShellDispersion ω q ^ 2)⁻¹

/-- The annular trace integrand is continuous, including at the origin. -/
theorem referenceLatticeDilatedTraceIntegrand_continuous
    (χ : ReferenceLatticeProfile) (a : ℝ) (ha : 0 < a) (ω : Bool) :
    Continuous (referenceLatticeDilatedTraceIntegrand χ a ω) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases hq : q = 0
  · subst q
    have hr : 0 < min 1 a := lt_min (by norm_num) ha
    have hn : ∀ᶠ x : ℝ × ℝ in 𝓝 0, momentumNorm x < min 1 a := by
      have hc : Continuous momentumNorm := by fun_prop [momentumNorm]
      have hc0 : momentumNorm (0 : ℝ × ℝ) < min 1 a := by simpa [momentumNorm] using hr
      exact hc.continuousAt.eventually (Iio_mem_nhds hc0)
    have hz : (fun _ : ℝ × ℝ => (0 : ℂ)) =ᶠ[𝓝 0]
        referenceLatticeDilatedTraceIntegrand χ a ω := by
      filter_upwards [hn] with x hx
      simp [referenceLatticeDilatedTraceIntegrand, referenceLatticeDilatedCutoffDifference,
        referenceLattice_dilated_cutoff_difference_inner χ a ha x hx.le]
    exact continuousAt_const.congr_of_eventuallyEq hz.symm
  · have hd : referenceDensityShellDispersion ω q ≠ 0 := by
      intro h
      apply hq
      cases ω <;> simp [referenceDensityShellDispersion, referenceDensityDiracDispersion,
        Complex.ext_iff] at h <;> ext <;> simp_all
    have hc : Continuous (referenceDensityShellDispersion ω) := by
      rw [referenceDensityShellDispersion_eq_linearMap]
      exact (referenceDensityShellDispersionLinearMap ω).continuous
    exact (referenceLatticeDilatedCutoffDifference_continuous χ a).continuousAt.mul
      ((hc.continuousAt.pow 2).inv₀ (pow_ne_zero 2 hd))

/-- The continuum annular trace integrand has compact support. -/
theorem referenceLatticeDilatedTraceIntegrand_hasCompactSupport
    (χ : ReferenceLatticeProfile) (a : ℝ) (ha : 0 < a) (ω : Bool) :
    HasCompactSupport (referenceLatticeDilatedTraceIntegrand χ a ω) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ × ℝ) (max 2 (2 * a)))
  apply Function.support_subset_iff'.mpr
  intro q hq
  have hd : max 2 (2 * a) < ‖q‖ := by
    have hq' : ¬ ‖q‖ ≤ max 2 (2 * a) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hq
    exact lt_of_not_ge hq'
  have hm : max 2 (2 * a) ≤ momentumNorm q :=
    le_trans (le_of_lt hd) (momentumProductNorm_le q)
  simp [referenceLatticeDilatedTraceIntegrand, referenceLatticeDilatedCutoffDifference,
    referenceLattice_dilated_cutoff_difference_outer χ a ha q hm]

/-- Half-shifted Riemann sums of the annular trace integrand converge on a box. -/
theorem referenceLatticeDilatedTraceIntegrand_riemann_tendsto
    (χ : ReferenceLatticeProfile) (a : ℝ) (ha : 0 < a) (ω : Bool)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    Tendsto (referenceDensityHalfShiftedComplexRiemannSumSeq (Set.Icc u v)
      (fun _ x => referenceLatticeDilatedTraceIntegrand χ a ω
        (referenceLatticeBubbleDualMap B x))) atTop
      (𝓝 (∫ x in Set.Icc u v, referenceLatticeDilatedTraceIntegrand χ a ω
        (referenceLatticeBubbleDualMap B x))) := by
  have hc := referenceLatticeDilatedTraceIntegrand_continuous χ a ha ω
  have hu : UniformContinuous (referenceLatticeDilatedTraceIntegrand χ a ω) :=
    hc.uniformContinuous_of_tendsto_cocompact
      (referenceLatticeDilatedTraceIntegrand_hasCompactSupport χ a ha ω).is_zero_at_infty
  have hT := referenceLatticeBubbleDualMap_uniformContinuous B
  have hi : IntegrableOn (fun x => referenceLatticeDilatedTraceIntegrand χ a ω
      (referenceLatticeBubbleDualMap B x)) (Set.Icc u v) :=
    (hc.comp hT.continuous).continuousOn.integrableOn_compact isCompact_Icc
  apply referenceDensityHalfShiftedComplexRiemannSumSeq_tendsto_integral _ _ _
    (hc.comp hT.continuous) (hu.comp hT) hi (Metric.isBounded_Icc _ _)
    measurableSet_Icc Set.ordConnected_Icc.null_frontier
  intro ε hε
  exact Filter.Eventually.of_forall fun n x => by simpa using hε

/-- The physical-space integral of the annular trace integrand vanishes. -/
theorem referenceLatticeDilatedTraceIntegrand_integral
    (χ : ReferenceLatticeProfile) (a : ℝ) (ha : 0 < a) (ω : Bool) :
    (∫ q : ℝ × ℝ, referenceLatticeDilatedTraceIntegrand χ a ω q) = 0 := by
  simpa [referenceLatticeDilatedTraceIntegrand, referenceLatticeDilatedCutoffDifference] using
    referenceLattice_dilated_cutoff_difference_integral χ a ha ω

/-- The Riemann convergence also holds along the ultraviolet dyadic meshes. -/
theorem referenceLatticeDilatedTraceIntegrand_dyadic_riemann_tendsto
    (χ : ReferenceLatticeProfile) (a : ℝ) (ha : 0 < a) (ω : Bool)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    Tendsto (fun N : ℕ => referenceDensityHalfShiftedComplexRiemannSumSeq (Set.Icc u v)
      (fun _ x => referenceLatticeDilatedTraceIntegrand χ a ω
        (referenceLatticeBubbleDualMap B x)) (2 ^ N - 1)) atTop
      (𝓝 (∫ x in Set.Icc u v, referenceLatticeDilatedTraceIntegrand χ a ω
        (referenceLatticeBubbleDualMap B x))) := by
  have hpow : Tendsto (fun N : ℕ => (2 : ℕ) ^ N) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact (referenceLatticeDilatedTraceIntegrand_riemann_tendsto χ a ha ω B u v).comp
    ((tendsto_sub_atTop_nat 1).comp hpow)

/-- The annular trace integral also vanishes in invertible dual coordinates. -/
theorem referenceLatticeDilatedTraceIntegrand_dual_integral
    (χ : ReferenceLatticeProfile) (a : ℝ) (ha : 0 < a) (ω : Bool)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    (∫ x : Fin 2 → ℝ, referenceLatticeDilatedTraceIntegrand χ a ω
      (referenceLatticeBubbleDualMap B x)) = 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := (2 * Real.pi) • (B⁻¹).transpose
  have hdet : M.det = (2 * Real.pi) ^ 2 * B.det⁻¹ := by
    simp [M, Matrix.det_smul, Matrix.det_transpose, Matrix.det_nonsing_inv]
  have hM : M.det ≠ 0 := by rw [hdet]; positivity
  have hmap (x : Fin 2 → ℝ) : referenceLatticeBubbleDualMap B x =
      referenceLatticeMatrixApply M (x 0, x 1) := by
    simp [M, referenceLatticeBubbleDualMap, referenceLatticeMatrixApply_smul_matrix]
  simp_rw [hmap, referenceLatticeBubble_matrix_integral M hM
    (referenceLatticeDilatedTraceIntegrand χ a ω)
    (referenceLatticeDilatedTraceIntegrand_continuous χ a ha ω),
    referenceLatticeDilatedTraceIntegrand_integral χ a ha ω, smul_zero]

/-- A dual-coordinate bound for any physical momentum radius. -/
theorem referenceLatticeBubbleDualMap_coordinate_bound_of_radius
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (x : Fin 2 → ℝ)
    (r : ℝ) (hx : momentumNorm (referenceLatticeBubbleDualMap B x) ≤ r) :
    ∀ i, |x i| ≤ (2 * Real.pi)⁻¹ * (referenceLatticeEntrySum B.transpose * r) := by
  have hE : 0 ≤ referenceLatticeEntrySum B.transpose := by
    simp only [referenceLatticeEntrySum]
    positivity
  obtain ⟨h0, h1⟩ := referenceLatticeMatrixApply_abs_le B.transpose
    (referenceLatticeBubbleDualMap B x)
  have hp : 0 < (2 * Real.pi)⁻¹ := by positivity
  have hb := mul_le_mul_of_nonneg_left hx hE
  have hrec := referenceLatticeBubbleDualMap_recover B hB x
  have hc0 := congrArg Prod.fst hrec
  have hc1 := congrArg Prod.snd hrec
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hc0 hc1
  intro i
  fin_cases i
  · change |x 0| ≤ _
    rw [hc0, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (h0.trans hb) hp.le
  · change |x 1| ≤ _
    rw [hc1, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (h1.trans hb) hp.le

/-- A sufficiently large dual-coordinate box captures the zero annular integral. -/
theorem referenceLatticeDilatedTraceIntegrand_box_integral
    (χ : ReferenceLatticeProfile) (a : ℝ) (ha : 0 < a) (ω : Bool)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (R : ℝ) (hR : (2 * Real.pi)⁻¹ *
      (referenceLatticeEntrySum B.transpose * max 2 (2 * a)) ≤ R) :
    (∫ x in Set.Icc (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R),
      referenceLatticeDilatedTraceIntegrand χ a ω (referenceLatticeBubbleDualMap B x)) = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact referenceLatticeDilatedTraceIntegrand_dual_integral χ a ha ω B hB
  · intro x hx
    have hnorm : ¬ momentumNorm (referenceLatticeBubbleDualMap B x) ≤ max 2 (2 * a) := by
      intro hn
      apply hx
      have hb := referenceLatticeBubbleDualMap_coordinate_bound_of_radius B hB x _ hn
      constructor <;> intro i
      · exact (abs_le.mp (le_trans (hb i) hR)).1
      · exact (abs_le.mp (le_trans (hb i) hR)).2
    have hz := referenceLattice_dilated_cutoff_difference_outer χ a ha
      (referenceLatticeBubbleDualMap B x) (le_of_not_ge hnorm)
    simp [referenceLatticeDilatedTraceIntegrand, referenceLatticeDilatedCutoffDifference, hz]

/-- On a box containing the support, the dyadic annular Riemann sums tend to zero. -/
theorem referenceLatticeDilatedTraceIntegrand_dyadic_riemann_tendsto_zero
    (χ : ReferenceLatticeProfile) (a : ℝ) (ha : 0 < a) (ω : Bool)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (R : ℝ) (hR : (2 * Real.pi)⁻¹ *
      (referenceLatticeEntrySum B.transpose * max 2 (2 * a)) ≤ R) :
    Tendsto (fun N : ℕ => referenceDensityHalfShiftedComplexRiemannSumSeq
      (Set.Icc (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R))
      (fun _ x => referenceLatticeDilatedTraceIntegrand χ a ω
        (referenceLatticeBubbleDualMap B x)) (2 ^ N - 1)) atTop (𝓝 0) := by
  simpa only [referenceLatticeDilatedTraceIntegrand_box_integral χ a ha ω B hB R hR] using
    referenceLatticeDilatedTraceIntegrand_dyadic_riemann_tendsto χ a ha ω B
      (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R)

/-- An arbitrary lattice dilation rescales the cutoff argument at each mode. -/
theorem referenceLatticeCutoffMultiplier_dilate_argument
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (a : ℝ) (ha : 0 < a) (N : ℕ) (k : ℤ × ℤ) :
    referenceLatticeCutoffMultiplier χ (a • B) N k =
      χ.chi (a⁻¹ • ((referenceDensityPhysicalCutoffScale N)⁻¹ •
        referenceLatticeModeMomentum B k)) := by
  rw [referenceLatticeCutoffMultiplier, referenceLatticeModeMomentum_dilate B hB a ha k]
  congr 1
  rw [smul_smul, smul_smul, mul_comm]

/-- The raw propagator at a dilated lattice is its cutoff times the scaled uncut multiplier. -/
theorem referenceLatticeRawPropagatorMultiplier_dilate_argument
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (a : ℝ) (ha : 0 < a) (N : ℕ) (ω : Bool) (k : ℤ × ℤ) :
    referenceLatticeRawPropagatorMultiplier χ (a • B) N ω k =
      (χ.chi (a⁻¹ • ((referenceDensityPhysicalCutoffScale N)⁻¹ •
        referenceLatticeModeMomentum B k)) : ℂ) * (a : ℂ) *
          referenceLatticeUncutMultiplier B ω k := by
  have h := referenceLatticeUncutMultiplier_dilate B hB a ha ω k
  simp only [referenceLatticeUncutMultiplier] at h ⊢
  rw [referenceLatticeRawPropagatorMultiplier,
    referenceLatticeCutoffMultiplier_dilate_argument χ B hB a ha N k]
  rw [div_eq_mul_inv, h]
  ring

/-- The finite quadratic trace difference is the annular cutoff difference
    multiplied by the square of the uncut multiplier, mode by mode. -/
theorem referenceLattice_raw_quadratic_dilation_difference
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (a : ℝ) (ha : 0 < a) (N : ℕ) (ω : Bool) (k : ℤ × ℤ) :
    referenceLatticeRawPropagatorMultiplier χ (a • B) N ω k ^ 2 -
      (a : ℂ) ^ 2 * referenceLatticeRawPropagatorMultiplier χ B N ω k ^ 2 =
    (a : ℂ) ^ 2 * referenceLatticeDilatedCutoffDifference χ a
      ((referenceDensityPhysicalCutoffScale N)⁻¹ • referenceLatticeModeMomentum B k) *
      referenceLatticeUncutMultiplier B ω k ^ 2 := by
  rw [referenceLatticeRawPropagatorMultiplier_dilate_argument χ B hB a ha N ω k]
  unfold referenceLatticeRawPropagatorMultiplier referenceLatticeCutoffMultiplier
    referenceLatticeDilatedCutoffDifference referenceLatticeUncutMultiplier
  push_cast
  ring

/-- The sampled annular integrand equals the rescaled modewise trace difference. -/
theorem referenceLattice_dilated_trace_sample
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (a : ℝ) (ha : 0 < a) (N : ℕ) (ω : Bool) (k : ℤ × ℤ) :
    (a : ℂ) ^ 2 * ((referenceDensityPhysicalCutoffScale N)⁻¹ : ℂ) ^ 2 *
      referenceLatticeDilatedTraceIntegrand χ a ω
        (referenceLatticeBubbleDualMap B (referenceDensityTorusModeRiemannCenter N k)) =
    referenceLatticeRawPropagatorMultiplier χ (a • B) N ω k ^ 2 -
      (a : ℂ) ^ 2 * referenceLatticeRawPropagatorMultiplier χ B N ω k ^ 2 := by
  rw [referenceLattice_raw_quadratic_dilation_difference χ B hB a ha N ω k,
    referenceLatticeBubble_uncut_rescale B N ω k]
  rw [referenceLatticeBubbleDualMap_riemannCenter]
  simp only [referenceLatticeDilatedTraceIntegrand, referenceDensityShellDispersion,
    mul_pow, inv_pow]
  ring

/-- On a bounded box containing both retained sets, the annular Riemann sum
is the difference of the finite quadratic traces, with its dilation factor. -/
theorem referenceLattice_dilated_trace_riemann_eq_of_box
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (a : ℝ) (ha : 0 < a) (hD : (a • B).det ≠ 0)
    (N : ℕ) (ω : Bool) (s : Set (Fin 2 → ℝ)) (hs : IsBounded s)
    (hbox : ∀ k : ReferenceLatticeRetainedMode χ B hB N,
      referenceDensityTorusModeRiemannBase N k.1 ∈ s)
    (hboxD : ∀ k : ReferenceLatticeRetainedMode χ (a • B) hD N,
      referenceDensityTorusModeRiemannBase N k.1 ∈ s) :
    (a : ℂ) ^ 2 * referenceDensityHalfShiftedComplexRiemannSumSeq s
      (fun _ x => referenceLatticeDilatedTraceIntegrand χ a ω
        (referenceLatticeBubbleDualMap B x)) (referenceDensityTorusBubbleRiemannIndex N) =
    (∑ k : ReferenceLatticeRetainedMode χ (a • B) hD N,
      referenceLatticeRawPropagatorMultiplier χ (a • B) N ω k.1 ^ 2) -
    (a : ℂ) ^ 2 * (∑ k : ReferenceLatticeRetainedMode χ B hB N,
      referenceLatticeRawPropagatorMultiplier χ B N ω k.1 ^ 2) := by
  classical
  let n := referenceDensityTorusBubbleRiemannIndex N
  let m : ℝ := ((n + 1 : ℕ) : ℝ)
  have hm : m ≠ 0 := by dsimp [m]; positivity
  letI : Fintype ↑(s ∩ (m⁻¹ • (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))) :=
    (referenceLatticeBubble_scaledRegion_finite s hs m hm).fintype
  letI : Fintype {k : ℤ × ℤ // referenceDensityScaledRiemannPoint m k ∈ s} :=
    (referenceLatticeBubble_scaledModeRegion_finite s hs m hm).fintype
  let T : Set (ℤ × ℤ) := {k | referenceDensityScaledRiemannPoint m k ∈ s}
  letI : Fintype ↑T := by
    change Fintype {k : ℤ × ℤ // referenceDensityScaledRiemannPoint m k ∈ s}
    infer_instance
  have hbase (k : ℤ × ℤ) : referenceDensityScaledRiemannPoint m k =
      referenceDensityTorusModeRiemannBase N k := by
    rw [referenceDensityTorusModeRiemannBase_eq_scaledRiemannPoint]
    dsimp [m, n]
    rw [referenceDensityTorusBubbleRiemannIndex_add_one]
  have hsum (C : Matrix (Fin 2) (Fin 2) ℝ) (hC : C.det ≠ 0)
      (hcontain : ∀ k : ReferenceLatticeRetainedMode χ C hC N,
        referenceDensityTorusModeRiemannBase N k.1 ∈ s) :
      (∑ k : T, referenceLatticeRawPropagatorMultiplier χ C N ω k.1 ^ 2) =
      ∑ k : ReferenceLatticeRetainedMode χ C hC N,
        referenceLatticeRawPropagatorMultiplier χ C N ω k.1 ^ 2 := by
    have heq := referenceLatticeRetainedMode_sum_eq_tsum χ C hC N
      (fun k => referenceLatticeRawPropagatorMultiplier χ C N ω k ^ 2) (by
        intro k hk
        simp [referenceLatticeRawPropagatorMultiplier_eq_zero χ C N ω hk])
    rw [heq, ← tsum_fintype (L := SummationFilter.unconditional _)]
    apply tsum_subtype_eq_of_support_subset (s := T)
      (f := fun k : ℤ × ℤ => referenceLatticeRawPropagatorMultiplier χ C N ω k ^ 2)
    intro k hk
    by_contra hkT
    have hcut : referenceLatticeCutoffMultiplier χ C N k = 0 := by
      by_contra hn
      apply hkT
      change referenceDensityScaledRiemannPoint m k ∈ s
      rw [hbase]
      exact hcontain ⟨k, hn⟩
    exact hk (by simp [referenceLatticeRawPropagatorMultiplier_eq_zero χ C N ω hcut])
  have hscale : m = referenceDensityPhysicalCutoffScale N := by
    dsimp [m, n, referenceDensityPhysicalCutoffScale, referenceDensityUVScale]
    rw [referenceDensityTorusBubbleRiemannIndex_add_one]
    norm_cast
  rw [referenceLatticeBubbleDual_riemann_eq_modeSum]
  change (a : ℂ) ^ 2 * ((∑ k : T, referenceLatticeDilatedTraceIntegrand χ a ω
    (referenceLatticeBubbleDualMap B (referenceDensityScaledRiemannPoint m k.1 +
      referenceDensityHalfCellShift n))) / (((n + 1) ^ 2 : ℕ) : ℂ)) = _
  have hden : (((n + 1) ^ 2 : ℕ) : ℂ) = (m : ℂ) ^ 2 := by simp [m]
  rw [hden, div_eq_mul_inv, ← inv_pow, ← Complex.ofReal_inv]
  rw [show ((m⁻¹ : ℝ) : ℂ) = ((referenceDensityPhysicalCutoffScale N)⁻¹ : ℂ) by rw [hscale, Complex.ofReal_inv]]
  rw [show (a : ℂ) ^ 2 * ((∑ k : T, referenceLatticeDilatedTraceIntegrand χ a ω
    (referenceLatticeBubbleDualMap B (referenceDensityScaledRiemannPoint m k.1 +
      referenceDensityHalfCellShift n))) * ((referenceDensityPhysicalCutoffScale N)⁻¹ : ℂ) ^ 2) =
    ((a : ℂ) ^ 2 * ((referenceDensityPhysicalCutoffScale N)⁻¹ : ℂ) ^ 2) *
      ∑ k : T, referenceLatticeDilatedTraceIntegrand χ a ω
        (referenceLatticeBubbleDualMap B (referenceDensityScaledRiemannPoint m k.1 +
          referenceDensityHalfCellShift n)) by ring, Finset.mul_sum]
  simp_rw [hbase]
  change (∑ k : T, (a : ℂ) ^ 2 * ((referenceDensityPhysicalCutoffScale N)⁻¹ : ℂ) ^ 2 *
    referenceLatticeDilatedTraceIntegrand χ a ω
      (referenceLatticeBubbleDualMap B (referenceDensityTorusModeRiemannCenter N k.1))) = _
  simp_rw [referenceLattice_dilated_trace_sample χ B hB a ha N ω]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum (a • B) hD hboxD, hsum B hB hbox]

/-- Quadratic trace limits scale under any positive lattice dilation. -/
theorem referenceLattice_quadratic_trace_tendsto_dilate
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (a : ℝ) (ha : 0 < a) (hD : (a • B).det ≠ 0)
    (ω : Bool) (c : ℂ)
    (hc : Tendsto (fun N : ℕ => ∑ k : ReferenceLatticeRetainedMode χ B hB N,
      referenceLatticeRawPropagatorMultiplier χ B N ω k.1 ^ 2) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => ∑ k : ReferenceLatticeRetainedMode χ (a • B) hD N,
      referenceLatticeRawPropagatorMultiplier χ (a • B) N ω k.1 ^ 2)
      atTop (𝓝 ((a : ℂ) ^ 2 * c)) := by
  obtain ⟨R₁, hR₁⟩ := referenceLatticeBubbleDual_retained_mem_box χ B hB
  obtain ⟨R₂, hR₂⟩ := referenceLatticeBubbleDual_retained_mem_box χ (a • B) hD
  let R := max (max R₁ R₂) ((2 * Real.pi)⁻¹ *
    (referenceLatticeEntrySum B.transpose * max 2 (2 * a)))
  have h1 : R₁ ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : R₂ ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : (2 * Real.pi)⁻¹ * (referenceLatticeEntrySum B.transpose * max 2 (2 * a)) ≤ R :=
    le_max_right _ _
  have hbox {r : ℝ} (hr : r ≤ R) {x : Fin 2 → ℝ}
      (hx : x ∈ Set.Icc (fun _ : Fin 2 => -r) (fun _ : Fin 2 => r)) :
      x ∈ Set.Icc (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R) := by
    constructor <;> intro i
    · exact le_trans (neg_le_neg hr) (hx.1 i)
    · exact le_trans (hx.2 i) hr
  have hlim := (referenceLatticeDilatedTraceIntegrand_dyadic_riemann_tendsto_zero
    χ a ha ω B hB R h3).const_mul ((a : ℂ) ^ 2)
  simp only [mul_zero] at hlim
  have hdiff : Tendsto (fun N : ℕ =>
      (∑ k : ReferenceLatticeRetainedMode χ (a • B) hD N,
        referenceLatticeRawPropagatorMultiplier χ (a • B) N ω k.1 ^ 2) -
      (a : ℂ) ^ 2 * (∑ k : ReferenceLatticeRetainedMode χ B hB N,
        referenceLatticeRawPropagatorMultiplier χ B N ω k.1 ^ 2)) atTop (𝓝 0) := by
    apply hlim.congr'
    exact Filter.Eventually.of_forall fun N => by
      simpa [referenceDensityTorusBubbleRiemannIndex] using
        referenceLattice_dilated_trace_riemann_eq_of_box χ B hB a ha hD N ω
          (Set.Icc (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R))
          (Metric.isBounded_Icc _ _)
          (fun k => hbox h1 (hR₁ N k.1 k.2))
          (fun k => hbox h2 (hR₂ N k.1 k.2))
  have hadd := hdiff.add (hc.const_mul ((a : ℂ) ^ 2))
  simpa only [zero_add, sub_add_cancel] using hadd

/-- The polarized zero-transfer limits have geometric bounds uniform over
compact unit-volume shape families and all positive dilations. -/
theorem referenceLatticePolarizedZeroTransfer_dilated_uniform
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ S ∈ K, ∀ (hS : S.det ≠ 0)
      (a : ℝ), 0 < a → ∀ (hB : (a • S).det ≠ 0)
      (v : (ℤ × ℤ) → ℂ), Summable (fun p => ‖v p‖) → v 0 = 1 →
      ∃ b : Bool → ℕ → ℂ, (∀ ω r, Tendsto (fun N =>
        referenceLatticePolarizedZeroTransfer (referenceLatticeDatum χ (a • S) hB N) v ω r)
          atTop (𝓝 (b ω r))) ∧ ∀ ω r, ‖b ω r‖ ≤ C * c ^ r := by
  apply referenceLatticePolarizedZeroTransfer_uniform_of_quadratic_dilation χ K hK hdet hvol
  intro S _ hS a ha hB ω c hc
  exact referenceLattice_quadratic_trace_tendsto_dilate χ S hS a ha hB ω c hc

/-- A unit-volume shape dilated by the square root of an area has that area. -/
theorem referenceLatticeVolume_sqrt_area
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : referenceLatticeVolume S = 1)
    (V : ℝ) (hV : 0 ≤ V) : referenceLatticeVolume (Real.sqrt V • S) = V := by
  rw [referenceLatticeVolume_dilate, hS, mul_one, Real.sq_sqrt hV]

/-- The compact-shape bound in area coordinates, with one pair of constants
for every shape and every area at least one. -/
theorem referenceLatticePolarizedZeroTransfer_area_uniform
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ S ∈ K, ∀ (hS : S.det ≠ 0)
      (V : ℝ), 1 ≤ V → ∀ (hB : (Real.sqrt V • S).det ≠ 0)
      (v : (ℤ × ℤ) → ℂ), Summable (fun p => ‖v p‖) → v 0 = 1 →
      ∃ b : Bool → ℕ → ℂ, (∀ ω r, Tendsto (fun N =>
        referenceLatticePolarizedZeroTransfer (referenceLatticeDatum χ (Real.sqrt V • S) hB N)
          v ω r) atTop (𝓝 (b ω r))) ∧ ∀ ω r, ‖b ω r‖ ≤ C * c ^ r := by
  obtain ⟨C, c, hC, hc, h⟩ := referenceLatticePolarizedZeroTransfer_dilated_uniform
    χ K hK hdet hvol
  refine ⟨C, c, hC, hc, ?_⟩
  intro S hS hSdet V hV hB v hv hv0
  exact h S hS hSdet (Real.sqrt V) (Real.sqrt_pos.mpr (by linarith)) hB v hv hv0

end TiltedIsing.Impl.RG
