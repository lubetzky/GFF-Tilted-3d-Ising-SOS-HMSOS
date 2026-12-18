-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferFields
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

/-! # Energy estimates for restricting negative Sobolev fields -/

public section

namespace TiltedIsing.Impl.Height

open MeasureTheory Real Set
open TiltedIsing.Impl.Transfer
open scoped RealInnerProductSpace InnerProductSpace BigOperators ContDiff

noncomputable section

local notation "Plane" => ℝ × ℝ
local notation "L²[" U "]" => Lp ℝ 2 (CorrectionRectangle.measure U)
local notation "Energy[" U "]" => WithLp 2 (L²[U] × WithLp 2 (L²[U] × L²[U]))

private def frequency (a b : ℝ) (n : ℕ) := π * (n + 1) / (b - a)

private def sineDerivative (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  √(2 / (b - a)) * frequency a b n * cos (π * (n + 1) * ((x - a) / (b - a)))

private theorem continuous_sineDerivative (a b : ℝ) (n : ℕ) :
    Continuous (sineDerivative a b n) := by
  unfold sineDerivative
  fun_prop

private theorem hasDerivAt_intervalSineMode (a b : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (intervalSineMode a b n) (sineDerivative a b n x) x := by
  have h := ((hasDerivAt_id x).sub_const a).div_const (b - a)
  have h' := ((h.const_mul (π * (n + 1 : ℝ))).sin).const_mul (√(2 / (b - a)))
  unfold intervalSineMode sineDerivative frequency
  convert h' using 1 <;> simp only [id_eq, div_eq_mul_inv] <;> ring

private theorem hasDerivAt_sineDerivative (a b : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (sineDerivative a b n)
      (-frequency a b n ^ 2 * intervalSineMode a b n x) x := by
  have h := ((hasDerivAt_id x).sub_const a).div_const (b - a)
  have h' := ((h.const_mul (π * (n + 1 : ℝ))).cos).const_mul
    (√(2 / (b - a)) * frequency a b n)
  unfold sineDerivative intervalSineMode frequency at *
  convert h' using 1 <;> simp only [id_eq, div_eq_mul_inv] <;> ring

private def modeDx (U : CorrectionRectangle) (j : ℕ × ℕ) (z : Plane) : ℝ :=
  sineDerivative U.lower.1 U.upper.1 j.1 z.1 *
    intervalSineMode U.lower.2 U.upper.2 j.2 z.2

private def modeDy (U : CorrectionRectangle) (j : ℕ × ℕ) (z : Plane) : ℝ :=
  intervalSineMode U.lower.1 U.upper.1 j.1 z.1 *
    sineDerivative U.lower.2 U.upper.2 j.2 z.2

private theorem continuous_modeDx (U : CorrectionRectangle) (j : ℕ × ℕ) :
    Continuous (modeDx U j) :=
  ((continuous_sineDerivative _ _ _).comp continuous_fst).mul
    ((continuous_intervalSineMode _ _ _).comp continuous_snd)

private theorem continuous_modeDy (U : CorrectionRectangle) (j : ℕ × ℕ) :
    Continuous (modeDy U j) :=
  ((continuous_intervalSineMode _ _ _).comp continuous_fst).mul
    ((continuous_sineDerivative _ _ _).comp continuous_snd)

private theorem hasDerivAt_modeDx (U : CorrectionRectangle) (j : ℕ × ℕ) (x y : ℝ) :
    HasDerivAt (fun t => U.sineMode j (t, y)) (modeDx U j (x, y)) x := by
  simpa only [CorrectionRectangle.sineMode, modeDx] using
    (hasDerivAt_intervalSineMode U.lower.1 U.upper.1 j.1 x).mul_const
      (intervalSineMode U.lower.2 U.upper.2 j.2 y)

private theorem hasDerivAt_modeDy (U : CorrectionRectangle) (j : ℕ × ℕ) (x y : ℝ) :
    HasDerivAt (fun t => U.sineMode j (x, t)) (modeDy U j (x, y)) y := by
  simpa only [CorrectionRectangle.sineMode, modeDy] using
    (hasDerivAt_intervalSineMode U.lower.2 U.upper.2 j.2 y).const_mul
      (intervalSineMode U.lower.1 U.upper.1 j.1 x)

private theorem hasDerivAt_modeDxx (U : CorrectionRectangle) (j : ℕ × ℕ) (x y : ℝ) :
    HasDerivAt (fun t => modeDx U j (t, y))
      (-frequency U.lower.1 U.upper.1 j.1 ^ 2 * U.sineMode j (x, y)) x := by
  simpa only [CorrectionRectangle.sineMode, modeDx, mul_assoc] using
    (hasDerivAt_sineDerivative U.lower.1 U.upper.1 j.1 x).mul_const
      (intervalSineMode U.lower.2 U.upper.2 j.2 y)

private theorem hasDerivAt_modeDyy (U : CorrectionRectangle) (j : ℕ × ℕ) (x y : ℝ) :
    HasDerivAt (fun t => modeDy U j (x, t))
      (-frequency U.lower.2 U.upper.2 j.2 ^ 2 * U.sineMode j (x, y)) y := by
  unfold modeDy CorrectionRectangle.sineMode
  convert (hasDerivAt_sineDerivative U.lower.2 U.upper.2 j.2 y).const_mul
    (intervalSineMode U.lower.1 U.upper.1 j.1 x) using 1
  ring

private theorem continuous_memLp_rectangle (U : CorrectionRectangle) {f : Plane → ℝ}
    (hf : Continuous f) : MemLp f 2 U.measure := by
  let K := Set.Icc U.lower.1 U.upper.1 ×ˢ Set.Icc U.lower.2 U.upper.2
  have hc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  exact (ae_restrict_mem U.measurableSet_window).mono
    (fun z hz => hC z ⟨⟨hz.1.1.le, hz.1.2⟩, ⟨hz.2.1.le, hz.2.2⟩⟩)

private theorem integral_modeDx_mul (U W : CorrectionRectangle) (j : ℕ × ℕ)
    {f fx : Plane → ℝ} (hf : Continuous f) (hfx : Continuous fx)
    (hderiv : ∀ x y, HasDerivAt (fun t => f (t, y)) (fx (x, y)) x)
    (hl : ∀ y, f (U.lower.1, y) = 0) (hu : ∀ y, f (U.upper.1, y) = 0) :
    (∫ z, fx z * modeDx W j z ∂U.measure) =
      frequency W.lower.1 W.upper.1 j.1 ^ 2 * ∫ z, f z * W.sineMode j z ∂U.measure := by
  rw [U.measure_eq_prod, integral_prod_symm, integral_prod_symm, ← integral_const_mul]
  · apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    simp only [← intervalIntegral.integral_of_le U.width_pos.le]
    have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := U.lower.1) (b := U.upper.1) (fun x _ => hderiv x y) (fun x _ => hasDerivAt_modeDxx W j x y)
      ((hfx.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      ((continuous_const.mul ((W.continuous_sineMode j).comp
        (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)
    simp only [hl, hu, zero_mul, sub_self, zero_sub] at hi
    simp_rw [show ∀ x, f (x, y) *
      (-frequency W.lower.1 W.upper.1 j.1 ^ 2 * W.sineMode j (x, y)) =
      (-frequency W.lower.1 W.upper.1 j.1 ^ 2) * (f (x, y) * W.sineMode j (x, y))
      by intro x; ring, intervalIntegral.integral_const_mul] at hi
    linarith
  · rw [← U.measure_eq_prod]
    exact (continuous_memLp_rectangle U hf).integrable_mul
      (continuous_memLp_rectangle U (W.continuous_sineMode j))
  · rw [← U.measure_eq_prod]
    exact (continuous_memLp_rectangle U hfx).integrable_mul
      (continuous_memLp_rectangle U (continuous_modeDx W j))

private theorem integral_modeDy_mul (U W : CorrectionRectangle) (j : ℕ × ℕ)
    {f fy : Plane → ℝ} (hf : Continuous f) (hfy : Continuous fy)
    (hderiv : ∀ x y, HasDerivAt (fun t => f (x, t)) (fy (x, y)) y)
    (hl : ∀ x, f (x, U.lower.2) = 0) (hu : ∀ x, f (x, U.upper.2) = 0) :
    (∫ z, fy z * modeDy W j z ∂U.measure) =
      frequency W.lower.2 W.upper.2 j.2 ^ 2 * ∫ z, f z * W.sineMode j z ∂U.measure := by
  rw [U.measure_eq_prod, integral_prod, integral_prod, ← integral_const_mul]
  · apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    simp only [← intervalIntegral.integral_of_le U.height_pos.le]
    have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := U.lower.2) (b := U.upper.2) (fun y _ => hderiv x y) (fun y _ => hasDerivAt_modeDyy W j x y)
      ((hfy.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((continuous_const.mul ((W.continuous_sineMode j).comp
        (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
    simp only [hl, hu, zero_mul, sub_self, zero_sub] at hi
    simp_rw [show ∀ y, f (x, y) *
      (-frequency W.lower.2 W.upper.2 j.2 ^ 2 * W.sineMode j (x, y)) =
      (-frequency W.lower.2 W.upper.2 j.2 ^ 2) * (f (x, y) * W.sineMode j (x, y))
      by intro y; ring, intervalIntegral.integral_const_mul] at hi
    linarith
  · rw [← U.measure_eq_prod]
    exact (continuous_memLp_rectangle U hf).integrable_mul
      (continuous_memLp_rectangle U (W.continuous_sineMode j))
  · rw [← U.measure_eq_prod]
    exact (continuous_memLp_rectangle U hfy).integrable_mul
      (continuous_memLp_rectangle U (continuous_modeDy W j))

/-- Smooth slice derivatives and zero trace on the edges of a rectangle. -/
private structure RectangleDirichletTest (U : CorrectionRectangle) where
  value : Plane → ℝ
  dx : Plane → ℝ
  dy : Plane → ℝ
  continuous_value : Continuous value
  continuous_dx : Continuous dx
  continuous_dy : Continuous dy
  hasDerivAt_x : ∀ x y, HasDerivAt (fun t => value (t, y)) (dx (x, y)) x
  hasDerivAt_y : ∀ x y, HasDerivAt (fun t => value (x, t)) (dy (x, y)) y
  left_zero : ∀ y, value (U.lower.1, y) = 0
  right_zero : ∀ y, value (U.upper.1, y) = 0
  bottom_zero : ∀ x, value (x, U.lower.2) = 0
  top_zero : ∀ x, value (x, U.upper.2) = 0

private def sineDirichletTest (U : CorrectionRectangle) (j : ℕ × ℕ) :
    RectangleDirichletTest U where
  value := U.sineMode j
  dx := modeDx U j
  dy := modeDy U j
  continuous_value := U.continuous_sineMode j
  continuous_dx := continuous_modeDx U j
  continuous_dy := continuous_modeDy U j
  hasDerivAt_x := hasDerivAt_modeDx U j
  hasDerivAt_y := hasDerivAt_modeDy U j
  left_zero y := by simp [CorrectionRectangle.sineMode, (intervalSineMode_endpoints _ _ _).1]
  right_zero y := by simp [CorrectionRectangle.sineMode, (intervalSineMode_endpoints _ _ _).2]
  bottom_zero x := by simp [CorrectionRectangle.sineMode, (intervalSineMode_endpoints _ _ _).1]
  top_zero x := by simp [CorrectionRectangle.sineMode, (intervalSineMode_endpoints _ _ _).2]

private def extendedLp (U W : CorrectionRectangle) {f : Plane → ℝ} (hf : Continuous f) :
    L²[W] :=
  ((continuous_memLp_rectangle W hf).indicator U.measurableSet_window.nullMeasurableSet).toLp _

private theorem extendedLp_ae (U W : CorrectionRectangle) {f : Plane → ℝ}
    (hf : Continuous f) : extendedLp U W hf =ᵐ[W.measure] U.window.indicator f :=
  ((continuous_memLp_rectangle W hf).indicator U.measurableSet_window.nullMeasurableSet).coeFn_toLp

private theorem inner_extendedLp {U V W : CorrectionRectangle}
    (hUV : U.window ⊆ V.window) (hVW : V.window ⊆ W.window)
    {f g : Plane → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ⟪extendedLp U W hf, extendedLp V W hg⟫_ℝ = ∫ z, f z * g z ∂U.measure := by
  rw [L2.inner_def]
  calc
    _ = ∫ z, U.window.indicator (fun z => f z * g z) z ∂W.measure := by
      apply integral_congr_ae
      filter_upwards [extendedLp_ae U W hf, extendedLp_ae V W hg] with z hzf hzg
      by_cases hz : z ∈ U.window
      · simp [hzf, hzg, hz, hUV hz, mul_comm]
      · simp [hzf, hzg, hz]
    _ = _ := by
      rw [integral_indicator U.measurableSet_window, CorrectionRectangle.measure,
        Measure.restrict_restrict U.measurableSet_window, Set.inter_eq_left.mpr (hUV.trans hVW)]
      rfl

private def extendedEnergy {U : CorrectionRectangle} (W : CorrectionRectangle)
    (f : RectangleDirichletTest U) : Energy[W] :=
  WithLp.toLp 2 (extendedLp U W f.continuous_value,
    WithLp.toLp 2 (extendedLp U W f.continuous_dx, extendedLp U W f.continuous_dy))

private theorem inner_extendedEnergy {U V W : CorrectionRectangle}
    (hUV : U.window ⊆ V.window) (hVW : V.window ⊆ W.window)
    (f : RectangleDirichletTest U) (g : RectangleDirichletTest V) :
    ⟪extendedEnergy W f, extendedEnergy W g⟫_ℝ =
      (∫ z, f.value z * g.value z ∂U.measure) +
        ((∫ z, f.dx z * g.dx z ∂U.measure) + (∫ z, f.dy z * g.dy z ∂U.measure)) := by
  simp only [extendedEnergy, WithLp.prod_inner_apply,
    inner_extendedLp hUV hVW]

private def energyMode (U W : CorrectionRectangle) (j : ℕ × ℕ) : Energy[W] :=
  (√(1 + U.eigenvalue j))⁻¹ • extendedEnergy W (sineDirichletTest U j)

private theorem sqrt_eigen_pos (U : CorrectionRectangle) (j : ℕ × ℕ) :
    0 < √(1 + U.eigenvalue j) := Real.sqrt_pos_of_pos (by linarith [U.eigenvalue_pos j])

private theorem inner_extendedEnergy_mode {U W : CorrectionRectangle}
    (hUW : U.window ⊆ W.window) (f : RectangleDirichletTest U) (j : ℕ × ℕ) :
    ⟪extendedEnergy W f, energyMode W W j⟫_ℝ =
      √(1 + W.eigenvalue j) * ∫ z, f.value z * W.sineMode j z ∂U.measure := by
  rw [energyMode, real_inner_smul_right, inner_extendedEnergy hUW (Subset.rfl)]
  simp only [sineDirichletTest]
  rw [integral_modeDx_mul U W j f.continuous_value f.continuous_dx
        f.hasDerivAt_x f.left_zero f.right_zero,
    integral_modeDy_mul U W j f.continuous_value f.continuous_dy
        f.hasDerivAt_y f.bottom_zero f.top_zero]
  have he : frequency W.lower.1 W.upper.1 j.1 ^ 2 +
      frequency W.lower.2 W.upper.2 j.2 ^ 2 = W.eigenvalue j := rfl
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + W.eigenvalue j by linarith [W.eigenvalue_pos j])
  have hfactor : (√(1 + W.eigenvalue j))⁻¹ * (1 + W.eigenvalue j) =
      √(1 + W.eigenvalue j) := by
    calc
      _ = (√(1 + W.eigenvalue j))⁻¹ * (√(1 + W.eigenvalue j) ^ 2) := by
        rw [hsq]
      _ = _ := by rw [pow_two, inv_mul_cancel_left₀ (sqrt_eigen_pos W j).ne']
  let I := ∫ z, f.value z * W.sineMode j z ∂U.measure
  change _ * (I + (_ * I + _ * I)) = _ * I
  calc
    _ = (√(1 + W.eigenvalue j))⁻¹ * ((1 + W.eigenvalue j) * I) := by
      rw [← he]
      ring
    _ = _ := by rw [← mul_assoc, hfactor]

private theorem orthonormal_energyMode {U W : CorrectionRectangle}
    (hUW : U.window ⊆ W.window) : Orthonormal ℝ (energyMode U W) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [energyMode, real_inner_smul_left, energyMode, real_inner_smul_right,
    inner_extendedEnergy (Subset.rfl) hUW, ← inner_extendedEnergy (W := U) (Subset.rfl) (Subset.rfl),
    ← real_inner_smul_right, ← energyMode, inner_extendedEnergy_mode (Subset.rfl)]
  change _ * (_ * (∫ z, U.sineMode i z * U.sineMode j z ∂U.measure)) = _
  rw [U.integral_sineMode_mul]
  split_ifs with hij
  · subst j
    rw [mul_one, inv_mul_cancel₀ (sqrt_eigen_pos U i).ne']
  · simp

private def rectangleEnergySynthesis {U W : CorrectionRectangle}
    (hUW : U.window ⊆ W.window) :
    HmsosRectangleSobolevField U 1 →ₗᵢ[ℝ] Energy[W] :=
  (orthonormal_energyMode hUW).orthogonalFamily.linearIsometry

private theorem rectangleEnergySynthesis_single {U W : CorrectionRectangle}
    (hUW : U.window ⊆ W.window) (j : ℕ × ℕ) :
    rectangleEnergySynthesis hUW (lp.single 2 j 1) = energyMode U W j := by
  classical
  rw [rectangleEnergySynthesis, OrthogonalFamily.linearIsometry_apply_single]
  simp

private theorem sobolevWeight_one (U : CorrectionRectangle) (j : ℕ × ℕ) :
    hmsosSobolevWeight U 1 j = (√(1 + U.eigenvalue j))⁻¹ := by
  rw [hmsosSobolevWeight, show -(1 : ℝ) / 2 = -(1 / 2) by ring,
    Real.rpow_neg (by linarith [U.eigenvalue_pos j]), Real.sqrt_eq_rpow]

private theorem hasSum_energyPairing {U W : CorrectionRectangle}
    (hUW : U.window ⊆ W.window) (f : RectangleDirichletTest U)
    (v : HmsosRectangleSobolevField W 1) :
    HasSum (fun j => HmsosRectangleSobolevField.coefficient v j *
      (∫ z, f.value z * W.sineMode j z ∂U.measure))
      ⟪rectangleEnergySynthesis (W := W) (U := W) (Subset.rfl) v, extendedEnergy W f⟫ := by
  let h := orthonormal_energyMode (U := W) (W := W) (Subset.rfl)
  have hs := (h.orthogonalFamily.hasSum_linearIsometry v).mapL
    (innerSL ℝ (extendedEnergy W f))
  rw [show (innerSL ℝ (extendedEnergy W f))
      (h.orthogonalFamily.linearIsometry v) =
      ⟪rectangleEnergySynthesis (W := W) (U := W) (Subset.rfl) v, extendedEnergy W f⟫ by
        rw [real_inner_comm]
        rfl] at hs
  convert hs using 1
  funext j
  simp only [coe_innerSL_apply, LinearIsometry.toSpanSingleton_apply, real_inner_smul_right,
    inner_extendedEnergy_mode hUW, HmsosRectangleSobolevField.coefficient, sobolevWeight_one]
  rw [div_inv_eq_mul, mul_assoc]

private theorem energyPairing_ofL2 {U W : CorrectionRectangle}
    (hUW : U.window ⊆ W.window) (f : RectangleDirichletTest U)
    (g : Plane → ℝ) (hg : MemLp g 2 W.measure) :
    ⟪rectangleEnergySynthesis (W := W) (U := W) (Subset.rfl)
        (hmsosRectangleSobolevOfL2 W 1 zero_le_one (hg.toLp g)), extendedEnergy W f⟫ =
        ∫ z, g z * f.value z ∂U.measure := by
  let F := extendedLp U W f.continuous_value
  have hF (j : ℕ × ℕ) : W.sineBasis.repr F j =
      ∫ z, f.value z * W.sineMode j z ∂U.measure := by
    rw [W.sineBasis_repr]
    calc
      _ = ∫ z, U.window.indicator (fun z => f.value z * W.sineMode j z) z ∂W.measure := by
        apply integral_congr_ae
        filter_upwards [extendedLp_ae U W f.continuous_value] with z hz
        by_cases h : z ∈ U.window <;> simp [F, hz, h, mul_comm]
      _ = _ := by
        rw [integral_indicator U.measurableSet_window, CorrectionRectangle.measure,
          Measure.restrict_restrict_of_subset hUW]
        rfl
  have he := hasSum_energyPairing hUW f
    (hmsosRectangleSobolevOfL2 W 1 zero_le_one (hg.toLp g))
  have hparseval := W.sineBasis.hasSum_inner_mul_inner (hg.toLp g) F
  simp only [← W.sineBasis.repr_apply_apply] at hparseval
  have heq (j : ℕ × ℕ) :
      HmsosRectangleSobolevField.coefficient
        (hmsosRectangleSobolevOfL2 W 1 zero_le_one (hg.toLp g)) j =
        W.sineBasis.repr (hg.toLp g) j := by
    rw [hmsosRectangleSobolevOfL2_coefficient, W.sineBasis_repr]
  simp_rw [heq, ← hF] at he
  have heq' (j : ℕ × ℕ) : ⟪hg.toLp g, W.sineBasis j⟫ =
      W.sineBasis.repr (hg.toLp g) j := by rw [real_inner_comm, ← W.sineBasis.repr_apply_apply]
  simp_rw [heq'] at hparseval
  rw [he.unique hparseval, L2.inner_def]
  calc
    _ = ∫ z, U.window.indicator (fun z => g z * f.value z) z ∂W.measure := by
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp, extendedLp_ae U W f.continuous_value] with z hgz hfz
      by_cases h : z ∈ U.window <;> simp [F, hgz, hfz, h, mul_comm]
    _ = _ := by
      rw [integral_indicator U.measurableSet_window, CorrectionRectangle.measure,
        Measure.restrict_restrict_of_subset hUW]
      rfl

/-- Continuous restriction between the two negative Dirichlet spaces at
order one. Its adjoint extends positive Dirichlet tests by zero. -/
def rectangleSobolevRestrictOne {U W : CorrectionRectangle}
    (hUW : U.window ⊆ W.window) :
    HmsosRectangleSobolevField W 1 →L[ℝ] HmsosRectangleSobolevField U 1 :=
  ContinuousLinearMap.adjoint (rectangleEnergySynthesis hUW).toContinuousLinearMap ∘L
    (rectangleEnergySynthesis (W := W) (U := W) (Subset.rfl)).toContinuousLinearMap

/-- For a locally square-integrable function, order-one restriction agrees
with taking the actual sine integrals on the smaller rectangle. -/
theorem rectangleSobolevRestrictOne_ofL2 {U W : CorrectionRectangle}
    (hUW : U.window ⊆ W.window) (g : Plane → ℝ)
    (hW : MemLp g 2 W.measure) (hU : MemLp g 2 U.measure) :
    rectangleSobolevRestrictOne hUW
      (hmsosRectangleSobolevOfL2 W 1 zero_le_one (hW.toLp g)) =
        hmsosRectangleSobolevOfL2 U 1 zero_le_one (hU.toLp g) := by
  classical
  apply Subtype.ext
  funext j
  let v := hmsosRectangleSobolevOfL2 W 1 zero_le_one (hW.toLp g)
  change (rectangleSobolevRestrictOne hUW v) j =
    hmsosSobolevWeight U 1 j * U.sineBasis.repr (hU.toLp g) j
  calc
    _ = ⟪rectangleSobolevRestrictOne hUW v, lp.single 2 j (1 : ℝ)⟫ := by
      simp only [lp.inner_single_right, RCLike.inner_apply, conj_trivial, one_mul]
    _ = _ := by
      change ⟪ContinuousLinearMap.adjoint (rectangleEnergySynthesis hUW).toContinuousLinearMap
        (rectangleEnergySynthesis (W := W) (U := W) (Subset.rfl) v), lp.single 2 j 1⟫ = _
      rw [ContinuousLinearMap.adjoint_inner_left, LinearIsometry.coe_toContinuousLinearMap,
        rectangleEnergySynthesis_single, energyMode, real_inner_smul_right, energyPairing_ofL2 hUW,
        sobolevWeight_one, U.sineBasis_repr]
      congr 1
      apply integral_congr_ae
      filter_upwards [hU.coeFn_toLp] with z hz
      simp [sineDirichletTest, hz, mul_comm]

private theorem smooth_contDiff_product (f : HmsosSmoothTest) :
    ContDiff ℝ ∞ (hmsosTestOnProduct f) := by
  let e := ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans
    (LinearEquiv.finTwoArrow ℝ ℝ)).toContinuousLinearEquiv
  exact f.2.1.comp e.symm.contDiff

private def smoothDirichletTest (U : CorrectionRectangle) (f : HmsosSmoothTest)
    (hf : tsupport (hmsosTestOnProduct f) ⊆ interior U.window) : RectangleDirichletTest U := by
  let F := hmsosTestOnProduct f
  have hF : ContDiff ℝ ∞ F := smooth_contDiff_product f
  have hd : Differentiable ℝ F := hF.differentiable (by simp)
  have hc : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have hi : interior U.window =
      Ioo U.lower.1 U.upper.1 ×ˢ Ioo U.lower.2 U.upper.2 := by
    rw [CorrectionRectangle.window, interior_prod_eq, interior_Ioc, interior_Ioc]
  have hz (z : Plane) (h : z ∉ interior U.window) : F z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hz => h (hf hz))
  refine ⟨F, fun z => fderiv ℝ F z (1, 0), fun z => fderiv ℝ F z (0, 1),
    hF.continuous, hc.clm_apply continuous_const, hc.clm_apply continuous_const, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro x y
    have h := (hd (x, y)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
    exact h.hasDerivAt
  · intro x y
    have h := (hd (x, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
    exact h.hasDerivAt
  · intro y; apply hz; simp [hi]
  · intro y; apply hz; simp [hi]
  · intro x; apply hz; simp [hi]
  · intro x; apply hz; simp [hi]

/-- Evaluation of a smooth Dirichlet test is continuous in the order-one
negative Sobolev norm of any containing rectangle. -/
def rectangleSobolevSmoothPairingOne {U W : CorrectionRectangle}
    (_hUW : U.window ⊆ W.window) (f : HmsosSmoothTest)
    (hf : tsupport (hmsosTestOnProduct f) ⊆ interior U.window) :
    HmsosRectangleSobolevField W 1 →L[ℝ] ℝ :=
  (innerSL ℝ (extendedEnergy W (smoothDirichletTest U f hf))) ∘L
    (rectangleEnergySynthesis (U := W) (W := W) (Subset.rfl)).toContinuousLinearMap

/-- The continuous evaluation at order one is the required absolutely
summable sine expansion on that rectangle. -/
theorem hasSum_rectangleSobolevSmoothPairingOne (U : CorrectionRectangle)
    (f : HmsosSmoothTest) (hf : tsupport (hmsosTestOnProduct f) ⊆ interior U.window)
    (v : HmsosRectangleSobolevField U 1) :
    HasSum (fun j => HmsosRectangleSobolevField.coefficient v j *
      hmsosTestSineCoefficient U f j)
      (rectangleSobolevSmoothPairingOne (Subset.rfl) f hf v) := by
  unfold rectangleSobolevSmoothPairingOne
  simp only [ContinuousLinearMap.comp_apply, coe_innerSL_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  rw [real_inner_comm]
  convert hasSum_energyPairing (Subset.rfl) (smoothDirichletTest U f hf) v using 1
  funext j
  congr 1
  unfold hmsosTestSineCoefficient
  simp only [smoothDirichletTest]
  simp only [mul_comm]

end
end TiltedIsing.Impl.Height
end
