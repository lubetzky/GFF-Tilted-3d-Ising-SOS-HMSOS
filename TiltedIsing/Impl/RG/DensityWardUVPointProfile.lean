-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardUVScalarRiemann
public import TiltedIsing.Impl.Reference.PlaneVectorFubini
import all TiltedIsing.Impl.Reference.C3WardUVScalarVolume
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

local notation "Plane" => ℝ × ℝ

private noncomputable def wardUVPointPhase (s : ℝ) (p y : Plane) : ℂ :=
  Complex.exp (Complex.I * ((p.1 * y.1 + p.2 * y.2) / s : ℝ))

private theorem wardUVPointPhase_norm (s : ℝ) (p y : Plane) :
    ‖wardUVPointPhase s p y‖ = 1 := by
  unfold wardUVPointPhase
  rw [mul_comm Complex.I]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem wardUVPointPhase_continuous (s : ℝ) :
    Continuous (fun z : Plane × Plane => wardUVPointPhase s z.2 z.1) := by
  unfold wardUVPointPhase
  fun_prop

/-- The continuous momentum coefficient of one signed smoothed UV order,
in the momentum units of the restored zero-stop test. -/
noncomputable def wardUVPointOrder (s : ℝ) (μ : VectorMeasure Plane ℂ)
    (p : Plane) : ℂ :=
  ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
    ((Real.exp ((p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) *
      ∫ᵛ y, wardUVPointPhase s p y ∂[ContinuousLinearMap.mul ℝ ℂ; μ])

/-- A finite signed UV order has a continuous Fourier profile, including at zero. -/
theorem continuous_wardUVPointOrder (s : ℝ) (μ : VectorMeasure Plane ℂ)
    [IsFiniteMeasure μ.variation] : Continuous (wardUVPointOrder s μ) := by
  have hCont : Continuous fun p : Plane =>
      ∫ᵛ y, wardUVPointPhase s p y ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
    apply VectorMeasure.continuous_of_dominated (bound := fun _ => 1)
    · intro p
      exact ((wardUVPointPhase_continuous s).comp
        (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    · exact fun p => Eventually.of_forall fun y => (wardUVPointPhase_norm s p y).le
    · exact integrable_const _
    · exact Eventually.of_forall fun y =>
        (wardUVPointPhase_continuous s).comp (continuous_const.prodMk continuous_id)
  unfold wardUVPointOrder
  exact continuous_const.mul ((by fun_prop : Continuous
    (fun p : Plane => (Real.exp ((p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ))).mul hCont)

/-- Testing the UV order profile gives the signed coefficient of the
volume-limit series by interchanging the Fourier and variation integrals. -/
theorem integral_mul_wardUVPointOrder (s : ℝ) (μ : VectorMeasure Plane ℂ)
    [IsFiniteMeasure μ.variation] (φ : Plane → ℂ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    (∫ p, φ p * wardUVPointOrder s μ p) =
      ∫ᵛ y, packet7C3WardUVPlaneTest s φ y ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  let c := ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹
  let a (p : Plane) := φ p * (Real.exp ((p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ)
  let f (y p : Plane) := a p * wardUVPointPhase s p y
  have ha : Continuous a := by dsimp [a]; fun_prop
  have hca : HasCompactSupport a := hc.mul_right
  have hi : Integrable a := ha.integrable_of_hasCompactSupport hca
  have hm : Continuous (Function.uncurry f) :=
    (ha.comp continuous_snd).mul (wardUVPointPhase_continuous s)
  have hj : Integrable (Function.uncurry f) (μ.variation.prod volume) := by
    have h := (integrable_const (μ := μ.variation) (1 : ℝ)).mul_prod hi.norm
    apply h.mono' hm.aestronglyMeasurable
    exact ae_of_all _ fun z => by simp [Function.uncurry, f, wardUVPointPhase_norm]
  have hInnerM : Measurable (fun y => ∫ p, f y p) :=
    (hm.stronglyMeasurable.integral_prod_right').measurable
  have hPhase (p : Plane) : Continuous (wardUVPointPhase s p) :=
    (wardUVPointPhase_continuous s).comp (continuous_id.prodMk continuous_const)
  have hPhaseI (p : Plane) : μ.Integrable (wardUVPointPhase s p) :=
    Integrable.of_bound (hPhase p).aestronglyMeasurable 1
      (Eventually.of_forall fun y => (wardUVPointPhase_norm s p y).le)
  change _ = ∫ᵛ y, c * (∫ p, f y p) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
  rw [vectorIntegral_const_mul μ c _ hInnerM hj.integral_prod_left,
    vectorIntegral_integral_comm μ volume f hm.measurable hj, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change φ p * wardUVPointOrder s μ p =
    c * ∫ᵛ y, a p * wardUVPointPhase s p y ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
  rw [vectorIntegral_const_mul μ (a p) _ (hPhase p).measurable (hPhaseI p)]
  dsimp [wardUVPointOrder, a, c]
  ring

private theorem wardUVPointTerm_bound (s : ℝ) (V : ℕ → VectorMeasure Plane ℂ)
    (hVf : ∀ n, IsFiniteMeasure (V n).variation) {γ : ℝ} (hγ : 0 < γ) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (hMass : ∀ n, (ENNReal.ofReal γ)^n * (V n).variation univ ≤ M)
    (z : ℂ) (n : ℕ) (p : Plane) :
    ‖z ^ n * wardUVPointOrder s (V n) p‖ ≤
      (‖(((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹)‖ * ‖ContinuousLinearMap.mul ℝ ℂ‖ * M.toReal) *
      Real.exp ((p.1 ^ 2 + p.2 ^ 2) / 4) * (‖z‖ / γ)^n := by
  let c := ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹
  let B := ContinuousLinearMap.mul ℝ ℂ
  letI := hVf n
  apply wardUVOrder_bound hγ
  have hNorm : ‖∫ᵛ y, wardUVPointPhase s p y ∂[B; V n]‖ ≤
      1 * ‖B‖ * (V n).variation.real univ :=
    VectorMeasure.norm_integral_le_of_norm_le_const
      (Eventually.of_forall fun y => (wardUVPointPhase_norm s p y).le)
  simp only [wardUVPointOrder, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ ‖c‖ * (Real.exp ((p.1 ^ 2 + p.2 ^ 2) / 4) *
        (1 * ‖B‖ * (V n).variation.real univ)) * γ^n := by gcongr
    _ = (‖c‖ * ‖B‖ * Real.exp ((p.1 ^ 2 + p.2 ^ 2) / 4)) *
        ((V n).variation.real univ * γ^n) := by ring
    _ ≤ (‖c‖ * ‖B‖ * Real.exp ((p.1 ^ 2 + p.2 ^ 2) / 4)) * M.toReal :=
      mul_le_mul_of_nonneg_left
        (by rw [Measure.real_def]; exact (wardUVVariation_bound hγ n hM (hMass n)).2)
        (by positivity)
    _ = _ := by ring

/-- The summed signed UV profile is spatially continuous and its
compactly supported tests read the same signed series as the volume limit. -/
theorem wardUVPointSeries_test (s : ℝ) (V : ℕ → VectorMeasure Plane ℂ)
    (hVf : ∀ n, IsFiniteMeasure (V n).variation) {γ : ℝ} (hγ : 0 < γ) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (hMass : ∀ n, (ENNReal.ofReal γ)^n * (V n).variation univ ≤ M)
    (z : ℂ) (hz : ‖z‖ < γ) :
    let U p := ∑' n, z ^ n * wardUVPointOrder s (V n) p
    (∀ R : ℝ, ContinuousOn U (ball 0 R)) ∧
    ∀ (φ : Plane → ℂ), Continuous φ → HasCompactSupport φ →
      (∫ p, φ p * U p) = ∑' n, z^n *
        ∫ᵛ y, packet7C3WardUVPlaneTest s φ y ∂[ContinuousLinearMap.mul ℝ ℂ; V n] := by
  intro U
  let C := ‖(((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹)‖ * ‖ContinuousLinearMap.mul ℝ ℂ‖ * M.toReal
  let q := ‖z‖ / γ
  let E (p : Plane) := C * Real.exp ((p.1 ^ 2 + p.2 ^ 2) / 4)
  let F (n : ℕ) (p : Plane) := z^n * wardUVPointOrder s (V n) p
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hGeo : Summable (fun n : ℕ => q^n) :=
    summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hγ.le) ((div_lt_one hγ).mpr hz)
  have hCts (n : ℕ) : Continuous (F n) := by
    letI := hVf n
    exact continuous_const.mul (continuous_wardUVPointOrder s (V n))
  have hB n p : ‖F n p‖ ≤ E p * q^n := wardUVPointTerm_bound s V hVf hγ hM hMass z n p
  constructor
  · intro R
    apply continuousOn_tsum (fun n => (hCts n).continuousOn)
      (hGeo.mul_left (C * Real.exp (R^2 / 2)))
    intro n p hp
    refine (hB n p).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC) (by positivity [q]))
    have hpR := (mem_ball_zero_iff.mp hp).le
    have hp₁ : |p.1| ≤ R := (by simpa [Real.norm_eq_abs] using norm_fst_le p : |p.1| ≤ ‖p‖).trans hpR
    have hp₂ : |p.2| ≤ R := (by simpa [Real.norm_eq_abs] using norm_snd_le p : |p.2| ≤ ‖p‖).trans hpR
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hp₁ 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hp₂ 2
    rw [sq_abs] at h₁ h₂
    linarith
  intro φ hφ hc
  let a (p : Plane) := ‖φ p‖ * E p
  have haC : Continuous a := by dsimp [a, E]; fun_prop
  have ha : Integrable a := haC.integrable_of_hasCompactSupport hc.norm.mul_right
  have hφF (n : ℕ) : Integrable (fun p => φ p * F n p) :=
    (hφ.mul (hCts n)).integrable_of_hasCompactSupport hc.mul_right
  have hPointwise n p : ‖φ p * F n p‖ ≤ q^n * a p := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hB n p) (norm_nonneg _)).trans_eq (by simp only [a]; ring)
  have hIntSum : Summable (fun n : ℕ => ∫ p, ‖φ p * F n p‖) := by
    refine (hGeo.mul_right (∫ p, a p)).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
    rw [← integral_const_mul]
    exact integral_mono (hφF n).norm (ha.const_mul _) (hPointwise n)
  have h := (hasSum_integral_of_summable_integral_norm hφF hIntSum).tsum_eq
  simp_rw [tsum_mul_left] at h
  rw [← h]
  congr 1
  funext n
  letI := hVf n
  change (∫ p, φ p * (z^n * wardUVPointOrder s (V n) p)) = _
  simp_rw [mul_left_comm (φ _) (z^n), integral_const_mul,
    integral_mul_wardUVPointOrder s (V n) φ hφ hc]

end TiltedIsing.Impl.Reference.Packet7R1
