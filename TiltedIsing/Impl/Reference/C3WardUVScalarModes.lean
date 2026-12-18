-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardUVScalarSmoothedSeries
import TiltedIsing.Impl.Reference.C3WardCompactProfiles
import TiltedIsing.Impl.Reference.NativeUVInputC3LatticeWeight
import all TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import Mathlib.Tactic

/-! # Conserved Fourier modes of the tested quadratic ultraviolet scalar -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- Recover the unsmoothed test at original momentum `p`. The integration
variable is in the dilated length units of the compact-width UV theorem. -/
noncomputable def packet7C3WardUVFourierTest (s : ℝ) (φ : (ℝ × ℝ) → ℂ)
    (p y : ℝ × ℝ) : ℂ :=
  φ p * (Real.exp ((p.1 ^ 2 + p.2 ^ 2) / 4) : ℂ) *
    Complex.exp (Complex.I * ((p.1 * y.1 + p.2 * y.2) / s : ℝ))

private theorem wardUVPhase_original (s L : ℝ) (q : ℤ × ℤ) (y : ℝ × ℝ) :
    referenceUV_densityPhase (s*L) (-q) (referenceUV_toSquareTorus (s*L) y) =
      Complex.exp (Complex.I *
        (((packet7C3WardPeriodicMode L q).1 * y.1 + (packet7C3WardPeriodicMode L q).2 * y.2) / s : ℝ)) := by
  rw [referenceUV_densityPhase_toSquareTorus, referenceDensityTorusDifferencePhase]
  congr 1
  simp only [packet7C3WardPeriodicMode, Prod.fst_neg, Prod.snd_neg, Int.cast_neg,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem wardUVGaussian_original (s L : ℝ) (hs : 0 < s) (hL : 0 < L) (q : ℤ × ℤ) :
    (gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian s hs) (s*L) (-q))⁻¹ =
      (Real.exp (((packet7C3WardPeriodicMode L q).1 ^ 2 +
        (packet7C3WardPeriodicMode L q).2 ^ 2) / 4) : ℂ) := by
  let periodPositive : Fact (0 < 1*L) := ⟨mul_pos one_pos hL⟩
  have h := (gmt20NativeUVWidthGaussian_transfer_eq_torus nativeUVC3Parameters 1 L one_pos hL (-q)).trans
    (referencePlanar_widthTorusPotential_fourier L 1 hL one_pos (-q))
  rw [nativeUVC3_widthGaussian_transfer_dilate L s hL hs, ← one_mul L, h,
    gaussianWeight_eq_exp]
  simp only [one_mul, packet7C3WardPeriodicMode, Prod.fst_neg, Prod.snd_neg, Int.cast_neg,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_neg, neg_sq, neg_div,
    Real.exp_neg, Complex.ofReal_inv, inv_inv]

private theorem wardUVPeriodizedPair (G : AdaptedInfraredCutoffData)
    (L : ℝ) (Jhat : Fin 2 → (ℝ × ℝ) → ℂ) (q : ℤ × ℤ) :
    let A := packet7C3Parameters G
    let φ p := Jhat 0 (A.chart (-p)) * Jhat 1 (A.chart p)
    packet7C3WardPeriodizedFourier G L (Jhat 0) (-q) *
        packet7C3WardPeriodizedFourier G L (Jhat 1) q =
      ((L : ℂ)^2)⁻¹ ^ 2 * φ (packet7C3WardPeriodicMode L q) := by
  intro A φ
  have hneg : packet7C3WardPeriodicMode L (-q) = -packet7C3WardPeriodicMode L q := by
    ext <;> simp [packet7C3WardPeriodicMode]
  simp only [packet7C3WardPeriodizedFourier, hneg, A, φ]
  ring

/-- At each selected cutoff, conservation of the two labels leaves one
inverse area in original units. The series tests the lifted smoothed UV
measure against the Fourier phase and the reciprocal Gaussian together. -/
theorem packet7C3WardUVScalar_smoothed_modes_hasSum_of_vacuum
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    [Fact (0 < (packet7InitialRadius G / 2)*L)]
    (top : NativeUVC3TopDilation) (M : ℕ) (hM : 1 ≤ M)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (ω : Fin 2 → ℤˣ) (Jhat : Fin 2 → (ℝ × ℝ) → ℂ)
    (hJhat : ∀ i, HasCompactSupport (Jhat i)) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let T := s*L
    let hT := mul_pos hs hL
    let N : ℤ := (M : ℤ)+k+1
    let a i := packet7C3WardPeriodizedFourier G L (Jhat i)
    let φ p := Jhat 0 (P.chart (-p)) * Jhat 1 (P.chart p)
    1 ≤ T → (∀ x ∈ Metric.closedBall (0 : ℂ) (3/2 : ℝ),
      scalarPart (gmt20NativeUVWeight P packet7C3UVProfile (packet7InitialRadius G)
        packet7Gaussian (x*g) L N) ≠ 0) →
    HasSum (fun r =>
      ((g / (P.discriminant : ℂ))^r * (∏ i, packet7C3WardLabelCalibration G g (ω i)) * 2) *
        (((L : ℂ)^2)⁻¹ * ∑' q, ∫ᵛ y,
          packet7C3WardUVFourierTest s φ (packet7C3WardPeriodicMode L q) y
          ∂[ContinuousLinearMap.mul ℝ ℂ;
            nativeUVC3TopSmoothed T s hT hs top M r (fun i => decide (ω i = 1))]))
      (scalarPart (packet7C3WardUVWeight G g L N (ω 0) (ω 1) (a 0) (a 1)).mixedLog) := by
  classical
  intro s P T hT N a φ hside hVac
  choose S hS using fun i => packet7C3WardPeriodizedFourier_finite_of_hasCompactSupport
    G L hL (Jhat i) (hJhat i)
  have H := packet7C3WardUVScalar_smoothed_hasSum_of_vacuum G g L hL k hs hk top M hM
    htop ω Jhat S hside hS hVac
  refine H.congr_fun fun r => ?_
  let μ := nativeUVC3TopSmoothed T s hT hs top M r (fun i => decide (ω i = 1))
  let B := ContinuousLinearMap.mul ℝ ℂ
  let m := packet7C3WardPeriodicMode L
  let C i := packet7C3WardLabelCalibration G g (ω i)
  let A i := (s : ℂ) * (L : ℂ)^2 /
    ((P.sqrtDisc : ℂ) * (T : ℂ)^2 * packet7C3WardInitialDensity G g (ω i))
  let F q y := referenceUV_densityPhase T (-q) (referenceUV_toSquareTorus T y)
  let X q := ∫ᵛ y, F q y ∂[B; μ]
  let D q := gmt20NativeUVTransfer (gmt20NativeUVWidthGaussian s hs) T (-q)
  let Y q := ∫ᵛ y, packet7C3WardUVFourierTest s φ (m q) y ∂[B; μ]
  have hY (q : ℤ × ℤ) : Y q = φ (m q) * (X q / D q) := by
    have hTest (y : ℝ × ℝ) : packet7C3WardUVFourierTest s φ (m q) y =
        (φ (m q) * (D q)⁻¹) * F q y := by
      unfold D F T
      rw [wardUVGaussian_original s L hs hL q, wardUVPhase_original s L q y]
      rfl
    simp_rw [Y, hTest]
    rw [referenceTorus_vectorIntegral_const_mul, div_eq_mul_inv]
    ring
  have hzero (q : ℤ × ℤ) (hq : q ∉ S 1) : Y q = 0 := by
    have h := hS 1 q hq
    change ((L : ℂ)^2)⁻¹ * Jhat 1 (P.chart (m q)) = 0 at h
    have hz := (mul_eq_zero.mp h).resolve_left (inv_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')))
    simp only [hY, φ, hz, mul_zero, zero_mul]
  have hsum : (∑ p ∈ S 0, ∑ q ∈ S 1, (a 0 p * a 1 q) *
        (if p+q = 0 then (T : ℂ)^2 * (X q / D q) else 0)) =
      ∑ q ∈ S 1, (a 0 (-q) * a 1 q) * ((T : ℂ)^2 * (X q / D q)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single (-q)]
    · simp only [neg_add_cancel, ite_true]
    · intro p _ hp
      rw [ite_eq_right (fun h => hp (eq_neg_of_add_eq_zero_left h)), mul_zero]
    · intro hq
      rw [show a 0 (-q) = 0 from hS 0 (-q) hq, zero_mul, zero_mul]
  have hr (q : ℤ × ℤ) : (a 0 (-q) * a 1 q) * ((T : ℂ)^2 * (X q / D q)) =
      ((((L : ℂ)^2)⁻¹)^2 * (T : ℂ)^2) * Y q := by
    rw [wardUVPeriodizedPair G L Jhat q, hY]
    change _ * φ (m q) * _ = _
    ring
  let u := g / (P.discriminant : ℂ)
  change (u^r * (∏ i, C i) * 2) * (((L : ℂ)^2)⁻¹ * ∑' q, Y q) =
    (u^r * (∏ i, A i) * 2) * ∑ p ∈ S 0, ∑ q ∈ S 1, (a 0 p * a 1 q) *
      (if p+q = 0 then (T : ℂ)^2 * (X q / D q) else 0)
  rw [hsum, tsum_eq_sum hzero]
  simp_rw [hr, ← Finset.mul_sum, Fin.prod_univ_two]
  have hA (i : Fin 2) : A i = ((s : ℂ) * (L : ℂ)^2 / (T : ℂ)^2) * C i := by
    simp only [A, C, packet7C3WardLabelCalibration, div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hA, hA]
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hscale : (T : ℂ) = (s : ℂ) * (L : ℂ) := Complex.ofReal_mul _ _
  field_simp
  rw [hscale]
  ring

end TiltedIsing.Impl.Reference
