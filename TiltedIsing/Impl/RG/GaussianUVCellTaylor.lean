-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVComplexModeReadout
public import TiltedIsing.Impl.RG.GaussianUVCellTest
import TiltedIsing.Impl.RG.GaussianUVFiniteTaylor
import Mathlib.Tactic

/-! # Coupling Taylor expansion paired on the centered ultraviolet cell -/

public section

open MeasureTheory Set
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT20Parameters

namespace TiltedIsing.Impl.RG.Weak51.UVPairDraft

/-- The actual labelled finite derivative is the signed sum of the
centered-cell coefficient pairings. -/
theorem packet8UV_finite_hasSum_cellTests {D : AdaptedInfraredCutoffData} {g : ℝ}
    (d : Disc D g) {L : ℝ} (hL : 0 < L) (hSize : 8 ≤ packet8UVTorusSize D L)
    (N : ℤ) (hCut : packet7InitialRadius D ≤ gmt20NativeUVRadius N)
    (a b : Bool) (X Y : Profile)
    (hc : HasCompactSupport fun p : Momentum =>
      packet8ProfileFourier X (-(packet7C3Parameters D).chart p) *
        packet8ProfileFourier Y ((packet7C3Parameters D).chart p)) :
    let φ := fun p : Momentum => packet8ProfileFourier X (-(packet7C3Parameters D).chart p) *
      packet8ProfileFourier Y ((packet7C3Parameters D).chart p)
    HasSum (fun j : ℕ => (calibration D g a b * (g : ℂ)^j) *
      ∫ z : Momentum in Ico (-(L/2)) (L/2) ×ˢ Ico (-(L/2)) (L/2),
        packet8UVYkernel D j L N (packet8ChiralitySign a) (packet8ChiralitySign b) z *
          packet7C3WardUVPeriodicTest 1 L φ (-z))
      (finite D g (labels a b X Y) L N) := by
  classical
  intro φ
  let P := packet7C3Parameters D
  let A := packet8ChiralitySign a
  let B := packet8ChiralitySign b
  let p := packet7C3WardPeriodicMode L
  have ht (q : ℤ × ℤ) : packet8UVTransfer D L q = P.chart (p q) := rfl
  have hG (q : ℤ × ℤ) :
      (packet7Gaussian.fourier (p q))⁻¹ = (Real.exp (((p q).1^2+(p q).2^2)/4) : ℂ) := by
    change ((packet7Gaussian.fourier (2 * Real.pi / L * (q.1 : ℝ),
      2 * Real.pi / L * (q.2 : ℝ))))⁻¹ = _
    rw [← packet8UVWardGaussian_transfer_eq_fourier D hL q]
    simp only [packet8WardGaussian, ht, show (packet7C3Parameters D).chartInv (P.chart (p q)) = p q from
      P.chartInv_chart _, ← Complex.ofReal_inv, ← Real.exp_neg]
    congr 2
    ring
  have hs (q : ℤ × ℤ) :
      HasSum (fun j : ℕ => φ (p q) * ((g : ℂ)^j *
        (packet8UVYcoeff D j L N A B q * (Real.exp (((p q).1^2+(p q).2^2)/4) : ℂ))))
        (φ (p q) * packet8UVTwoDensity D (g : ℂ) L N A B q) := by
    apply (packet8UVTwoDensity_taylor_hasSum_of_disc d.vacuum
      (d.small.trans_le (min_le_right _ _)) L N A B q hSize hCut |>.mul_left (φ (p q))).congr_fun
    intro j
    rw [packet8UVFinitePeriodPlaneScalar_eq_YCoefficient_divGaussian D j L hL N A B q]
    simpa only [p, packet7C3WardPeriodicMode, Prod.smul_mk, smul_eq_mul, div_eq_mul_inv] using congrArg
      (fun v : ℂ => φ (p q) * ((g : ℂ)^j * (packet8UVYcoeff D j L N A B q * v)))
      (hG q).symm
  rw [packet8UV_finiteReadout_complex D g hL N a b X Y]
  refine ((hasSum_sum (s := packet8UVBox L N) fun q _ => hs q).mul_left
    (calibration D g a b / (L : ℂ)^2)).congr_fun ?_
  intro j
  rw [packet8UVYkernel_cell_test D j hL N A B φ hc]
  simp only [div_eq_mul_inv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  dsimp only [p]
  ring

end TiltedIsing.Impl.RG.Weak51.UVPairDraft
