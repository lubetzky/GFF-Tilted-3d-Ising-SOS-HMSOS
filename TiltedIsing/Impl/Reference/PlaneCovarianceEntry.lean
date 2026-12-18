-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SquareChartPlacementLimit
public import TiltedIsing.Impl.Reference.NativeSourceSymmetry
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleShell
import TiltedIsing.Impl.Reference.GMT17PureLocalGridDecay
import TiltedIsing.Impl.RG.InfraredCovarianceFourier
import TiltedIsing.Impl.RG.InfraredCovarianceSpatialInterpolation
import Mathlib.Tactic

/-! # An entry of the plane covariance is a reflected inverse Fourier interpolation

Step (b2) of the plane readout, piece 3.  An entry `C i k` with `χ i = ψ k` of
`nativeSquarePlanarPlacementCovariance` is a constant times the inverse Fourier interpolation of the
smooth compactly supported multiplier `planeLineMult` at the reflected displacement
`s⁻¹ (u i - v k)` (black minus white), which is the orientation of the connected incidence
`diracWickConnectedIncidence` (source black, target white). -/

public section

open MeasureTheory
open scoped ContDiff

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- Change of variables `q ↦ -q` in the inverse Fourier interpolation. -/
theorem shellInverseFourierInterpolation_comp_neg (N : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
    shellInverseFourierInterpolation N x =
      shellInverseFourierInterpolation (fun q => N (-q)) (-x) := by
  unfold shellInverseFourierInterpolation
  congr 1
  have h := (Measure.measurePreserving_neg (volume.prod volume : Measure (ℝ × ℝ))).integral_comp
    measurableEmbedding_neg
    (fun q : ℝ × ℝ => N q * Complex.exp (Complex.I * ((momentumPairing q x : ℝ) : ℂ)))
  rw [← h]
  apply integral_congr_ae
  filter_upwards with q
  have hphase : momentumPairing (-q) x = momentumPairing q (-x) := by
    simp [momentumPairing]
  simp only [hphase]

/-- The constant of a differentiated plane line: the covariance prefactor, the inverse powers of
the scale for the derivatives and the sign of the black derivatives. -/
@[expose] noncomputable def planeLineConst (D : AdaptedInfraredCutoffData)
    (dl el : List (Fin 2)) : ℂ :=
  (-((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) *
    ((((packet7InitialRadius D / 2 : ℝ) : ℂ)⁻¹) ^ (dl.length + el.length) * (-1 : ℂ) ^ dl.length)

/-- The multiplier whose inverse Fourier interpolation is the reflected plane line: the reflected
shell multiplier of colour `w`, times the reflected derivative symbol of order `(a, b)`. -/
@[expose] noncomputable def planeLineMult (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (w : Bool) (a b : ℕ) (q : ℝ × ℝ) : ℂ :=
  infraredMomentumPower a b (-q) *
    (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j (nativeStepRatio D g j)
      (if w then 1 else -1) (-q)

theorem contDiff_planeLineMult (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2) (w : Bool) (a b : ℕ) :
    ContDiff ℝ ∞ (planeLineMult D g j w a b) := by
  have hz1 : ‖nativeStepRatio D g j‖ < 1 := lt_of_le_of_lt hz (by norm_num)
  have h1 := (packet7C3Parameters D).contDiff_shellMultiplier (packet7InitialRadius D)
    (packet7InitialRadius_pos D) j hz1 (if w then 1 else -1)
  have hneg : ContDiff ℝ ∞ (fun q : ℝ × ℝ => -q) := contDiff_id.neg
  exact ((infraredMomentumPower_contDiff a b).comp hneg).mul (h1.comp hneg)

theorem hasCompactSupport_planeLineMult (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (w : Bool) (a b : ℕ) : HasCompactSupport (planeLineMult D g j w a b) := by
  have h1 := (packet7C3Parameters D).hasCompactSupport_shellMultiplier (packet7InitialRadius D)
    (packet7InitialRadius_pos D) j (nativeStepRatio D g j) (if w then 1 else -1)
  have h2 := h1.comp_homeomorph (Homeomorph.neg (ℝ × ℝ))
  exact h2.mul_left

/-- The entry of the plane covariance, with equal colours, in the reflected form. -/
theorem nativeSquarePlanarPlacementCovariance_apply_of_eq
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2))
    (i k : Fin q) (h : χ i = ψ k) :
    nativeSquarePlanarPlacementCovariance D g j χ ψ u v d e i k =
      planeLineConst D (d i) (e k) *
        shellInverseFourierInterpolation
          (planeLineMult D g j (χ i) ((d i).count 0 + (e k).count 0) ((d i).count 1 + (e k).count 1))
          ((packet7InitialRadius D / 2)⁻¹ • (u i - v k)) := by
  have hz1 : ‖nativeStepRatio D g j‖ < 1 := lt_of_le_of_lt hz (by norm_num)
  have hm := (packet7C3Parameters D).contDiff_shellMultiplier (packet7InitialRadius D)
    (packet7InitialRadius_pos D) j hz1 (if χ i then 1 else -1)
  have hmc := (packet7C3Parameters D).hasCompactSupport_shellMultiplier (packet7InitialRadius D)
    (packet7InitialRadius_pos D) j (nativeStepRatio D g j) (if χ i then 1 else -1)
  simp only [nativeSquarePlanarPlacementCovariance, Matrix.of_apply, ite_eq_left h, planeLineConst]
  rw [shellInverseFourierInterpolation_multiPartial hm hmc,
    shellInverseFourierInterpolation_comp_neg]
  have hx : -((packet7InitialRadius D / 2)⁻¹ • (v k - u i)) =
      (packet7InitialRadius D / 2)⁻¹ • (u i - v k) := by
    rw [← smul_neg, neg_sub]
  rw [hx]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
