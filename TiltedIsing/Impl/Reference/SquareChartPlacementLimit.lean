-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledResidual
import TiltedIsing.Impl.Reference.LabelledDerivativeLineRate
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! # The signed square-chart covariance at fixed lattice addresses -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- The planar covariance for the same ordered and differentiated occurrences
as the square-chart Wick matrix. The prefactor includes the native restart
length and probe normalization. -/
@[expose] noncomputable def nativeSquarePlanarPlacementCovariance
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {q : ℕ}
    (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ)
    (d e : Fin q → List (Fin 2)) : Matrix (Fin q) (Fin q) ℂ :=
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let s := c/2
  Matrix.of fun i k =>
    if χ i = ψ k then
      ((-(P.sqrtDisc : ℂ) / (s : ℂ)) *
        (((s : ℂ)⁻¹)^((d i).length+(e k).length) * (-1 : ℂ)^(d i).length)) *
      shellMultiPartial (shellInverseFourierInterpolation
        (P.shellMultiplier c j (nativeStepRatio D g j) (if χ i then 1 else -1)))
        ((d i).count 0+(e k).count 0, (d i).count 1+(e k).count 1) (s⁻¹ • (v k-u i))
    else 0

/-- A fixed signed, differentiated square-chart placement has its actual
planar covariance as its period limit. Each pair of fixed addresses is
eventually in the common cell required for line replacement. -/
theorem tendsto_nativeSquarePlacementCovariance
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2)) :
    Tendsto (fun L => nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e)
      atTop (𝓝 (nativeSquarePlanarPlacementCovariance D g j χ ψ u v d e)) := by
  change Tendsto (fun L i k => nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e i k)
    atTop (𝓝 (fun i k => nativeSquarePlanarPlacementCovariance D g j χ ψ u v d e i k))
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => ?_
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let r : ℝ := (2^j)⁻¹
  let x := (packet7InitialRadius D / 2)⁻¹ • (v k - u i)
  let s := 1 + ((d i).count 0 + (e k).count 0 + ((d i).count 1 + (e k).count 1))
  obtain ⟨K, _, hK⟩ := nativeOrdinaryOccurrenceJet_contract_sub_planar_le D (d i) (e k)
  have hr : 0 < r := by dsimp [r]; positivity
  have hAt : Tendsto (fun L : ℝ => r*L) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hr).2 tendsto_id
  have hInv : Tendsto (fun L : ℝ => ((r*L)^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hAt)
  have hBound : Tendsto (fun L : ℝ => K*r^s * (32/(r*L)^2 * (1+16/(r*L)^2))) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, zero_mul, add_zero] using
      (((hInv.const_mul 32).mul ((hInv.const_mul 16).const_add 1)).const_mul (K*r^s))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hBound
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2*|x.1|),
    eventually_ge_atTop (2*|x.2|)] with L hL h₁ h₂
  have hx₁ : |x.1| ≤ L/2 := by linarith
  have hx₂ : |x.2| ≤ L/2 := by linarith
  exact hK g j hz L hL (χ i) (ψ k) (u i) (v k) hx₁ hx₂

/-- Take the fixed-address limit of the whole signed determinant. -/
theorem tendsto_nativeSquarePlacementDeterminant
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2)) :
    Tendsto (fun L => (nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e).det)
      atTop (𝓝 (nativeSquarePlanarPlacementCovariance D g j χ ψ u v d e).det) :=
  (continuous_id.matrix_det.tendsto _).comp (tendsto_nativeSquarePlacementCovariance D g j hz χ ψ u v d e)

end TiltedIsing.Impl.Reference.Packet7R1
