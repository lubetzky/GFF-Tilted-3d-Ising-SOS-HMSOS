-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneRatioDeterminant
public import TiltedIsing.Impl.Reference.PositionShellRows
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickRow
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-! # A changed ratio in the integrated residual of a plane history -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open scoped BigOperators

/-- The signed interpolation integral keeps the residual derivative weights
under one guarded change of ratio. The interpolation variables and the
retained contraction history are common to the two terms. -/
theorem norm_nativeSquarePlanarResidualIntegral_sub_le
    {V : Type*} [Fintype V] [LinearOrder V]
    (D : AdaptedInfraredCutoffData) (j : ℕ) {z z' : ℂ}
    (hz : ‖z‖ ≤ 1 / 4) (hz' : ‖z'‖ ≤ 1 / 4)
    {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2))
    {S : Finset (ForestPair V)} (hS : S ∈ wickSpanningTrees (V := V))
    (b w : Fin q → V) (H : ContractionHistory q S.toList.length) :
    let C (a : ℂ) := nativeSquarePlanarPlacementCovarianceAtRatio D a j χ ψ u v d e
    let R (a : ℂ) := ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S b w (C a) t H).det
    let r := ((2 : ℝ)^j)⁻¹
    let k := (∑ i, (d (contractionResidualBlack H i)).length) +
      (∑ i, (e (contractionResidualWhite H i)).length)
    ‖R z - R z'‖ ≤ 8 * (((384/Real.pi^2)*r)^(q-S.toList.length) * (2*r)^k) * ‖z-z'‖ := by
  intro C R r k
  let I := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  let f (a : ℂ) (t : S → ℝ) := (wickResidualMatrix S b w (C a) t H).det
  have hInt (a : ℂ) : IntegrableOn (f a) I :=
    (TiltedIsing.Impl.RG.Packet3.wickResidualDet_continuous hS b w H (C a)).integrableOn_Icc
  let : IsFiniteMeasure (volume.restrict I) := ⟨by simp [I, Real.volume_Icc_pi]⟩
  change ‖(∫ t in I, f z t) - (∫ t in I, f z' t)‖ ≤ _
  rw [← integral_sub (hInt z) (hInt z')]
  have h := norm_integral_le_of_norm_le_const (μ := volume.restrict I)
    (Eventually.of_forall fun t =>
      norm_nativeSquarePlanarResidualDet_sub_le D j hz hz' χ ψ u v d e S b w t H)
  simpa [I, Real.volume_Icc_pi, Measure.real, f, C, r, k] using h

/-- In the signed history difference, the selected lines carry the tree
product difference and the integrated residual carries a single ratio
difference. The residual term keeps the chosen tree product intact. -/
theorem norm_nativePositionHistoryDensity_sub_atRatio_le
    {V : Type*} [Fintype V] [LinearOrder V]
    (D : AdaptedInfraredCutoffData) (j : ℕ) {z z' : ℂ}
    (hz : ‖z‖ ≤ 1 / 4) (hz' : ‖z'‖ ≤ 1 / 4)
    {q n : ℕ} (A : GaussianOccurrenceFamily V (q+q+n))
    (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2))
    {S : Finset (ForestPair V)} (hS : S ∈ wickSpanningTrees (V := V))
    (H : ContractionHistory q S.toList.length) :
    let C (a : ℂ) := nativeSquarePlanarPlacementCovarianceAtRatio D a j χ ψ u v d e
    let T (a : ℂ) := contractionCovarianceProduct (C a) H
    let R (a : ℂ) := ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S A.blackVertex A.whiteVertex (C a) t H).det
    let r := ((2 : ℝ)^j)⁻¹
    let k := (∑ i, (d (contractionResidualBlack H i)).length) +
      (∑ i, (e (contractionResidualWhite H i)).length)
    ‖nativePositionHistoryDensity A (C z) S H - nativePositionHistoryDensity A (C z') S H‖ ≤
      ‖T z - T z'‖ * ‖R z'‖ +
        ‖T z‖ * (8 * (((384/Real.pi^2)*r)^(q-S.toList.length) * (2*r)^k) * ‖z-z'‖) := by
  intro C T R r k
  let ε := A.wickSign * (contractionHistorySign H : ℂ)
  have hε : ‖ε‖ = 1 := by
    obtain ⟨w, hw⟩ := A.wickSign_is_unit_sign
    rw [show ε = A.wickSign * (contractionHistorySign H : ℂ) by rfl, hw, norm_mul,
      firstTree_unitSign_norm, firstTree_unitSign_norm, one_mul]
  change ‖ε * T z * R z - ε * T z' * R z'‖ ≤ _
  rw [show ε * T z * R z - ε * T z' * R z' =
    ε * ((T z - T z') * R z' + T z * (R z - R z')) by ring, norm_mul, hε, one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (norm_nativeSquarePlanarResidualIntegral_sub_le D j hz hz' χ ψ u v d e hS
      A.blackVertex A.whiteVertex H) (norm_nonneg (T z)))

end TiltedIsing.Impl.Reference.Packet7R1
