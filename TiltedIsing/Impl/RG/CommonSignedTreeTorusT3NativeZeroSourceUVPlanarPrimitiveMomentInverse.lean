-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldActivityNilpotence
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-! # The full Gaussian section inverse from its scalar reciprocal -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann PowerSeries
open scoped FirstSourceGaussianBanach

private theorem nativeUVPlanarMomentInverse_of_nilpotentKernel
    {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (ε : B →ₐ[ℂ] ℂ)
    (hNil : ∀ H : PowerSeries B, PowerSeries.map ε.toRingHom H = 0 → IsNilpotent H)
    (F : PowerSeries B) (Q : PowerSeries ℂ)
    (hF : Summable (fun n => ‖coeff n F‖))
    (hQ : Summable (fun n => ‖coeff n Q‖))
    (hInverse : Q * PowerSeries.map ε.toRingHom F = 1) :
    ∃ V : PowerSeries B, V * F = 1 ∧ Summable (fun n => ‖coeff n V‖) := by
  let T := PowerSeries.map (algebraMap ℂ B) Q
  let H := 1 - T*F
  have hT : Summable (fun n => ‖coeff n T‖) := by
    simpa only [T, coeff_map, norm_algebraMap B] using hQ.mul_right ‖(1 : B)‖
  have hScalarT : PowerSeries.map ε.toRingHom T = Q := by
    ext n
    simp only [T, coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
      Algebra.algebraMap_self_apply]
  have hScalarH : PowerSeries.map ε.toRingHom H = 0 := by
    rw [show H = 1 - T*F from rfl, map_sub, map_one, map_mul, hScalarT, hInverse, sub_self]
  obtain ⟨N, hN⟩ := hNil H hScalarH
  let S := ∑ j ∈ Finset.range N, H^j
  have hMul (U V : PowerSeries B)
      (hU : Summable (fun n => ‖coeff n U‖)) (hV : Summable (fun n => ‖coeff n V‖)) :
      Summable (fun n => ‖coeff n (U*V)‖) := by
    simpa only [coeff_mul] using summable_norm_sum_mul_antidiagonal_of_summable_norm hU hV
  have hOne : Summable (fun n => ‖coeff n (1 : PowerSeries B)‖) := by
    simpa only [pow_zero] using (firstSourceBanachSeries_pow F hF 0).1
  have hTF : Summable (fun n => ‖coeff n (T*F)‖) := hMul T F hT hF
  have hH : Summable (fun n => ‖coeff n H‖) := by
    refine (hOne.add hTF).of_nonneg_of_le (fun n => norm_nonneg (coeff n H)) (fun n => ?_)
    simp only [H, map_sub]
    exact norm_sub_le _ _
  have hPow (j : ℕ) : Summable (fun n => ‖coeff n (H^j)‖) :=
    (firstSourceBanachSeries_pow H hH j).1
  have hS : Summable (fun n => ‖coeff n S‖) := by
    simp only [S, map_sum]
    exact (summable_sum (fun j _ => hPow j)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun _ => norm_sum_le _ _)
  refine ⟨S*T, ?_, hMul S T hS hT⟩
  have hGeom : S*(1-H) = 1 := by
    rw [show S * (1-H) = 1-H^N from geom_sum_mul_neg H N, hN, sub_zero]
  rw [mul_assoc, show T*F = 1-H by simp only [H, sub_sub_cancel], hGeom]

/-- For the finite exterior algebra, an absolutely summable reciprocal
of the scalar moment lifts to an absolutely summable left inverse of
the whole moment. The positive residual factor is inverted by a finite
nilpotent geometric sum. -/
theorem physicalT3_nativeUVPlanarMomentInverse_of_scalarInverse
    {m : ℕ} (F : PowerSeries (Algebra m)) (Q : PowerSeries ℂ)
    (hF : Summable (fun n => ‖coeff n F‖))
    (hQ : Summable (fun n => ‖coeff n Q‖))
    (hInverse : Q * PowerSeries.map
      (ExteriorAlgebra.algebraMapInv : Algebra m →ₐ[ℂ] ℂ).toRingHom F = 1) :
    ∃ V : PowerSeries (Algebra m), V * F = 1 ∧ Summable (fun n => ‖coeff n V‖) := by
  let ε : Algebra m →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  have hNil (H : PowerSeries (Algebra m)) (hH : PowerSeries.map ε.toRingHom H = 0) :
      IsNilpotent H := by
    apply fieldActivityExterior_isNilpotent
    intro n
    have hc := congrArg (coeff n) hH
    rw [coeff_map, map_zero] at hc
    exact hc
  exact nativeUVPlanarMomentInverse_of_nilpotentKernel ε hNil F Q hF hQ hInverse

end TiltedIsing.Impl.RG.Packet3
