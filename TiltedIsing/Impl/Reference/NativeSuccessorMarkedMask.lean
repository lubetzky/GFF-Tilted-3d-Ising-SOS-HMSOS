-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ReceivingSeries
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import Mathlib.Tactic

/-! # Mask compatibility of the marked shell orders -/

public section

open PowerSeries

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG

private theorem markedStepLogSeries_map {m n : ℕ} (Q : Alg m →ₐ[ℂ] Alg n)
    (F : Alg m →ₗ[ℂ] Alg m) (hF : F 1 = 1) (X J : Alg m) :
    markedStepLogSeries (Q.toLinearMap.comp F) X J =
      PowerSeries.map Q.toRingHom (markedStepLogSeries F X J) := by
  let E := Q.toLinearMap.comp F
  let M := firstSourceExternalMomentSeries F X
  let H := markedStepMomentSeries F X J
  let q := PowerSeries.map Q.toRingHom
  have hM : firstSourceExternalMomentSeries E X = q M := by
    ext n
    simp [E, M, q, firstSourceExternalMomentSeries]
  have hH : markedStepMomentSeries E X J = q H := by
    ext n
    simp [E, H, q, markedStepMomentSeries, firstSourceExternalMomentSeries]
  have hZ : constantCoeff M = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [M, firstSourceExternalMomentSeries, hF]
  have hunit : IsUnit (q M) := by
    apply isUnit_iff_constantCoeff.mpr
    rw [← coeff_zero_eq_constantCoeff_apply]
    change IsUnit (coeff 0 (PowerSeries.map Q.toRingHom M))
    rw [coeff_map, coeff_zero_eq_constantCoeff_apply, hZ, map_one]
    exact isUnit_one
  apply hunit.mul_left_cancel
  have hE : E 1 = 1 := by simp [E, hF]
  rw [← hM, momentSeries_mul_markedStepLogSeries E hE, hH, hM, ← map_mul]
  exact congrArg q (momentSeries_mul_markedStepLogSeries F hF X J).symm

/-- The marked coefficient on the receiving mask depends only on the
ordinary and source inputs on that mask. Both moment series use the same
projected Wick map, so the vacuum inversion respects this equivalence
at every ordinary order, including order zero. The source arguments are
in the units of the absorbing shell. -/
theorem nativeMarkedStepLog_coeff_projected_eq_of_mask
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ) :
    let c := packet7InitialRadius D
    let Q := nativeReceivingLowModeProjection c L j
    let F := partialWick (nativeReceivingCovariance D g L j)
    ∀ X X' J J' : Alg (irDim c L), Q X = Q X' → Q J = Q J' → ∀ n : ℕ,
      Q (coeff n (markedStepLogSeries F (substitute X) (substitute J))) =
        Q (coeff n (markedStepLogSeries F (substitute X') (substitute J'))) := by
  intro c Q F X X' J J' hX hJ n
  let E := Q.toLinearMap.comp F
  have hF : F 1 = 1 := partialWick_one _
  have hrestrict (Y : Alg (irDim c L)) : E (Q Y) = E Y := by
    apply partialWick_lowModeProjection
    exact (packet7C3Parameters D).shellCovariance_eq_zero_off_lowShellModes c
      (packet7Radius_pos D) L j (nativeStepRatio D g j)
  have hsub (Y : Alg (irDim c L)) : Q (substitute Y) = substitute (Q Y) :=
    torus_substitute_of_mode (fun a => if a ∈ lowShellModes c L j then 1 else 0) Y
  have hW (p : ℕ) : E (substitute X ^ p) = E (substitute X' ^ p) := by
    rw [← hrestrict (substitute X ^ p), ← hrestrict (substitute X' ^ p)]
    simp only [map_pow Q, hsub, hX]
  have hJW (p : ℕ) : E (substitute X ^ p * substitute J) = E (substitute X' ^ p * substitute J') := by
    rw [← hrestrict (substitute X ^ p * substitute J), ← hrestrict (substitute X' ^ p * substitute J')]
    simp only [map_mul Q, map_pow Q, hsub, hX, hJ]
  have hM : firstSourceExternalMomentSeries E (substitute X) =
      firstSourceExternalMomentSeries E (substitute X') := by
    ext p
    simp only [firstSourceExternalMomentSeries, coeff_mk, hW]
  have hMJ : markedStepMomentSeries E (substitute X) (substitute J) =
      markedStepMomentSeries E (substitute X') (substitute J') := by
    ext p
    simp only [markedStepMomentSeries, firstSourceExternalMomentSeries, coeff_mk,
      LinearMap.comp_apply, LinearMap.mulRight_apply, hJW]
  have hMark : markedStepLogSeries E (substitute X) (substitute J) =
      markedStepLogSeries E (substitute X') (substitute J') := by
    unfold markedStepLogSeries
    rw [hM, hMJ]
  apply congrArg (coeff n) at hMark
  have hQ (Y : Alg (irDim c L)) : Q.toRingHom Y = Q Y := rfl
  simp only [E, markedStepLogSeries_map Q F hF, coeff_map, hQ] at hMark
  exact hMark

end TiltedIsing.Impl.Reference.Packet7R1
