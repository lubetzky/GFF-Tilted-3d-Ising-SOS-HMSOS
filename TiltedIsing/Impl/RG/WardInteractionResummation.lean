-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRootedWord
public import TiltedIsing.Impl.Reference.ReceivingContractions
import all TiltedIsing.Impl.Reference.ReceivingSeries
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import TiltedIsing.Impl.Reference.NativeInitialSymmetry
import Mathlib.Tactic

public section

open PowerSeries

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

noncomputable local instance wardInteractionFiniteDimensional (m : ℕ) : FiniteDimensional ℂ (Alg m) :=
  Module.Finite.of_basis (basis m)

noncomputable local instance wardInteractionNormedRing (m : ℕ) : NormedRing (Alg m) :=
  firstSourceFiniteAlgebraNormedRing (Alg m)

noncomputable local instance wardInteractionNormedAlgebra (m : ℕ) : NormedAlgebra ℂ (Alg m) :=
  firstSourceFiniteAlgebraNormedAlgebra (Alg m)

local instance wardInteractionComplete (m : ℕ) : CompleteSpace (Alg m) :=
  firstSourceFiniteAlgebra_complete (Alg m)

private theorem summable_norm_of_ward_coordinates {m : ℕ} (Z : ℕ → Alg m)
    (hs : ∀ u, Summable (fun r => ‖(basis _).coord u (Z r)‖)) :
    Summable (fun r => ‖Z r‖) := by
  classical
  let b := basis m
  refine (summable_sum (fun v (_ : v ∈ Finset.univ) => (hs v).mul_right ‖b v‖))
    |>.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro r
  conv_lhs => rw [← b.sum_repr (Z r)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_smul_le _ _)

private theorem markedStepLogSeries_map {m n p : ℕ} (Q : Alg n →ₐ[ℂ] Alg p)
    (F : Alg m →ₗ[ℂ] Alg n) (hF : F 1 = 1) (X J : Alg m) :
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
  rw [← hM, momentSeries_mul_markedStepLogSeries E (by simp [E, hF]), hH, hM, ← map_mul]
  exact congrArg q (momentSeries_mul_markedStepLogSeries F hF X J).symm

/-- The masked native interaction is the positive ordinary-order tail of
the actual receiving series with its scalar removed. The required
summability can be checked on the receiving coordinates alone. -/
theorem wardInteraction_projected_hasSum_of_coordinateSummable
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ) (x : Field D L)
    (hW : nativeReceivingVacuum D g L j ≠ 0) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j)
      (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L))
    let J := substitute (rescaleEven (nativeDivisor D g j)⁻¹ x)
    let F := partialWick (nativeReceivingCovariance D g L j)
    let Q := nativeReceivingLowModeProjection c L j
    let R := markedStepLogSeries F X J
    scalarPart X = 0 →
    (∀ u : Finset (Fin (4*irDim c L)),
      Summable (fun r => ‖(basis _).coord u (Q (coeff (r+1) R))‖)) →
    ∀ u : Finset (Fin (4*irDim c L)), u.Nonempty →
      HasSum (fun r => (basis _).coord u (Q (coeff (r+1) R)))
        ((basis _).coord u (Q (nativeInteractionInsertion D g L j x))) := by
  classical
  intro c P X J F Q R hX hs u hu
  let E := Q.toLinearMap.comp F
  let S := markedStepLogSeries E X J
  let b := basis (irDim c L)
  have hF : F 1 = 1 := partialWick_one _
  have hE : E 1 = 1 := by simp [E, hF]
  have hC (r : ℕ) : coeff r S = Q (coeff r R) := by
    rw [show S = PowerSeries.map Q.toRingHom R from markedStepLogSeries_map Q F hF X J, coeff_map]
    rfl
  have hNorm (v : Finset (Fin (4*irDim c L))) : Summable (fun r => ‖b.coord v (coeff r S)‖) :=
    (summable_nat_add_iff 1).mp (by simpa only [hC] using hs v)
  have hSum := summable_norm_of_ward_coordinates (fun r => coeff r S) hNorm
  have hScalar (z : Field D L) : scalarPart (Q z) = scalarPart z := by
    simpa only [Q, nativeReceivingLowModeProjection_eq] using
      (scalarPart_torus (m := irDim c L) (fun k => if blockMode k ∈ lowShellModes c L j then 1 else 0) z)
  have hVac : scalarPart (E (expTrunc X)) ≠ 0 := (hScalar _).trans_ne hW
  have ht := (hasSum_nat_add_iff' 1).mpr (markedStepLog_hasSum_of_summable E hE hX J hVac hSum u)
  simp only [Finset.sum_range_one, coeff_zero_markedStepLogSeries, map_sub,
    coord_algebraMap_of_nonempty hu, sub_zero] at ht
  have hFree := logInsertion_mul_of_vacuum (W := (1 : Alg (irDim c L)))
    (by rw [scalarPart_one]; exact one_ne_zero) (E J)
  rw [one_mul] at hFree
  rw [← show b.coord u (gmt20NativeLogInsertion 1 (E J)) = b.coord u (E J) by
      rw [hFree, map_sub, coord_algebraMap_of_nonempty hu, sub_zero],
    ← map_sub, logInsertion_sub_free_eq E hE (expTrunc X) J hVac] at ht
  have hOut : Q (nativeInteractionInsertion D g L j x) =
      gmt20NativeLogInsertion (E (expTrunc X))
        (E ((expTrunc X - 1) * J) - E (expTrunc X - 1) * E J) := by
    unfold nativeInteractionInsertion
    rw [algHom_logInsertion Q hScalar]
    simp only [E, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_sub, map_mul]
    rfl
  rw [hOut]
  change HasSum (fun n => b.coord u (coeff (n+1) S)) _ at ht
  simpa only [hC] using ht

end TiltedIsing.Impl.RG.Weak51.WardMerger
