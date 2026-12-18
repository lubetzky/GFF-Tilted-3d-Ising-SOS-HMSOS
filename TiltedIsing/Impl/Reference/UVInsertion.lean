-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ReceivingInteraction
import all TiltedIsing.Impl.Reference.ReceivingInteraction
import all TiltedIsing.Impl.Reference.GMT20UVConnectedLog
import Mathlib.Tactic

/-! # Signed separation of the native UV source endpoint -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock

/-- On the finite UV carrier used by the actual source restart, the signed
one-source logarithm splits into the free density and the connected
interaction contribution. The two terms in the latter use the same
mode restriction and retain the scalar subtraction. -/
theorem nativeUVInsertion_eq_local_add_interaction_of_vacuum
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (v : GMT20NativePotential) (g : ℂ)
    {c L : ℝ} (hc : 0 < c) (hL : 0 < L) {N : ℤ} (hN : c ≤ (2 : ℝ) ^ N) (w : ℤˣ)
    (hW : scalarPart (gmt20NativeUVWeight P χ c v g L N) ≠ 0) :
    let b := gmt20NativeUVRadius N
    let F : Alg (irDim b L) →ₗ[ℂ] Alg (irDim c L) := (gmt20NativeRestrictModes b c L).toLinearMap.comp
      (partialWick (gmt20NativeUVCovariance P χ c L N))
    let U := expTrunc (substitute (gmt20NativeUVVertex P χ v g L N))
    let J := substitute (gmt20NativeUVInsertion P χ L N w w)
    let W := gmt20NativeUVWeight P χ c v g L N
    gmt20NativeLogInsertion W (F (U * J)) =
      (P.Z : ℂ)⁻¹ • localQuadratic c L (fun v => if v = w then 1 else 0) (fun _ => (0, 0)) +
        gmt20NativeLogInsertion W (F ((U - 1) * J) - F (U - 1) * F J) := by
  intro b F U J W
  have hF : F 1 = 1 := by
    simp only [F, LinearMap.comp_apply, partialWick_one, AlgHom.toLinearMap_apply, map_one]
  have hWU : F U = W := rfl
  have hfree : gmt20NativeLogInsertion 1 (F J) =
      (P.Z : ℂ)⁻¹ • localQuadratic c L (fun v => if v = w then 1 else 0) (fun _ => (0, 0)) := by
    simpa only [F, J, restrictedFreeInsertion, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      logInsertionLinear_apply] using nativeUVFreeInsertion_eq_local P χ hc hL hN w
  have h := logInsertion_sub_free_eq F hF U J (show scalarPart (F U) ≠ 0 by rwa [hWU])
  dsimp only at h
  rw [hWU, hfree] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

private theorem inverseWeight_commute {m : ℕ} (W : Alg m) :
    Commute W (inverseWeight W) := by
  unfold inverseWeight
  apply Commute.smul_right
  exact Commute.sum_right _ _ _ fun k _ =>
    ((Commute.one_right W).sub_right ((Commute.refl W).smul_right _)).pow_right k

private theorem map_inverseWeight {m n : ℕ} (E : Alg m →ₐ[ℂ] Alg n)
    (hE : ∀ W, scalarPart (E W) = scalarPart W) {W : Alg m}
    (hW : scalarPart W ≠ 0) : E (inverseWeight W) = inverseWeight (E W) := by
  have hEW : scalarPart (E W) ≠ 0 := by rwa [hE]
  have hleft : E W * inverseWeight (E W) = 1 :=
    (inverseWeight_commute (E W)).eq.trans (inverseWeight_mul hEW)
  calc
    E (inverseWeight W) = E (inverseWeight W) * (E W * inverseWeight (E W)) := by rw [hleft, mul_one]
    _ = inverseWeight (E W) := by rw [← mul_assoc, ← map_mul, inverseWeight_mul hW, map_one, one_mul]

/-- The signed one-source logarithm commutes with a scalar-preserving
exterior restriction at the original nonzero vacuum. The vacuum
subtraction is transported with the marked numerator. -/
theorem map_logInsertion {m n : ℕ} (E : Alg m →ₐ[ℂ] Alg n)
    (hE : ∀ W, scalarPart (E W) = scalarPart W) {W : Alg m}
    (hW : scalarPart W ≠ 0) (J : Alg m) :
    E (gmt20NativeLogInsertion W J) = gmt20NativeLogInsertion (E W) (E J) := by
  change E (inverseWeight W * J - algebraMap ℂ (Alg m) (scalarPart (inverseWeight W * J))) =
    inverseWeight (E W) * E J - algebraMap ℂ (Alg n) (scalarPart (inverseWeight (E W) * E J))
  have hJ : E (inverseWeight W * J) = inverseWeight (E W) * E J := by
    rw [map_mul, map_inverseWeight E hE hW]
  rw [map_sub, hJ, E.commutes, ← hJ, hE]

/-- The actual finite C.3 marked UV logarithm can be formed on the
full UV carrier and then restricted to the low modes. This is the same
vacuum-normalized insertion used in the selected native restart. -/
theorem nativeUVLogInsertion_eq_restrictModes_of_vacuum
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (v : GMT20NativePotential)
    (g : ℂ) (c L : ℝ) (N : ℤ) (w : ℤˣ)
    (hW : scalarPart (gmt20NativeUVWeight P χ c v g L N) ≠ 0) :
    let b := gmt20NativeUVRadius N
    let E := gmt20NativeRestrictModes b c L
    let wick := partialWick (gmt20NativeUVCovariance P χ c L N)
    let U := expTrunc (substitute (gmt20NativeUVVertex P χ v g L N))
    let J := substitute (gmt20NativeUVInsertion P χ L N w w)
    gmt20NativeLogInsertion (gmt20NativeUVWeight P χ c v g L N) (E (wick (U * J))) =
      E (gmt20NativeLogInsertion (wick U) (wick (U * J))) := by
  intro b E wick U J
  have hE (A : Alg (irDim b L)) : scalarPart (E A) = scalarPart A :=
    scalarPart_restrictModes b c L A
  have hW' : scalarPart (wick U) ≠ 0 := by
    rw [← hE]
    exact hW
  exact (map_logInsertion E hE hW' (wick (U * J))).symm

end TiltedIsing.Impl.Reference.Packet7R1
