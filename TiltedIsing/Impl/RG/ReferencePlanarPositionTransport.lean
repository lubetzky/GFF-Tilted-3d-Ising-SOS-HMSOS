-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedUVBand
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Position coordinates dual to the momentum frame

The momentum map is `A / s`. Physical displacements transform by
`s A⁻ᵀ`, as follows by preserving the Fourier phase.
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- Position frame dual to the momentum frame `A / s`. -/
@[expose] noncomputable def referencePlanar_dualPosition
    (D : AdaptedInfraredCutoffData) (s : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (momentumPairing (D.A.symm (s, 0)) x, momentumPairing (D.A.symm (0, s)) x)

/-- The momentum and position transports preserve the Fourier phase. -/
theorem referencePlanar_dualPosition_pairing
    (D : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (q x : ℝ × ℝ) :
    momentumPairing (D.A (s⁻¹ • q)) (referencePlanar_dualPosition D s x) =
      momentumPairing q x := by
  let k := D.A (s⁻¹ • q)
  have hq : q = D.A.symm (s • k) := by
    dsimp only [k]
    rw [← map_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, D.A.symm_apply_apply]
  have hk : s • k = k.1 • (s, 0) + k.2 • (0, s) := by
    ext <;> simp <;> ring
  calc
    _ = momentumPairing (D.A.symm (s • k)) x := by
      change momentumPairing k (referencePlanar_dualPosition D s x) = _
      rw [hk, map_add, map_smul, map_smul]
      simp [momentumPairing, referencePlanar_dualPosition]
      ring
    _ = _ := by rw [← hq]

/-- The physical Fourier integral with the phase `⟨q, −x⟩` gives the
unit-frame covariance at the dual position and the explicit Fourier
Jacobian. This applies to every finite ultraviolet band. -/
theorem referencePlanar_p115_physicalSpatialBand
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (h : ℤ) (n : ℕ) (chirality : Bool) (x : ℝ × ℝ) :
    let s := infraredScale D.shell 0
    (∑ j ∈ Finset.range n, (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
      ∫ q, Complex.exp (Complex.I * (momentumPairing q (-x) : ℂ)) *
        ((referencePlanar_adaptedIntegerShellCutoff D (h + 1 + (j : ℤ)) q : ℂ) /
          linearDispersion D.shell (if chirality then 0 else 1) q)) =
      ((s : ℂ) * (if chirality then Complex.I else -Complex.I))⁻¹ *
        ((s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) •
          referencePlanar_spatialBand h n chirality (referencePlanar_dualPosition D s x)) := by
  intro s
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hneg : -(referencePlanar_dualPosition D s x) = referencePlanar_dualPosition D s (-x) := by
    ext <;> simp [referencePlanar_dualPosition, momentumPairing] <;> ring
  have hphase (q : ℝ × ℝ) :
      momentumPairing (D.A ((infraredScale D.shell 0)⁻¹ • q))
        (-(referencePlanar_dualPosition D s x)) = momentumPairing q (-x) := by
    rw [hneg]
    exact referencePlanar_dualPosition_pairing D s hs q (-x)
  have H := referencePlanar_adapted_spatialBand D hχ h n chirality
    (referencePlanar_dualPosition D s x)
  simp_rw [hphase] at H
  exact H

/-- The dual position map as a real linear map. -/
@[expose] noncomputable def referencePlanar_dualPositionLinear (D : AdaptedInfraredCutoffData) (s : ℝ) :
    (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun := referencePlanar_dualPosition D s
  map_add' := by intro x y; ext <;> simp [referencePlanar_dualPosition, momentumPairing] <;> ring
  map_smul' := by intro a x; ext <;> simp [referencePlanar_dualPosition, momentumPairing] <;> ring

/-- The position Jacobian is reciprocal to the momentum pushforward
Jacobian, since the position map is the inverse transpose. -/
theorem referencePlanar_dualPositionJacobian
    (D : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) :
    Measure.map (referencePlanar_dualPosition D s) volume =
      ENNReal.ofReal (|LinearMap.det D.A.toLinearEquiv.toLinearMap| / s^2) • volume := by
  let e := D.A.toLinearEquiv
  let B := referencePlanar_dualPositionLinear D s
  have hdet : LinearMap.det B = s^2 * LinearMap.det e.symm.toLinearMap := by
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ) B,
      ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ) e.symm.toLinearMap,
      Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply]
    simp only [Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]
    change (referencePlanar_dualPosition D s (1, 0)).1 *
        (referencePlanar_dualPosition D s (0, 1)).2 -
        (referencePlanar_dualPosition D s (0, 1)).1 *
        (referencePlanar_dualPosition D s (1, 0)).2 =
        s^2 * ((e.symm (1, 0)).1 * (e.symm (0, 1)).2 -
          (e.symm (0, 1)).1 * (e.symm (1, 0)).2)
    have hv₁ : D.A.symm (s, 0) = s • D.A.symm (1, 0) := by
      calc
        _ = D.A.symm (s • ((1, 0) : ℝ × ℝ)) := congrArg D.A.symm (by simp)
        _ = _ := map_smul D.A.symm _ _
    have hv₂ : D.A.symm (0, s) = s • D.A.symm (0, 1) := by
      calc
        _ = D.A.symm (s • ((0, 1) : ℝ × ℝ)) := congrArg D.A.symm (by simp)
        _ = _ := map_smul D.A.symm _ _
    simp only [referencePlanar_dualPosition, momentumPairing, hv₁, hv₂,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, e,
      ContinuousLinearEquiv.coe_symm_toLinearEquiv]
    ring
  have he : LinearMap.det e.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' e).ne_zero
  have hi : LinearMap.det e.symm.toLinearMap = (LinearMap.det e.toLinearMap)⁻¹ := by
    rw [← LinearEquiv.coe_inv_det, Units.val_inv_eq_inv_val, LinearEquiv.coe_det]
  rw [hi] at hdet
  have hB : LinearMap.det B ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (pow_ne_zero _ hs.ne') (inv_ne_zero he)
  change Measure.map B volume = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hB, hdet, mul_inv_rev, inv_inv,
    abs_mul, abs_inv, abs_of_nonneg (sq_nonneg s), div_eq_mul_inv]

end TiltedIsing.Impl.RG
