-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarReferenceFamily
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedFourierJacobian
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Pinned coordinate transport

The anchor remains a Dirac mass under a linear coordinate change; all other
sites acquire the same one-site Jacobian.  This is the product-measure part
of the adapted selected-coefficient change of variables.
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- A coordinatewise measurable equivalence fixing zero transports the pinned
product measure, without assigning a Lebesgue Jacobian to the anchor. -/
theorem referencePlanar_pinnedMeasure_map_equiv {r q : ℕ}
    (anchor : Fin (2*r+q)) (e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)) (he : e 0 = 0) :
    (referencePlanar_barePinnedMeasure anchor).map (fun x i => e (x i)) =
      Measure.pi (fun i => if i = anchor then Measure.dirac 0 else volume.map e) := by
  classical
  let μ : Fin (2*r+q) → Measure (ℝ × ℝ) :=
    fun i => if i = anchor then Measure.dirac 0 else volume
  have hσ (i : Fin (2*r+q)) : SigmaFinite (μ i) := by
    dsimp [μ]
    split <;> infer_instance
  have hσmap (i : Fin (2*r+q)) : SigmaFinite ((μ i).map e) := by
    letI := hσ i
    exact e.sigmaFinite_map
  letI : ∀ i, SigmaFinite ((μ i).map e) := hσmap
  change (Measure.pi μ).map (fun x i => e (x i)) = _
  rw [Measure.pi_map_pi (fun i => e.measurable.aemeasurable)]
  congr 1
  funext i
  by_cases hi : i = anchor
  · simp [μ, hi, Measure.map_dirac' e.measurable, he]
  · simp [μ, hi]

/-- A linear map commutes with the output reanchoring operation. -/
theorem referencePlanar_linear_reanchor {I : Type*} (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
    (j : I) (x : I → ℝ × ℝ) :
    referenceUV_reanchor j (fun i => T (x i)) =
      fun i => T (referenceUV_reanchor j x i) := by
  funext i
  simp [referenceUV_reanchor, map_sub]

/-- The adapted frame transports every unpinned site with its explicit
two-dimensional Jacobian, while the pinned site remains a Dirac mass. -/
theorem referencePlanar_adapted_pinnedMeasure_map {r q : ℕ}
    (anchor : Fin (2*r+q)) (D : AdaptedInfraredCutoffData)
    (s : ℝ) (hs : 0 < s) :
    (referencePlanar_barePinnedMeasure anchor).map
        (fun x i => D.A (s⁻¹ • x i)) =
      Measure.pi (fun i => if i = anchor then Measure.dirac 0 else
        ENNReal.ofReal (s^2 / |LinearMap.det D.A.toLinearEquiv.toLinearMap|) • volume) := by
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    D.A.toLinearEquiv.toLinearMap.comp (s⁻¹ • LinearMap.id)
  have hL : LinearMap.det L ≠ 0 := by
    dsimp [L]
    rw [LinearMap.det_comp, LinearMap.det_smul]
    simp [hs.ne', (LinearEquiv.isUnit_det' D.A.toLinearEquiv).ne_zero]
  let e := (L.equivOfDetNeZero hL).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he : e 0 = 0 := by
    change L 0 = 0
    exact map_zero L
  have h := referencePlanar_pinnedMeasure_map_equiv anchor e he
  change (referencePlanar_barePinnedMeasure anchor).map
    (fun x i => D.A (s⁻¹ • x i)) =
      Measure.pi (fun i => if i = anchor then Measure.dirac 0 else
        volume.map (fun x => D.A (s⁻¹ • x))) at h
  rw [referencePlanar_adapted_fourierJacobian_explicit D s hs] at h
  exact h

end TiltedIsing.Impl.RG
