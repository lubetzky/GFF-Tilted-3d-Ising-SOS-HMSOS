-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedPlaneSize
import TiltedIsing.Impl.Reference.PlaneLocalTestSize

/-! # Finite-degree tested sizes for the Route B receiving contractions -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem exists_planeLabelTestRadius (D : AdaptedInfraredCutoffData) {s : ℝ}
    (hs : 0 < s) : ∃ r > 0, planeSlotConst D * r ≤ s := by
  let c := max 1 (planeSlotConst D)
  have hc : 0 < c := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨s / c, div_pos hs hc, ?_⟩
  calc
    planeSlotConst D * (s/c) ≤ c * (s/c) :=
      mul_le_mul_of_nonneg_right (le_max_right ..) (div_pos hs hc).le
    _ = s := by rw [mul_comm, div_mul_cancel₀ _ hc.ne']

/-- The finite ordinary receiving mass gives size data at every tested
radius, by extending each fixed degree from a positive radius. -/
theorem routeB_ordinaryReceivingSize_of_mass
    (D : AdaptedInfraredCutoffData) {I : Type*} (deg : I → ℕ)
    (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    {κ ρ s R : ℝ} (hκ : 0 ≤ κ) (hρ : 1 ≤ ρ) (hs : 0 < s) (hR : 0 ≤ R)
    (hdeg : ∀ l, 0 < deg l) (hdirs : ∀ l k, (dirs l k).length ≤ 2)
    (hMass : nativeJetPlaneFamilyMass deg κ ρ s s dirs U < ⊤) :
    PlaneLabelSizeData D deg dirs U R := by
  obtain ⟨r, hr, hTest⟩ := exists_planeLabelTestRadius D hs
  have hSize := @planeLabelSizeData_of_planeMass D I deg dirs U κ ρ s s 1 r
    hκ (zero_lt_one.trans_le hρ) hs hdeg hdirs hMass.ne r hr.le le_rfl
    (by simpa only [one_mul] using hTest) (by simpa only [one_pow] using hρ)
  exact PlaneLabelSizeData.of_radius_of_derivativeCap D deg dirs U hr hR hSize hdirs

/-- Finite mass of the normalized marked rows controls their fermion
restrictions on each receiving test, at any fixed momentum radius. -/
theorem routeB_markedReceivingSize_of_mass
    (D : AdaptedInfraredCutoffData) {I : Type*} (deg : I → ℕ)
    (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    {κ ρ s R : ℝ} (hκ : 0 ≤ κ) (hρ : 1 ≤ ρ) (hs : 0 < s) (hR : 0 ≤ R)
    (hdirs : ∀ l k, (dirs l k).length ≤ 2)
    (hMass : nativeJetPlaneFamilyMass deg κ ρ s s dirs U < ⊤) :
    PlaneLabelSizeData D deg dirs (fun l => (U l).map (fermionRestrict (deg l) 1)) R := by
  obtain ⟨r, hr, hTest⟩ := exists_planeLabelTestRadius D hs
  have hSize := planeLabelSizeData_markedPush D deg dirs U hκ (zero_lt_one.trans_le hρ) hs
    hdirs hMass.ne hr.le (c := 1) le_rfl (by simpa only [one_mul] using hTest)
    (by simpa only [one_pow] using hρ)
  exact PlaneLabelSizeData.of_radius_of_derivativeCap D deg dirs _ hr hR hSize hdirs

end TiltedIsing.Impl.Reference.Packet7R1
