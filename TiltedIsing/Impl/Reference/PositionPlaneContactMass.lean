-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellWithContacts

/-! # Ordinary plane contact mass -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The complete prescribed ordinary contact block consists of the ordered
quartic. Its engineering weight is independent of the receiving radius. -/
theorem nativePositionPrescribedOrdinaryContacts_planeMass
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (κ ρ R : ℝ) (hR : 0 < R) :
    let labels := nativePositionLocalWordLabels
    nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0)
      (nativePositionContactAtoms labels (nativePositionPrescribedContacts D g w j) 0) =
      ENNReal.ofReal (ρ^4) *
        ‖((packet7C3NativeOrdinaryHistory D g).localCoefficients j).quartic /
          ((packet7C3Parameters D).sqrtDisc : ℂ)^2‖ₑ := by
  classical
  intro labels
  let l₀ : NativePositionLocalLabel 0 := Sum.inr nativePositionLocalQuarticColors
  let c := ((packet7C3NativeOrdinaryHistory D g).localCoefficients j).quartic /
        ((packet7C3Parameters D).sqrtDisc : ℂ)^2
  have hContact (l : NativePositionLocalLabel 0) :
      nativePositionPrescribedContacts D g w j 0 l = if l = l₀ then c else 0 := by
    change nativePositionPrescribedOrdinaryContacts D g j l = _
    change ((Fin 2 → Bool × Bool) × Option (Fin 2 × Fin 2)) ⊕
      (Fin 4 → Bool × Bool) at l
    cases l with
    | inl l => simp [nativePositionPrescribedOrdinaryContacts, l₀]
    | inr β =>
      split_ifs with h
      · have hβ : β = nativePositionLocalQuarticColors := Sum.inr.inj h
        subst β
        unfold nativePositionPrescribedOrdinaryContacts
        dsimp only
        split_ifs with h'
        · rfl
        · exact (h' rfl).elim
      · unfold nativePositionPrescribedOrdinaryContacts
        dsimp only
        split_ifs with hβ
        · exact (h (congrArg Sum.inr hβ)).elim
        · rfl
  unfold nativeJetPlaneFamilyMass
  rw [tsum_eq_single l₀]
  · rw [nativePositionContactAtoms, hContact, if_pos rfl]
    have hMeas : Measurable (fun x : (Fin 4 ⊕ Fin 0) → ℝ × ℝ =>
        referencePlanar_steinerWeight κ (R • x)) :=
      (referencePlanar_steinerWeight_measurable _).comp (measurable_const_smul _)
    change ENNReal.ofReal (ρ^4 * (Real.sqrt R)^4 * R^(ordinaryJetOrder
      (fun _ : Fin 4 => []) + 0) / R^2) *
      (∫⁻ x, referencePlanar_steinerWeight κ (R • x)
        ∂(VectorMeasure.dirac (0 : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) c).variation) = _
    rw [VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac' _ hMeas, smul_eq_mul]
    have hWeight : referencePlanar_steinerWeight κ (0 : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) = 1 := by
      unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight
      change ENNReal.ofReal (referenceUV_steinerWeight κ (Finset.univ.image
        (fun _ : Fin 4 ⊕ Fin 0 => (0 : ℝ × ℝ)))) = 1
      rw [Finset.image_const Finset.univ_nonempty]
      simp [referenceUV_steinerWeight, referenceUV_steinerLength_singleton]
    rw [smul_zero, hWeight, mul_one]
    congr 1
    simp only [ordinaryJetOrder, List.length_nil, Finset.sum_const_zero, add_zero, pow_zero, mul_one]
    rw [show (Real.sqrt R)^4 = R^2 by
      rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hR.le]]
    rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 hR.ne')]
  · intro l hl
    simp [nativePositionContactAtoms, hContact, hl]

end TiltedIsing.Impl.Reference.Packet7R1
