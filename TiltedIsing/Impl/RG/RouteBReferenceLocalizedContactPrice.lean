-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceLocalizedOrdinary
public import TiltedIsing.Impl.RG.RouteBReferenceBoundedSourceActivity
import TiltedIsing.Impl.Reference.PositionPlaneContactMass

/-! # The ordinary contact at the common Route B field price -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The localized receiver's prescribed ordinary contact has exactly the
engineering cost of the canonical quartic, uniformly in the shell scale. -/
theorem packet9RouteB_receiverOrdinaryContact_degreeSum
    (D : AdaptedInfraredCutoffData) (g κ A : ℝ) (M j : ℕ) :
    (∑' f, ∑' v : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
      boundedSourceInputActivity M κ A 1 j (receiverContact D g 0 j) ⟨f,0,v⟩) =
      ENNReal.ofReal (A^4) *
        ‖((packet7C3NativeOrdinaryHistory D g).localCoefficients j).quartic /
          ((packet7C3Parameters D).sqrtDisc : ℂ)^2‖ₑ := by
  classical
  let β₀ : ReceiverLegs 4 := fun l => (nativePositionLocalQuarticColors l, JetMultiIndex.zero)
  let col₀ : Fin 0 → Fin 3 := Fin.elim0
  let F (f : ℕ) (v : ReceiverLegs f × (Fin 0 → Fin 3)) :=
    boundedSourceInputActivity M κ A 1 j (receiverContact D g 0 j) ⟨f,0,v⟩
  change (∑' f, ∑' v, F f v) = _
  have hZero (f : ℕ) (v : ReceiverLegs f × (Fin 0 → Fin 3))
      (h : receiverContact D g 0 j f 0 v.1 v.2 = 0) : F f v = 0 := by
    simp [F, boundedSourceInputActivity, h]
  rw [tsum_eq_single 4, tsum_eq_single (β₀, col₀)]
  · let R := ((2 : ℝ)^j)⁻¹
    have hR : 0 < R := by dsimp [R]; positivity
    let l₀ : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
    let labels := nativePositionLocalWordLabels
    let contact := nativePositionContactAtoms labels (nativePositionPrescribedContacts D g 1 j) 0
    have hRow :
        receiverContact D g 0 j 4 0 β₀ col₀ = contact l₀ := by
      simp [receiverContact, contact, nativePositionContactAtoms, l₀, β₀]
      rfl
    have hDirs (l : Fin 4) : selectedPlaneDirections (β₀ l) = [] := by
      simp [β₀, selectedPlaneDirections, JetMultiIndex.zero]
    have hActivity : F 4 (β₀, col₀) =
        nativePositionPlaneLabelMass κ A R (labels.directions 0 l₀) (contact l₀) := by
      simp only [F, boundedSourceInputActivity, even_iff_two_dvd, Nat.reduceDvd,
        Nat.ofNat_pos, zero_le, and_self, ite_true, hDirs, List.length_nil,
        Finset.sum_const_zero, zero_add, pow_zero, mul_one, Nat.factorial_zero,
        Nat.cast_one, div_one, hRow]
      have hLabelDirs : labels.directions 0 l₀ = (fun _ : Fin 4 => []) := rfl
      have hLabelDegree : labels.degree 0 l₀ = 4 := rfl
      simp only [nativePositionPlaneLabelMass, hLabelDegree, hLabelDirs, Fin.val_zero, ordinaryJetOrder, List.length_nil,
        Finset.sum_const_zero, zero_add, pow_zero, mul_one]
      change ENNReal.ofReal ((A * Real.sqrt R)^4 / R^2) * _ =
        ENNReal.ofReal (A^4 * (Real.sqrt R)^4 / R^2) * _
      rw [mul_pow] <;> rfl
    rw [hActivity]
    rw [← nativePositionPrescribedOrdinaryContacts_planeMass D g 1 j κ A R hR]
    unfold nativeJetPlaneFamilyMass
    rw [tsum_eq_single l₀]
    · rfl
    · intro l hl
      have hz : contact l = 0 := by
        change VectorMeasure.dirac 0 (nativePositionPrescribedOrdinaryContacts D g j l) = 0
        rcases l with ⟨β, slope⟩ | β
        · simp [nativePositionPrescribedOrdinaryContacts]
        · have hβ : β ≠ nativePositionLocalQuarticColors := fun h => hl (congrArg Sum.inr h)
          simp [nativePositionPrescribedOrdinaryContacts, hβ]
      change nativePositionPlaneLabelMass κ A R (labels.directions 0 l) (contact l) = 0
      rw [hz]
      simp [nativePositionPlaneLabelMass]
  · intro v hv
    refine hZero 4 v ?_
    by_cases hjets : ∀ l, (v.1 l).2 = JetMultiIndex.zero
    · have hβ : (fun l => (v.1 l).1) ≠ nativePositionLocalQuarticColors := by
        intro h
        apply hv
        refine Prod.ext (funext fun l => Prod.ext (congrFun h l) (hjets l)) (Subsingleton.elim ..)
      simp [receiverContact, hjets, nativePositionPrescribedOrdinaryContacts, hβ]
    · simp [receiverContact, hjets]
  · intro f hf
    refine (tsum_congr (fun v => hZero f v ?_)).trans tsum_zero
    rcases f with _ | _ | _ | _ | _ | f
    all_goals first | exact (hf rfl).elim | simp [receiverContact]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
