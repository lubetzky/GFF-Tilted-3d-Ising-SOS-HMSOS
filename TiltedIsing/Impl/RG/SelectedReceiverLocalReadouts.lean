-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverBridge
public import TiltedIsing.Impl.Reference.W4MarkedContactIdent
import Mathlib.Tactic

/-! # Coefficient readouts for the selected receiver's local subtraction -/

@[expose] public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem receiverDirectionNil_jetZero (a : SelectedPlaneLeg)
    (h : selectedPlaneDirections a = []) : a.2 = JetMultiIndex.zero := by
  rcases a with ⟨χ, η⟩
  apply Subtype.ext
  funext i
  have hl : η.val 0 + η.val 1 = 0 := by
    have hlen := congrArg List.length h
    simpa [selectedPlaneDirections, List.length_replicate,
      List.length_append, Fin.sum_univ_two] using hlen
  fin_cases i <;> simp [JetMultiIndex.zero] <;> omega

private theorem receiverOrderZero_jetZero {f : ℕ} (β : ReceiverLegs f)
    (h : ordinaryJetOrder (selectedPlaneDirections ∘ β) = 0) :
    ∀ k, (β k).2 = JetMultiIndex.zero := by
  intro k
  exact receiverDirectionNil_jetZero (β k)
    ((ordinaryJetOrder_eq_zero_iff (selectedPlaneDirections ∘ β)).mp h k)

/-- A contact supported at the zero position reads as its coefficient when every field leg is
undifferentiated. -/
theorem receiverLeaf_dirac_of_zeroDirections (D : AdaptedInfraredCutoffData)
    {f m : ℕ} (a : ℂ) (β : ReceiverLegs f)
    (hβ : ∀ k, selectedPlaneDirections (β k) = []) (p : Slots f m → Plane) :
    receiverLeaf D (VectorMeasure.dirac 0 a) (selectedPlaneDirections ∘ β) p = a := by
  classical
  unfold receiverLeaf planeLeafSymbolTerm
  have hprod : ∏ l : Fin f,
      planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        (p (.inl l)) (selectedPlaneDirections (β l)) = 1 := by
    apply Finset.prod_eq_one
    intro l hl
    simp [planeDerivFactor, hβ l]
  have hprod' : ∏ l : Fin f,
      planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        (p (.inl l)) ((selectedPlaneDirections ∘ β) l) = 1 := by
    simpa only [Function.comp_apply] using hprod
  rw [hprod']
  simp [planeLeafReadout, planeLeafPhase, planeLinePairing_apply,
    ContinuousLinearMap.mul_apply']

private theorem receiverLeaf_zero (D : AdaptedInfraredCutoffData)
    {f m : ℕ} (β : ReceiverLegs f) (p : Slots f m → Plane) :
    receiverLeaf D (0 : VM f m) (selectedPlaneDirections ∘ β) p = 0 := by
  simp [receiverLeaf, planeLeafSymbolTerm, planeLeafReadout]

/-- The four scalar coefficient relations needed to compare the local polynomial with the
normalized contact atoms. The quadratic constant mass is zero; the corrected first moment
vanishes; the quartic mass is the ordinary normalized contact; and the one-source mass is the
chirality-weighted marked contact. -/
theorem receiverLocalAction_eq_contact_of_normalizedReadouts
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ) (j : ℕ)
    (v : SelectedPlaneWords) {f m : ℕ} (he : Even f) (hf : 0 < f) (hm : m ≤ 2)
    (col : Fin m → Fin 3) (α : Fin f → Bool × Bool) (p : Slots f m → Plane)
    (hp : ∑ a, p a = 0)
    (hZeroMass : ∀ (β : ReceiverLegs 2) (π : Equiv.Perm (Fin 2))
      (α₂ : Fin 2 → Bool × Bool) (col₀ : Fin 0 → Fin 3),
      (fun k => (β k).1) = α₂ ∘ π →
      (prepared D g j v 2 0 β col₀) Set.univ = 0)
    (hCorrectedSlope : ∀ (β : ReceiverLegs 2) (π : Equiv.Perm (Fin 2))
      (α₂ : Fin 2 → Bool × Bool) (col₀ : Fin 0 → Fin 3)
      (p₂ : Slots 2 0 → Plane),
      (fun k => (β k).1) = α₂ ∘ π →
      (∀ k, (β k).2 = JetMultiIndex.zero) → (∑ a, p₂ a = 0) →
      planeFirstMoment (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        (prepared D g j v 2 0 β col₀) p₂ = 0)
    (hQuartic : ∀ (β : ReceiverLegs 4) (π : Equiv.Perm (Fin 4))
      (α₄ : Fin 4 → Bool × Bool) (col₀ : Fin 0 → Fin 3),
      (fun k => (β k).1) = α₄ ∘ π →
      (∀ k, (β k).2 = JetMultiIndex.zero) →
      (prepared D g j v 4 0 β col₀) Set.univ =
        nativePositionPrescribedOrdinaryContacts D g j
          (.inr (fun k => (β k).1)))
    (hMarked : ∀ (β : ReceiverLegs 2) (π : Equiv.Perm (Fin 2))
      (col₁ : Fin 1 → Fin 3) (α₂ : Fin 2 → Bool × Bool),
      (fun k => (β k).1) = α₂ ∘ π →
      (∀ k, (β k).2 = JetMultiIndex.zero) →
      (prepared D g j v 2 1 β col₁) Set.univ =
        ∑ ω : Bool, c (col₁ 0) ω / packet9InitialDensity D g
          (if ω then 1 else -1) * (nativeDivisor D g j)⁻¹ *
            nativePositionPrescribedMarkedContacts D g
              (if ω then 1 else -1) j (fun k => (β k).1)) :
    receiverLocalAction D (prepared D g j v) col α p =
      receiverAction D (receiverContact D g c j) col α p := by
  classical
  have hleaf (β : ReceiverLegs f) (π : Equiv.Perm (Fin f))
      (hlabel : (fun k => (β k).1) = α ∘ π) :
      receiverLocal D (selectedPlaneDirections ∘ β)
          (prepared D g j v f m β col) (p ∘ Equiv.sumCongr π (Equiv.refl (Fin m))) =
        receiverLeaf D (receiverContact D g c j f m β col)
          (selectedPlaneDirections ∘ β)
          (p ∘ Equiv.sumCongr π (Equiv.refl (Fin m))) := by
    rcases m with _ | _ | m₂
    · by_cases hf2 : f = 2
      · subst f
        let dirs := selectedPlaneDirections ∘ β
        by_cases hOrd : ordinaryJetOrder dirs = 0
        · have hdirs := receiverOrderZero_jetZero β hOrd
          have hpπ : ∑ a, (p ∘ Equiv.sumCongr π (Equiv.refl (Fin 0))) a = 0 := by
            exact (Equiv.sum_comp (Equiv.sumCongr π (Equiv.refl (Fin 0))) p).trans hp
          have hmoment := hCorrectedSlope β π α col _ hlabel hdirs hpπ
          change planeTrimLocal (packet7C3Parameters D) (packet7C3PositionScale_pos D)
            dirs (prepared D g j v 2 0 β col)
            (p ∘ Equiv.sumCongr π (Equiv.refl (Fin 0))) = _
          rw [show planeTrimLocal (packet7C3Parameters D) (packet7C3PositionScale_pos D)
              dirs (prepared D g j v 2 0 β col)
              (p ∘ Equiv.sumCongr π (Equiv.refl (Fin 0))) =
              (prepared D g j v 2 0 β col) Set.univ +
                planeFirstMoment (packet7C3Parameters D) (packet7C3PositionScale_pos D)
                  (prepared D g j v 2 0 β col)
                  (p ∘ Equiv.sumCongr π (Equiv.refl (Fin 0))) by
            simp [planeTrimLocal, dirs, hOrd]]
          rw [hZeroMass β π α col hlabel, hmoment]
          simp [receiverContact, receiverLeaf_zero]
        · by_cases hOrd1 : ordinaryJetOrder dirs = 1
          · change planeTrimLocal (packet7C3Parameters D) (packet7C3PositionScale_pos D)
              dirs (prepared D g j v 2 0 β col)
              (p ∘ Equiv.sumCongr π (Equiv.refl (Fin 0))) = _
            rw [show planeTrimLocal (packet7C3Parameters D) (packet7C3PositionScale_pos D)
                dirs (prepared D g j v 2 0 β col)
                (p ∘ Equiv.sumCongr π (Equiv.refl (Fin 0))) =
                (∏ l : Fin 2, planeDerivFactor (packet7C3Parameters D)
                  (packet7C3PositionScale_pos D)
                  ((p ∘ Equiv.sumCongr π (Equiv.refl (Fin 0))) (.inl l)) (dirs l)) *
                  (prepared D g j v 2 0 β col) Set.univ by
              simp [planeTrimLocal, dirs, hOrd1]]
            rw [hZeroMass β π α col hlabel]
            simp [receiverContact, receiverLeaf_zero]
          · simp [receiverLocal, planeTrimLocal, dirs, hOrd, hOrd1,
              receiverContact, receiverLeaf_zero]
      · by_cases hf4 : f = 4
        · subst f
          by_cases hOrd : ordinaryJetOrder (selectedPlaneDirections ∘ β) = 0
          · have hdirs := receiverOrderZero_jetZero β hOrd
            have hquartic := hQuartic β π α col hlabel hdirs
            have hleaf := receiverLeaf_dirac_of_zeroDirections D (m := 0)
              (nativePositionPrescribedOrdinaryContacts D g j
                (.inr (fun k => (β k).1))) β
              (fun k => (ordinaryJetOrder_eq_zero_iff _).mp hOrd k)
              (p ∘ Equiv.sumCongr π (Equiv.refl (Fin 0)))
          
            change planeTrimLocal (packet7C3Parameters D) (packet7C3PositionScale_pos D)
              (selectedPlaneDirections ∘ β) (prepared D g j v 4 0 β col)
              (p ∘ Equiv.sumCongr π (Equiv.refl (Fin 0))) = _
            rw [show planeTrimLocal (packet7C3Parameters D) (packet7C3PositionScale_pos D)
                (selectedPlaneDirections ∘ β) (prepared D g j v 4 0 β col)
                (p ∘ Equiv.sumCongr π (Equiv.refl (Fin 0))) =
                (prepared D g j v 4 0 β col) Set.univ by
              simp [planeTrimLocal, hOrd]]
            rw [hquartic]
            rw [show receiverContact D g c j 4 0 β col =
                VectorMeasure.dirac 0 (nativePositionPrescribedOrdinaryContacts D g j
                  (.inr (fun k => (β k).1))) by simp [receiverContact, hdirs]]
            exact hleaf.symm
          · have hnot : ¬ ∀ k, (β k).2 = JetMultiIndex.zero := by
              intro hz
              have hd : ∀ k, selectedPlaneDirections (β k) = [] := by
                intro k
                simp [selectedPlaneDirections, JetMultiIndex.zero, hz k]
              have : ordinaryJetOrder (selectedPlaneDirections ∘ β) = 0 :=
                (ordinaryJetOrder_eq_zero_iff _).2 hd
              exact hOrd this
            simp [receiverLocal, planeTrimLocal, hOrd, receiverContact, hnot, receiverLeaf_zero]
        · simp [receiverLocal, planeTrimLocal, hf2, hf4, receiverContact, receiverLeaf_zero]
    · by_cases hf2 : f = 2
      · subst f
        by_cases hOrd : ordinaryJetOrder (selectedPlaneDirections ∘ β) = 0
        · have hdirs := receiverOrderZero_jetZero β hOrd
          have hmark := hMarked β π col α hlabel hdirs
          have hleaf := receiverLeaf_dirac_of_zeroDirections D (m := 1)
            (∑ ω : Bool, c (col 0) ω / packet9InitialDensity D g
              (if ω then 1 else -1) * (nativeDivisor D g j)⁻¹ *
                nativePositionPrescribedMarkedContacts D g
                  (if ω then 1 else -1) j (fun k => (β k).1)) β
            (fun k => (ordinaryJetOrder_eq_zero_iff _).mp hOrd k)
            (p ∘ Equiv.sumCongr π (Equiv.refl (Fin 1)))
          change receiverLocal D (selectedPlaneDirections ∘ β)
            (prepared D g j v 2 1 β col)
            (p ∘ Equiv.sumCongr π (Equiv.refl (Fin 1))) = _
          rw [show receiverLocal D (selectedPlaneDirections ∘ β)
              (prepared D g j v 2 1 β col)
              (p ∘ Equiv.sumCongr π (Equiv.refl (Fin 1))) =
              (prepared D g j v 2 1 β col) Set.univ by simp [receiverLocal, hOrd]]
          rw [hmark]
          rw [show receiverContact D g c j 2 1 β col =
              VectorMeasure.dirac 0
                (∑ ω : Bool, c (col 0) ω / packet9InitialDensity D g
                  (if ω then 1 else -1) * (nativeDivisor D g j)⁻¹ *
                    nativePositionPrescribedMarkedContacts D g
                      (if ω then 1 else -1) j (fun k => (β k).1)) by
            simp [receiverContact, hdirs]]
          exact hleaf.symm
        · have hnot : ¬ ∀ k, (β k).2 = JetMultiIndex.zero := by
            intro hz
            have hd : ∀ k, selectedPlaneDirections (β k) = [] := by
              intro k
              simp [selectedPlaneDirections, JetMultiIndex.zero, hz k]
            have : ordinaryJetOrder (selectedPlaneDirections ∘ β) = 0 :=
              (ordinaryJetOrder_eq_zero_iff _).2 hd
            exact hOrd this
          simp [receiverLocal, hOrd, receiverContact, hnot, receiverLeaf_zero]
      · simp [receiverLocal, receiverContact, hf2, receiverLeaf_zero]
    · simp [receiverLocal, receiverContact, receiverLeaf_zero]
  unfold receiverLocalAction receiverAction receiverAlt
  refine Finset.sum_congr rfl fun π _ => ?_
  refine congrArg ((π.sign : ℂ) * ·) ?_
  refine Finset.sum_congr rfl fun β _ => ?_
  change (if (fun k => (β k).1) = α ∘ π then 1 else 0) *
      receiverLocal D (selectedPlaneDirections ∘ β) (prepared D g j v f m β col)
        (p ∘ Equiv.sumCongr π (Equiv.refl (Fin m))) =
    (if (fun k => (β k).1) = α ∘ π then 1 else 0) *
      receiverLeaf D (receiverContact D g c j f m β col)
        (selectedPlaneDirections ∘ β) (p ∘ Equiv.sumCongr π (Equiv.refl (Fin m)))
  by_cases hlab : (fun k => (β k).1) = α ∘ π
  · rw [hleaf β π hlab]
  · simp [hlab]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
