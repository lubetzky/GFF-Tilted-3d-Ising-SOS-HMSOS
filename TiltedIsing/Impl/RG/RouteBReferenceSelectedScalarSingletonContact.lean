-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverBridge
public import TiltedIsing.Impl.RG.RouteBReferenceBoundedSourceActivity
import TiltedIsing.Impl.RG.RouteBReferenceJointHistoryGuards
import TiltedIsing.Impl.RG.SelectedReceiverLocalReadouts

/-! # The local singleton read for the selected scalar receiver -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The localized degree prices through two marks give the moments
needed to compare actions on the same prepared state. -/
theorem routeB_incomingMass_of_preparedDegreeSums
    (D : AdaptedInfraredCutoffData) (g κ ρ : ℝ) (T : State)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hAct : ∀ j m, m ≤ 2 →
      (∑' f, ∑' v : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
        boundedSourceInputActivity 2 κ ρ 1 j (prepared D g j (T j)) ⟨f,m,v⟩) < ⊤) :
    incomingMass D g κ T := by
  intro j f m he hf hm β col
  have hMass := packet9RouteB_jointDegreeSum_spatial_lt_top
    (prepared D g j (T j)) κ ρ hρ j 2 f m hf he hm (hAct j m hm) β col
  let : Nonempty (Slots f m) := ⟨.inl ⟨0,hf⟩⟩
  exact ⟨⟨variation_univ_lt_top_of_scaledSteinerMass κ _ hκ _ hMass⟩, hMass⟩

/-- The localized singleton polynomial is the prepared exterior read at
zero momentum, including zero momentum in the marked slot. -/
theorem routeB_receiverLocalAction_singleton_eq_atZero
    (D : AdaptedInfraredCutoffData) (B : SelectedPlaneWords)
    (col : Fin 1 → Fin 3) (α : Fin 2 → Bool × Bool) (μ : Slots 2 1 → Plane) :
    receiverLocalAction D B col α μ = receiverAction D B col α 0 := by
  classical
  have hRead (β : ReceiverLegs 2) :
      receiverLeaf D (B 2 1 β col) (selectedPlaneDirections ∘ β) 0 =
      if ordinaryJetOrder (selectedPlaneDirections ∘ β) = 0 then (B 2 1 β col) Set.univ else 0 := by
    unfold receiverLeaf planeLeafSymbolTerm planeLeafReadout
    simp only [Pi.zero_apply, planeLeafPhase, map_zero, AddMonoidHom.zero_apply, Complex.exp_zero,
      Finset.prod_const_one]
    have := complexMeasure_isFiniteMeasure_variation (B 2 1 β col)
    rw [VectorMeasure.integral_const]
    simp only [ContinuousLinearMap.mul_apply', one_mul]
    split
    next h =>
      have hDirs := (ordinaryJetOrder_eq_zero_iff (selectedPlaneDirections ∘ β)).mp h
      simp only [hDirs, planeDerivFactor, List.map_nil, List.prod_nil, Finset.prod_const_one, one_mul]
    next h =>
      obtain ⟨l, hl⟩ := not_forall.mp (mt (ordinaryJetOrder_eq_zero_iff _).mpr h)
      have hFactor : planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) 0
          ((selectedPlaneDirections ∘ β) l) = 0 := by
        cases hl' : (selectedPlaneDirections ∘ β) l with
        | nil => exact (hl hl').elim
        | cons a d => simp [planeDerivFactor, planeLinePairing]
      rw [Finset.prod_eq_zero (Finset.mem_univ l) hFactor, zero_mul]
  unfold receiverLocalAction receiverAction receiverAlt
  refine Finset.sum_congr rfl fun π _ => congrArg ((π.sign : ℂ) * ·) ?_
  refine Finset.sum_congr rfl fun β _ =>
    congrArg (fun z : ℂ => (if (fun l => (β l).1) = α ∘ π then 1 else 0) * z) ?_
  change receiverLocal D (selectedPlaneDirections ∘ β) (B 2 1 β col)
    (μ ∘ Equiv.sumCongr π (Equiv.refl (Fin 1))) =
    receiverLeaf D (B 2 1 β col) (selectedPlaneDirections ∘ β) 0
  rw [hRead]
  simp only [receiverLocal, true_and]

/-- The calibrated singleton contact is supported at the origin and has
no derivatives, so its exterior reading is constant in momentum. -/
theorem routeB_receiverContactAction_singleton_eq_atZero
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ) (j : ℕ)
    (col : Fin 1 → Fin 3) (α : Fin 2 → Bool × Bool) (μ : Slots 2 1 → Plane) :
    receiverAction D (receiverContact D g c j) col α μ =
      receiverAction D (receiverContact D g c j) col α 0 := by
  classical
  have hLeaf (β : ReceiverLegs 2) (p : Slots 2 1 → Plane) :
      receiverLeaf D (receiverContact D g c j 2 1 β col) (selectedPlaneDirections ∘ β) p =
        (receiverContact D g c j 2 1 β col) Set.univ := by
    by_cases h : ∀ l, (β l).2 = JetMultiIndex.zero
    · have hDirs (l : Fin 2) : selectedPlaneDirections (β l) = [] := by
        simp [selectedPlaneDirections, h l, JetMultiIndex.zero]
      simp only [receiverContact, ite_eq_left h]
      rw [receiverLeaf_dirac_of_zeroDirections D _ β hDirs]
      simp
    · simp [receiverContact, h, receiverLeaf, planeLeafSymbolTerm, planeLeafReadout]
  simp only [receiverAction, receiverAlt, hLeaf]

/-- In the two-field singleton sector the localized and prepared
conserved readings agree once the prepared zero mode equals the calibrated
contact. The moments and localized branch finiteness come from the same state. -/
theorem routeB_receiverAction_singleton_eq_of_atZero
    (D : AdaptedInfraredCutoffData) (g κ : ℝ) (c : Fin 3 → Bool → ℂ) (T : State)
    (hκ : 0 < κ) (hMass : incomingMass D g κ T) (j : ℕ)
    (col : Fin 1 → Fin 3) (α : Fin 2 → Bool × Bool) (μ : Slots 2 1 → Plane)
    (hμ : ∑ a, μ a = 0)
    (hZero : receiverAction D (prepared D g j (T j)) col α 0 =
      receiverAction D (receiverContact D g c j) col α 0) :
    receiverAction D (receiverWords D g c j (T j)) col α μ =
      receiverAction D (prepared D g j (T j)) col α μ := by
  have hI := receiverActionMassInputs_of_incomingMass D g κ T hκ hMass
  exact receiverAction_of_contacts (by decide) (by decide) (by decide) D g c j (T j) col α μ hμ
    (hI.1 j 2 1 (by decide) (by decide) (by decide) col)
    (hI.2 j 2 1 (by decide) (by decide) (by decide) col)
    ((routeB_receiverLocalAction_singleton_eq_atZero D _ col α μ).trans
      (hZero.trans (routeB_receiverContactAction_singleton_eq_atZero D g c j col α μ).symm))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
