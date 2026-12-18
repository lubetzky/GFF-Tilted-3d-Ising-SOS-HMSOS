-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.Reference.PositionShellTrim
import TiltedIsing.Impl.Reference.PlaneMassMoments
import TiltedIsing.Impl.Reference.PlaneTrimFinite

/-! # The ordinary representative at a successor -/

public section

open MeasureTheory
open scoped ENNReal BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Where the field divisor is nonzero, preparation can realize the localized
ordinary table while keeping every positive-source word setwise exact. -/
theorem packet9RouteB_exists_localizedOrdinarySuccessor
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (W : SelectedPlaneWords)
    (hz : 1 + nativeStepRatio D g j ≠ 0) :
    ∃ V : SelectedPlaneWords,
      (∀ f m (β : ReceiverLegs f) (col : Fin m → Fin 3), 0 < m →
        V f m β col = W f m β col) ∧
      ∀ f (β : ReceiverLegs f) (col : Fin 0 → Fin 3),
        prepared D g j V f 0 β col = receiverWords D g 0 j W f 0 β col := by
  let Z := 1 + nativeStepRatio D g j
  let V : SelectedPlaneWords := fun f m β col =>
    if m = 0 then Z^(f/2) •
      (receiverWords D g 0 j W f m β col - prepared D g j 0 f m β col)
    else W f m β col
  refine ⟨V, fun f m β col hm => if_neg hm.ne', fun f β col => ?_⟩
  have hAffine : prepared D g j V f 0 β col =
      Z⁻¹^(f/2) • V f 0 β col + prepared D g j 0 f 0 β col := by
    simp only [prepared, Z, Pi.zero_apply, smul_zero, sub_eq_add_neg, zero_add]
  rw [hAffine]
  simp only [V, ite_true]
  rw [smul_smul, ← mul_pow, inv_mul_cancel₀ hz, one_pow, one_smul, sub_add_cancel]

/-- On an ordinary label below grade three, only the prescribed contact
contributes to the localized table. -/
theorem packet9RouteB_receiverWords_ordinary_eq_contact_of_grade
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j f : ℕ) (W : SelectedPlaneWords)
    (he : Even f) (hf : 0 < f) (β : ReceiverLegs f) (col : Fin 0 → Fin 3)
    (hgrade : f/2 + ordinaryJetOrder (selectedPlaneDirections ∘ β) < 3) :
    receiverWords D g 0 j W f 0 β col = receiverContact D g 0 j f 0 β col := by
  classical
  unfold receiverWords
  rw [dite_eq_left (show Even f ∧ 0 < f ∧ 0 ≤ 2 from ⟨he, hf, by decide⟩)]
  rw [Finset.sum_eq_zero, zero_add]
  intro i _
  have hi := (receiverTrim he hf (by decide) i.val.1).irrelevant i.val.2
  rw [← receiverLabel_order, i.property] at hi
  omega

/-- Above quartic degree the ordinary Taylor polynomial and the prescribed
contact are both zero. The receiver therefore preserves the ordinary action
in these degrees whenever the raw prepared rows have finite spatial mass. -/
theorem packet9RouteB_receiverAction_ordinary_of_high_degree
    (D : AdaptedInfraredCutoffData) (g κ r : ℝ) (j f : ℕ) (W : SelectedPlaneWords)
    (he : Even f) (hf : 5 ≤ f) (hκ : 0 ≤ κ) (hr : 0 < r)
    (col : Fin 0 → Fin 3) (α : Fin f → Bool × Bool) (p : Slots f 0 → Plane)
    (hp : ∑ a, p a = 0)
    (hMass : ∀ β : ReceiverLegs f,
      ∫⁻ x, referencePlanar_steinerWeight κ (fun l : Slots f 0 => r • x l)
        ∂(prepared D g j W f 0 β col).variation < ⊤) :
    receiverAction D (receiverWords D g 0 j W) col α p =
      receiverAction D (prepared D g j W) col α p := by
  have hf' : 0 < f := by omega
  letI : Nonempty (Slots f 0) := ⟨.inl ⟨0, hf'⟩⟩
  have hU (β : ReceiverLegs f) :
      IsFiniteMeasure (prepared D g j W f 0 β col).variation ∧
      ∀ a b, Integrable (fun x : Pos f 0 => ‖x a - x b‖ ^ 2)
        (prepared D g j W f 0 β col).variation :=
    ⟨⟨variation_univ_lt_top_of_scaledSteinerMass κ r hκ _ (hMass β)⟩,
      fun a b => integrable_pair_sq_of_scaledSteinerMass κ r hκ hr _ (hMass β) a b⟩
  refine receiverAction_of_contacts he hf' (by decide) D g 0 j W col α p hp hU ?_ ?_
  · intro i
    letI := (hU i.1).1
    exact planeTrim_measure_isFinite (receiverTrim he hf' (by decide) i.1)
      (prepared D g j W f 0 i.1 col) (hU i.1).2 i.2
  · obtain ⟨k, hk⟩ : ∃ k, f = k + 5 := ⟨f - 5, by omega⟩
    subst f
    simp [receiverLocalAction, receiverAction, receiverAlt, receiverLocal, planeTrimLocal,
      receiverContact, receiverLeaf, planeLeafSymbolTerm, planeLeafReadout]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
