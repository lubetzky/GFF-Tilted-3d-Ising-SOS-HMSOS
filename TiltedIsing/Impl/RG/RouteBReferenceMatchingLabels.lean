-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFixedVacuumCut
public import TiltedIsing.Impl.RG.RouteBReferenceVacuumJetLabels
import all TiltedIsing.Impl.RG.RouteBReferenceVacuumJetLabels
import TiltedIsing.Impl.Reference.PlaneLeafCollapse

/-! # The line flavours and local jets of a scalar Wick matching -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- A white slot reads its own line flavour and a black slot reads the
flavour of the unique line matched to it. The derivative index of every
original slot remains independent. -/
@[expose] noncomputable def vacuumMatchingLegs {q : ℕ} (D : AdaptedInfraredCutoffData)
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (α : Fin q ⊕ (Fin q ⊕ Fin 0) → JetMultiIndex) :
    Fin q ⊕ (Fin q ⊕ Fin 0) → SelectedPlaneLeg :=
  fun l => match l with
    | .inl i => ((decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (w (σ.symm i))) = 1),
        true), α l)
    | .inr (.inl i) => ((decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (w i)) = 1),
        false), α l)
    | .inr (.inr i) => i.elim0

/-- After dropping unmatched chirality rows of a scalar cut, the finite
sum is indexed by one flavour per Wick line and one jet per field slot. -/
theorem vacuumLegSum_of_match {q : ℕ} (D : AdaptedInfraredCutoffData)
    (σ : Equiv.Perm (Fin q)) :
    let I := Fin q ⊕ (Fin q ⊕ Fin 0)
    let P (a : I → SelectedPlaneLeg) :=
      (∀ i, (a (.inl i)).1.2 = true) ∧ (∀ i, (a (.inr (.inl i))).1.2 = false)
    let M (a : I → SelectedPlaneLeg) :=
      ∀ i, (a (.inl (σ i))).1.1 = (a (.inr (.inl i))).1.1
    ∀ (F : {a // P a} → ℂ), (∀ a, ¬ M a.val → F a = 0) →
      (∑ a, F a) =
        ∑ x : (Fin q → Fin 2) × (I → JetMultiIndex),
          F ⟨vacuumMatchingLegs D σ x.1 x.2, fun _ => rfl, fun _ => rfl⟩ := by
  classical
  intro I P M F hzero
  let T := {a : {a // P a} // M a.val}
  let E : ((Fin q → Fin 2) × (I → JetMultiIndex)) ≃ T := {
    toFun := fun x => ⟨⟨vacuumMatchingLegs D σ x.1 x.2, fun _ => rfl, fun _ => rfl⟩,
      fun i => by simp [vacuumMatchingLegs]⟩
    invFun := fun a =>
      (fun i => flavourOfChirality D ((a.val.val (.inr (.inl i))).1.1),
       fun i => (a.val.val i).2)
    left_inv := by
      intro x
      apply Prod.ext
      · funext i
        apply flavour_eq_of_chirality D
        exact decide_chirality_flavourOfChirality D _
      · funext i
        rcases i with i | i | i
        · rfl
        · rfl
        · exact i.elim0
    right_inv := by
      intro a
      apply Subtype.ext
      apply Subtype.ext
      funext i
      rcases i with i | i | i
      · apply Prod.ext
        · apply Prod.ext
          · change decide (packet7C3Chirality (referenceLatticeOrientedFlavor D
                (flavourOfChirality D (a.val.val (.inr (.inl (σ.symm i)))).1.1)) = 1) = _
            rw [decide_chirality_flavourOfChirality]
            simpa only [Equiv.apply_symm_apply] using (a.property (σ.symm i)).symm
          · exact (a.val.property.1 i).symm
        · rfl
      · apply Prod.ext
        · apply Prod.ext
          · exact decide_chirality_flavourOfChirality D _
          · exact (a.val.property.2 i).symm
        · rfl
      · exact i.elim0 }
  calc
    (∑ a, F a) = ∑ a : T, F a.val := by
      calc
        _ = ∑ a ∈ Finset.univ.filter (fun a => M a.val), F a := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro a _ ha
          exact hzero a (fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        _ = _ := by
          simpa only [Finset.subtype_univ] using (Finset.sum_subtype_eq_sum_filter (p := fun a => M a.val) (s := Finset.univ) F).symm
    _ = ∑ x, F (E x).val := (E.sum_comp (fun a => F a.val)).symm

/-- At the fixed cut, the sampled and plane matching label dictionaries
carry the same chirality and jet in every fast slot. -/
theorem vacuumMatchingLegs_eq_routedSlotLabels {q : ℕ} (D : AdaptedInfraredCutoffData)
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (α : Fin q ⊕ (Fin q ⊕ Fin 0) → JetMultiIndex) (l : Fin q ⊕ (Fin q ⊕ Fin 0)) :
    vacuumMatchingLegs D σ w α l =
      routeBVacuumJetLegEquiv D
        (routedSlotLabels σ w (Fin.elim0 : Fin 0 → Fin 4) (slotEnum q 0 l), α l) := by
  rcases l with i | i | i
  · simp only [routedSlotLabels, slotEnum_inl, Fin.append_left]
    change ((_, true), α _) = (((planeColourOfLabel D (jetBlackLabel (w (σ.symm i)))).1,
      Equiv.swap true false (planeColourOfLabel D (jetBlackLabel (w (σ.symm i)))).2), α _)
    rw [planeColourOfLabel_black]
    simp
  · simp only [routedSlotLabels, slotEnum_inr_inl, Fin.append_left, Fin.append_right]
    change ((_, false), α _) = (((planeColourOfLabel D (jetWhiteLabel (w i))).1,
      Equiv.swap true false (planeColourOfLabel D (jetWhiteLabel (w i))).2), α _)
    rw [planeColourOfLabel_white]
    simp
  · exact i.elim0

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
