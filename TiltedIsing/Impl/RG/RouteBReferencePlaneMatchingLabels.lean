-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMatchingMask
public import TiltedIsing.Impl.Reference.PlaneFourierReadout

/-! # The plane matching sum in sampled line labels -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- At a fixed scalar cut, the actual routed plane term selects one
flavour per matched line. The sum still contains all independent jets
and evaluates each incoming plane word in original field order. -/
theorem planeVacuumMatching_sumLabels
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {m : ℕ}
    (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (b w σ : Equiv.Perm (Fin s.q)) (root : Fin (s.r+1))
    (U : SelectedPlaneWords) (col : Fin m → Fin 3) (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane) :
    let A := relabelledFamily (selectedPlaneOccurrenceFamily s) b w (Equiv.refl _)
    let pick := relabelPick s.pick b w (Equiv.refl _)
    let I := Fin s.q ⊕ (Fin s.q ⊕ Fin 0)
    let J := Σ v, Fin (s.fields v)
    let L := {legs : ∀ v, Fin (s.fields v) → SelectedPlaneLeg //
      ∀ v k, (legs v k).1.2 = (s.legs v k).1.2}
    let readLeg (legs : ∀ v, Fin (s.fields v) → SelectedPlaneLeg) (i : I) :=
      legs (pick i).1 (pick i).2
    let term (legs : ∀ v, Fin (s.fields v) → SelectedPlaneLeg) :=
      planeRoutedReadoutTerm D g j A pick root
        (fun i => (readLeg legs (.inl i)).1.1) (fun i => (readLeg legs (.inr (.inl i))).1.1)
        (fun v k => selectedPlaneDirections (legs v k)) s.sourceSlots
        (fun v => U (s.fields v) (s.sources v) (legs v) (fun l => col (s.sourceSlots.symm ⟨v,l⟩))) κ σ
    (∑ legs : L, term legs.val) =
      ∑ ω : Fin s.q → Fin 2, ∑ δ : J → JetMultiIndex,
        term (fun v k => vacuumMatchingLegs D σ ω (δ ∘ pick) (pick.symm ⟨v,k⟩)) := by
  classical
  intro A pick I J L readLeg term
  let P (a : I → SelectedPlaneLeg) :=
    (∀ i, (a (.inl i)).1.2 = true) ∧ (∀ i, (a (.inr (.inl i))).1.2 = false)
  have hb (i : Fin s.q) : (readLeg s.legs (.inl i)).1.2 = true := by
    simpa only [readLeg, pick, relabelPick_inl] using s.black (b i)
  have hw (i : Fin s.q) : (readLeg s.legs (.inr (.inl i))).1.2 = false := by
    simpa only [readLeg, pick, relabelPick_inr_inl] using s.white (w i)
  let E : L ≃ {a // P a} := {
    toFun := fun a => ⟨readLeg a.val, fun i => (a.property _ _).trans (hb i),
      fun i => (a.property _ _).trans (hw i)⟩
    invFun := fun a => ⟨fun v k => a.val (pick.symm ⟨v,k⟩), fun v k => by
      obtain ⟨i, hi⟩ := pick.surjective ⟨v,k⟩
      have hBit := congrArg (fun l : J => (s.legs l.1 l.2).1.2) hi
      change (a.val (pick.symm ⟨v,k⟩)).1.2 = (s.legs v k).1.2
      rw [← hi, Equiv.symm_apply_apply, ← hBit]
      rcases i with i | i | i
      · exact (a.property.1 i).trans (hb i).symm
      · exact (a.property.2 i).trans (hw i).symm
      · exact i.elim0⟩
    left_inv := by
      intro a
      apply Subtype.ext
      funext v k
      change readLeg a.val (pick.symm ⟨v,k⟩) = a.val v k
      exact congrArg (fun l : J => a.val l.1 l.2) (pick.apply_symm_apply ⟨v,k⟩)
    right_inv := by
      intro a
      apply Subtype.ext
      funext i
      change a.val (pick.symm (pick i)) = a.val i
      rw [Equiv.symm_apply_apply] }
  let F (a : {a // P a}) := term (E.symm a).val
  have hF (a : {a // P a}) (h : ¬ ∀ i, (a.val (.inl (σ i))).1.1 = (a.val (.inr (.inl i))).1.1) :
      F a = 0 := by
    have hAt : readLeg (E.symm a).val = a.val := congrArg Subtype.val (E.apply_symm_apply a)
    unfold F term planeRoutedReadoutTerm
    simp only [hAt]
    split <;> simp [h]
  refine (E.symm.sum_comp (fun legs => term legs.val)).symm.trans ?_
  change (∑ a, F a) = _
  rw [vacuumLegSum_of_match D σ F hF, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ω _
  let Ejet := Equiv.arrowCongr pick.symm (Equiv.refl JetMultiIndex)
  exact (Ejet.sum_comp (fun δ => term
    (fun v k => vacuumMatchingLegs D σ ω δ (pick.symm ⟨v,k⟩)))).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
