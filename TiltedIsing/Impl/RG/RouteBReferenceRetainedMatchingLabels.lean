-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMatchingLabels
public import TiltedIsing.Impl.Reference.PlaneLabelDictionary
import all TiltedIsing.Impl.RG.RouteBReferenceRetainedLoop
import TiltedIsing.Impl.Reference.PlaneLeafCollapse
import Mathlib.Tactic

/-! # Line flavours and retained jets of one plane matching -/

public section

open Classical
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- The plane label of each fast slot is given by the flavour of its matched line.
Retained colours are fixed and each slot has its own derivative assignment. -/
@[expose] noncomputable def routeBRetainedMatchingLegs {q f : ℕ} (D : AdaptedInfraredCutoffData)
    (σ : Equiv.Perm (Fin q)) (ω : Fin q → Fin 2) (γ : Fin f → Bool × Bool)
    (δ : Fin q ⊕ (Fin q ⊕ Fin f) → JetMultiIndex) :
    Fin q ⊕ (Fin q ⊕ Fin f) → SelectedPlaneLeg :=
  fun l => match l with
    | .inl i => ((decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (ω (σ.symm i))) = 1),
        true), δ l)
    | .inr (.inl i) => ((decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (ω i)) = 1),
        false), δ l)
    | .inr (.inr i) => (γ i, δ l)

/-- At fixed retained colours, the plane label sum of one matching is the sum over one
flavour per matched line and independent derivatives at all slots. -/
theorem routeB_retainedLegSum_of_match {q f : ℕ} (D : AdaptedInfraredCutoffData)
    (σ : Equiv.Perm (Fin q)) (γ : Fin f → Bool × Bool) :
    let I := Fin q ⊕ (Fin q ⊕ Fin f)
    let P (a : I → SelectedPlaneLeg) :=
      (∀ i, (a (.inl i)).1.2 = true) ∧ (∀ i, (a (.inr (.inl i))).1.2 = false) ∧
        (∀ i, (a (.inr (.inr i))).1 = γ i)
    let M (a : I → SelectedPlaneLeg) :=
      ∀ i, (a (.inl (σ i))).1.1 = (a (.inr (.inl i))).1.1
    ∀ (F : {a // P a} → ℂ), (∀ a, ¬ M a.val → F a = 0) →
      (∑ a, F a) = ∑ x : (Fin q → Fin 2) × (I → JetMultiIndex),
        F ⟨routeBRetainedMatchingLegs D σ x.1 γ x.2, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ := by
  intro I P M F hzero
  let T := {a : {a // P a} // M a.val}
  let E : ((Fin q → Fin 2) × (I → JetMultiIndex)) ≃ T :=
    { toFun := fun x => ⟨⟨routeBRetainedMatchingLegs D σ x.1 γ x.2, fun _ => rfl,
        fun _ => rfl, fun _ => rfl⟩, fun i => by simp [routeBRetainedMatchingLegs]⟩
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
          rcases i with i | i | i <;> rfl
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
            · exact (a.val.property.2.1 i).symm
          · rfl
        · exact Prod.ext (a.val.property.2.2 i).symm rfl }
  calc
    (∑ a, F a) = ∑ a : T, F a.val := by
      calc
        _ = ∑ a ∈ Finset.univ.filter (fun a => M a.val), F a := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro a _ ha
          exact hzero a (fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        _ = _ := by
          simpa only [Finset.subtype_univ] using
            (Finset.sum_subtype_eq_sum_filter (p := fun a => M a.val) (s := Finset.univ) F).symm
    _ = ∑ x, F (E x).val := (E.sum_comp (fun a => F a.val)).symm

/-- On the reversed matching, the colour of each routed lattice label agrees with the
corresponding original plane leg, including the permuted retained labels. -/
theorem routeB_retainedMatchingLegs_eq_routedSlotLabels
    {q f : ℕ} (D : AdaptedInfraredCutoffData) (b w σ : Equiv.Perm (Fin q))
    (p : Equiv.Perm (Fin f)) (ω : Fin q → Fin 2) (α : Fin f → Fin 4)
    (δ : Fin q ⊕ (Fin q ⊕ Fin f) → JetMultiIndex) (l : Fin q ⊕ (Fin q ⊕ Fin f)) :
    let σ' := ((wickRelabel b w).symm σ)⁻¹
    let e := σ.trans b.symm
    let swap := (blockExchange q f).trans (blockPerm b w p)
    planeColourOfLabel D (routedSlotLabels σ' (ω ∘ e.symm) (α ∘ p) (slotEnum q f l)) =
      (routeBRetainedMatchingLegs D σ ω (planeColourOfLabel D ∘ α) δ (swap l)).1 := by
  intro σ' e swap
  rcases l with i | i | i
  · have h : σ'.symm i = b.symm (σ (w i)) := by
      change ((wickRelabel b w).symm σ) i = _
      simpa only [Equiv.symm_apply_apply] using inverseRelabel_line b w σ (w i)
    simp [routedSlotLabels, routeBRetainedMatchingLegs, swap, e, h, planeColourOfLabel_black]
  · simp only [routedSlotLabels, slotEnum_inr_inl, Fin.append_left, Fin.append_right,
      planeColourOfLabel_white, Function.comp_apply, routeBRetainedMatchingLegs, swap,
      Equiv.trans_apply, blockExchange_inr_inl, blockPerm_inl] <;> rfl
  · simp [routedSlotLabels, routeBRetainedMatchingLegs, swap]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
