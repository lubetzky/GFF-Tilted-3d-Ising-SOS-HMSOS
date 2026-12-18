-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredRegularChild

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryRecenter

/-! # Simultaneous recentering of the signed ordinary local change -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem centeredChild_sub_enorm_translate_of_regular {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (U V : Item5InputComponent.Value) (i : Fin (r + 1))
    (z : Fin (q + q + n) → JetLeg × Pt) (t : Pt)
    (hs : U.slope.map Prod.fst = V.slope.map Prod.fst)
    (hreg : ∀ d l x,
      ‖V.regular d l (fun k => x k + t) - U.regular d l (fun k => x k + t)‖ₑ =
        ‖V.regular d l x - U.regular d l x‖ₑ) :
    let z' := fun k => ((z k).1, (z k).2 + t)
    ‖(item5CenteredChild a mask V i z').2 - (item5CenteredChild a mask U i z').2‖ₑ =
      ‖(item5CenteredChild a mask V i z).2 - (item5CenteredChild a mask U i z).2‖ₑ := by
  intro z'
  rcases U with ⟨A, _ | ⟨⟨w, ax⟩, c⟩⟩ <;>
    rcases V with ⟨B, _ | ⟨⟨w', ax'⟩, c'⟩⟩
  · unfold item5CenteredChild
    dsimp only
    split_ifs
    · exact hreg _ _ _
    · rfl
  · cases hs
  · cases hs
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    unfold item5CenteredChild
    dsimp only [Function.comp_apply]
    have hz : Prod.fst ∘ z' = Prod.fst ∘ z := rfl
    rw [hz]
    cases item5OrientedSlope a i (Prod.fst ∘ z) w ax with
    | none => rfl
    | some leaf =>
      change ‖(if mask i _ ∧ (z' ((a.words i).get leaf.moving)).2 =
        (z' ((a.words i).get leaf.fixed)).2 then c' * leaf.amplitude else 0) -
        (if mask i _ ∧ (z' ((a.words i).get leaf.moving)).2 =
          (z' ((a.words i).get leaf.fixed)).2 then c * leaf.amplitude else 0)‖ₑ =
        ‖(if mask i _ ∧ (z ((a.words i).get leaf.moving)).2 =
          (z ((a.words i).get leaf.fixed)).2 then c' * leaf.amplitude else 0) -
        (if mask i _ ∧ (z ((a.words i).get leaf.moving)).2 =
          (z ((a.words i).get leaf.fixed)).2 then c * leaf.amplitude else 0)‖ₑ
      simp only [z', add_left_inj]

private theorem jetKernel_sub_enorm_translate {p : Fin 2 → ℝ × ℝ}
    (A B : JetKernel p) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt) :
    ‖B.value n l (fun k => x k + t) - A.value n l (fun k => x k + t)‖ₑ =
      ‖B.value n l x - A.value n l x‖ₑ := by
  simpa only [JetKernel.add, JetKernel.smul, neg_one_mul, ← sub_eq_add_neg] using
    item5_ordinaryEnorm_translate (B.add (A.smul (-1))) n l x t

/-- An empty selected allocation can recenter its signed local
difference as one coefficient. The translated slope moves the same
field slot on both sides, even when one of its amplitudes vanishes. -/
theorem item5_ordinaryLocalChild_sub_enorm_translate {D : KernelChart} {j r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (H K : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (c : Item5InputComponent) (i : Fin (r + 1))
    (z : Fin (q + q + n) → JetLeg × Pt) (t : Pt) :
    let A := (Item5CenteredState.localState D).component H Γ [] c
    let B := (Item5CenteredState.localState D).component K Γ' [] c
    let z' := fun k => ((z k).1, (z k).2 + t)
    ‖(item5CenteredChild a mask B i z').2 - (item5CenteredChild a mask A i z').2‖ₑ =
      ‖(item5CenteredChild a mask B i z).2 - (item5CenteredChild a mask A i z).2‖ₑ := by
  intro A B z'
  apply centeredChild_sub_enorm_translate_of_regular
  · cases c <;> rfl
  · intro d l x
    cases c with
    | regular =>
      by_cases h : D.loc = .sine ∧ j ≠ 0
      · simpa only [A, B, Item5CenteredState.component, h.1, true_and, and_true, ite_eq_left h.2] using
          jetKernel_sub_enorm_translate
            ((Item5CenteredState.localState D).ordinary.normalize (1 + KernelChart.z H))
            ((Item5CenteredState.localState D).ordinary.normalize (1 + KernelChart.z K)) d l x t
      · simpa only [A, B, Item5CenteredState.component, and_true, h, ite_false,
          Item5CenteredState.prepared, KernelChart.sourceInput] using jetKernel_sub_enorm_translate
            (D.input H ((Item5CenteredState.localState D).ordinaryInput H))
            (D.input K ((Item5CenteredState.localState D).ordinaryInput K)) d l x t
    | mass w =>
      let kg (J : Hist j) := (jetLocalQuadratic D.p w JetMultiIndex.zero
        ((infraredScale D.shell j : ℂ) * (J (Fin.last j)).1.1 w)).normalize (1 + KernelChart.z J)
      exact jetKernel_sub_enorm_translate (kg H) (kg K) d l x t
    | oldSlope w axis => rfl
    | kinetic w axis => rfl
    | quartic =>
      exact jetKernel_sub_enorm_translate (jetLocalQuartic D.p (H (Fin.last j)).1.2.2)
        (jetLocalQuartic D.p (K (Fin.last j)).1.2.2) d l x t

end TiltedIsing.Impl.RG.Packet3
