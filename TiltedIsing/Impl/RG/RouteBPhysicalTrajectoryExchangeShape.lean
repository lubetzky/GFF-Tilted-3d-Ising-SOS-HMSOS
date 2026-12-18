-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryLegExchange

/-! # The charge exchange of a selected shape with retained legs

Flipping the second chirality bit of every leg and exchanging the black and white cut slots maps a
shape with retained legs `out` to a shape with retained legs `routeBFlipOut out`. The map is an
involution, preserves the allocation datum and the vanishing of all jets, and identifies the
occurrence family of the image with the exchanged occurrence family. -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- Flip the second chirality bit of a leg. -/
@[expose] def routeBFlipLeg (a : SelectedPlaneLeg) : SelectedPlaneLeg := ((a.1.1, !a.1.2), a.2)

theorem routeBFlipLeg_flipLeg (a : SelectedPlaneLeg) : routeBFlipLeg (routeBFlipLeg a) = a := by
  simp [routeBFlipLeg]

/-- The charge exchange of a shape: legs flipped, black and white cut slots exchanged. -/
@[expose] noncomputable def SelectedPlaneShape.exchange
    {t m : ℕ} {out : Fin t → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) out)
    (out' : Fin t → SelectedPlaneLeg) (hout : ∀ k, routeBFlipLeg (out k) = out' k) :
    SelectedPlaneShape (m := m) out' where
  r := s.r
  fields := s.fields
  fields_even := s.fields_even
  fields_positive := s.fields_positive
  sources := s.sources
  legs v l := routeBFlipLeg (s.legs v l)
  q := s.q
  pick := exchangedPick s.pick
  sourceSlots := s.sourceSlots
  sourceSlots_ordered := s.sourceSlots_ordered
  black k := by
    have h : (s.legs (s.pick (.inr (.inl k))).1 (s.pick (.inr (.inl k))).2).1.2 = false := s.white k
    change (!(s.legs (exchangedPick s.pick (.inl k)).1 (exchangedPick s.pick (.inl k)).2).1.2) = true
    rw [exchangedPick_inl, h]
    rfl
  white k := by
    have h : (s.legs (s.pick (.inl k)).1 (s.pick (.inl k)).2).1.2 = true := s.black k
    change (!(s.legs (exchangedPick s.pick (.inr (.inl k))).1
      (exchangedPick s.pick (.inr (.inl k))).2).1.2) = false
    rw [exchangedPick_inr_inl, h]
    rfl
  black_ordered := by
    have h := s.white_ordered
    simpa only [exchangedPick_inl] using h
  white_ordered := by
    have h := s.black_ordered
    simpa only [exchangedPick_inr_inl] using h
  output k := by
    have h : s.legs (s.pick (.inr (.inr k))).1 (s.pick (.inr (.inr k))).2 = out k := s.output k
    change routeBFlipLeg (s.legs (exchangedPick s.pick (.inr (.inr k))).1
      (exchangedPick s.pick (.inr (.inr k))).2) = out' k
    rw [exchangedPick_inr_inr, h, hout k]

theorem SelectedPlaneShape.exchange_exchange
    {t m : ℕ} {out : Fin t → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) out)
    (out' : Fin t → SelectedPlaneLeg) (hout : ∀ k, routeBFlipLeg (out k) = out' k)
    (hout' : ∀ k, routeBFlipLeg (out' k) = out k) :
    (s.exchange out' hout).exchange out hout' = s := by
  rcases s with ⟨r, f, hf₀, hp, src, legs, q, pick, sl, hs, hb, hw, hbo, hwo, ho⟩
  have hl : (fun v l => routeBFlipLeg (routeBFlipLeg (legs v l))) = legs :=
    funext fun v => funext fun l => routeBFlipLeg_flipLeg _
  have hP : exchangedPick (exchangedPick pick) = pick := by
    apply Equiv.ext
    rintro (i | i | i) <;> simp
  simp only [SelectedPlaneShape.exchange, hl, hP]

/-- The allocation datum is unchanged by the exchange. -/
theorem SelectedPlaneShape.exchange_key
    {t m : ℕ} {out : Fin t → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) out)
    (out' : Fin t → SelectedPlaneLeg) (hout : ∀ k, routeBFlipLeg (out k) = out' k) :
    routeBShapeKeyOf (s.exchange out' hout) = routeBShapeKeyOf s := rfl

theorem SelectedPlaneShape.exchange_legs_jets
    {t m : ℕ} {out : Fin t → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) out)
    (out' : Fin t → SelectedPlaneLeg) (hout : ∀ k, routeBFlipLeg (out k) = out' k)
    (v : Fin (s.r+1)) (l : Fin (s.fields v)) :
    ((s.exchange out' hout).legs v l).2 = (s.legs v l).2 := rfl

/-- The exchange as an equivalence of the shapes with `out` and with `out'`. -/
@[expose] noncomputable def routeBExchangeEquiv {t m : ℕ} (out out' : Fin t → SelectedPlaneLeg)
    (hout : ∀ k, routeBFlipLeg (out k) = out' k) (hout' : ∀ k, routeBFlipLeg (out' k) = out k) :
    SelectedPlaneShape (m := m) out ≃ SelectedPlaneShape (m := m) out' where
  toFun s := s.exchange out' hout
  invFun s := s.exchange out hout'
  left_inv s := s.exchange_exchange out' hout hout'
  right_inv s := s.exchange_exchange out hout' hout

/-- The occurrence family of the exchanged shape is the exchanged occurrence family. -/
theorem SelectedPlaneShape.exchange_family
    {t m : ℕ} {out : Fin t → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) out)
    (out' : Fin t → SelectedPlaneLeg) (hout : ∀ k, routeBFlipLeg (out k) = out' k) :
    selectedPlaneOccurrenceFamily (s.exchange out' hout) =
      exchangedFamily (selectedPlaneOccurrenceFamily s) := by
  classical
  let e := (slotEnum s.q t).symm.trans (s.pick.trans (jetKernelOneStepInputEnum s.fields))
  let e' := (slotEnum s.q t).symm.trans
    ((exchangedPick s.pick).trans (jetKernelOneStepInputEnum s.fields))
  have hEnum : (slotExchange s.q t).trans e = e' := by
    apply Equiv.ext
    intro i
    obtain ⟨k, rfl⟩ := (slotEnum s.q t).surjective i
    simp only [e, e', Equiv.trans_apply, slotExchange_slotEnum, Equiv.symm_apply_apply]
    rfl
  change firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily s.fields) e' =
    firstTreeOccurrenceRelabel
      (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily s.fields) e) (slotExchange s.q t)
  rw [← hEnum]
  apply GaussianOccurrenceFamily.ext_words_owner
  · funext i
    change ((jetKernelOneStepInputFamily s.fields).words i).map ((slotExchange s.q t).trans e).symm =
      (((jetKernelOneStepInputFamily s.fields).words i).map e.symm).map (slotExchange s.q t).symm
    rw [List.map_map]
    rfl
  · rfl

theorem SelectedPlaneShape.exchange_wickSign
    {t m : ℕ} {out : Fin t → SelectedPlaneLeg} (s : SelectedPlaneShape (m := m) out)
    (out' : Fin t → SelectedPlaneLeg) (hout : ∀ k, routeBFlipLeg (out k) = out' k) :
    (selectedPlaneOccurrenceFamily (s.exchange out' hout)).wickSign =
      (-1) ^ s.q * (selectedPlaneOccurrenceFamily s).wickSign := by
  rw [s.exchange_family out' hout]
  exact exchangedFamily_wickSign _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
