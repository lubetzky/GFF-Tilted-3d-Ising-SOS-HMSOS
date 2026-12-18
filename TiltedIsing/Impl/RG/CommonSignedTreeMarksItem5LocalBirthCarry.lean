-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RatioBirthCarry

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RelativeLocalEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeFactors
import Mathlib.Tactic

/-! # The running local birth in the positive identity carry -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Classical

private theorem Item5CenteredState.prepared_localState_sub_positive
    {D : KernelChart} {j : ℕ} (H K : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (s : Item5RemainderSlot)
    (hs : s.word ≠ []) :
    let L := localState D
    L.prepared K Γ' s.word s.degree s.legs s.positions -
      L.prepared H Γ s.word s.degree s.legs s.positions =
      L.prepared H (fun e v w => Γ' e v w - Γ e v w) s.word s.degree s.legs s.positions := by
  rcases s with ⟨_ | ⟨e, _ | ⟨f, fs⟩⟩, n, a, x⟩
  · exact (hs rfl).elim
  · simp only [prepared_singleton_localState]
    by_cases hj : j = 0
    · simp only [hj, ite_true, sub_self]
    · simp only [hj, ite_false, item5_sourceLocal_sub]
  · simp [prepared, localState, KernelChart.sourceInput, sourceRGRawNormalize, sourceRGRawAdd]

/-- The original local birth in the carry contributes only at singleton
order. The outgoing engineering and jet weights fit inside the incoming
ones on this positive carrier. The local birth has no untouched ordinary
endpoint, so every restriction requiring one has zero mass. -/
theorem Item5PrimitivePrefix.localCarry_env_of_activity
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j m : ℕ) (F : Item5Cutoff)
    (τ : ℝ) (keep : List (Option ℕ) → Prop) {κ b C : ℝ} (hb : 0 ≤ b)
    (hΓ : ∀ e v w, ‖Y.source j e v w - X.source j e v w‖ ≤ C) :
    let s := infraredScale D.shell j
    let H : Hist j := fun i => X.history i.val
    let K : Hist j := fun i => Y.history i.val
    Env (fun u (r : Item5RelativeSourceSlot m) =>
      let p := r.atAnchor u
      let A := Item5CarryMark.addressFamily (D := D) H K (X.source j) (Y.source j) p
        (X.addressRemainder j) (X.addressRemainderChange Y j)
      Item5RemainderSlot.trimOccurrenceMass A F (Item5AddressFamily.allSegmentsWeight D τ keep)
        (r.weight κ b s (s / 2) u) ⟨.inr (.inr ()), ()⟩)
      (if m = 0 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
        (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0) := by
  intro s H K
  let Γ (e : CoefficientRgEdge) (v w : Fin 2) := Y.source j e v w - X.source j e v w
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have he (u : Pt) (r : Item5RelativeSourceSlot m) :
      let p := r.atAnchor u
      let A := Item5CarryMark.addressFamily (D := D) H K (X.source j) (Y.source j) p
        (X.addressRemainder j) (X.addressRemainderChange Y j)
      Item5RemainderSlot.trimOccurrenceMass A F (Item5AddressFamily.allSegmentsWeight D τ keep)
          (r.weight κ b s (s / 2) u) ⟨.inr (.inr ()), ()⟩ =
        r.weight κ b s (s / 2) u *
          (‖(Item5CenteredState.localState D).prepared H Γ p.word p.degree p.legs p.positions‖ₑ *
            (if keep [] then 1 else 0)) := by
    intro p A
    have hp : p.word ≠ [] := by
      intro h
      have hlen : p.word.length = m + 1 := List.length_ofFn
      rw [h] at hlen
      exact Nat.succ_ne_zero m hlen.symm
    have hloc := Item5CenteredState.prepared_localState_sub_positive (D := D) H K
      (X.source j) (Y.source j) p hp
    have hw : Item5AddressFamily.allSegmentsWeight D τ keep [] [] [] = if keep [] then 1 else 0 := by
      by_cases h : keep [] <;> simp [Item5AddressFamily.allSegmentsWeight, h]
    let L := Item5CenteredState.localState D
    let z := L.prepared K (Y.source j) p.word p.degree p.legs p.positions -
      L.prepared H (X.source j) p.word p.degree p.legs p.positions
    let a : A.Ix := ⟨.inr (.inr ()), ()⟩
    change Item5RemainderSlot.trimOccurrenceMass A F _ _ a = _
    have hmem : a ∈ A.select F := by
      have hv : () ∈ (Item5AddressFamily.single z).select F := Finset.mem_univ ()
      have hk := Finset.mem_univ (Sum.inr (Sum.inr ()) : Item5CarryMark p)
      exact Finset.mem_sigma.mpr ⟨hk, hv⟩
    have hcoef : A.coefficient a = L.prepared H Γ p.word p.degree p.legs p.positions :=
      show z = _ from hloc
    have htags : Item5AddressFamily.allSegmentsWeight D τ keep (A.ordinaryEndpoints a)
        (A.wickLinks a) (A.endpointLinks a) = Item5AddressFamily.allSegmentsWeight D τ keep [] [] [] :=
      rfl
    unfold Item5RemainderSlot.trimOccurrenceMass
    rw [ite_eq_left hmem, hcoef, htags, hw]
  by_cases hkeep : keep []
  · have h := item5_relativePreparedLocal_env_of_activity (D := D) H Γ m κ b s C hΓ
    have hcap : (if m = 0 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
        (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0) =
        (if m = 0 then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
        (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0) := by simp only [hkeep, and_true]
    rw [hcap]
    refine h.of_le (fun u r => ?_) le_rfl
    rw [he]
    simp only [hkeep, ite_true, mul_one]
    apply mul_le_mul_left
    have hd : (0 : ℝ) ≤ -engineeringDimension (r.1 + 2) (m + 1) + (jetWordOrder r.2.2 : ℝ) := by
      unfold engineeringDimension
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) r.1, Nat.cast_nonneg (α := ℝ) m,
        Nat.cast_nonneg (α := ℝ) (jetWordOrder r.2.2)]
    simpa only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] using
      r.weight_halve_le_of_le_exponent u κ b s 0 hb hs hd
  · refine ⟨fun _ => 0, fun u r => ?_, by simp⟩
    have h := he u r
    simp only [hkeep, ite_false, mul_zero] at h
    exact h.le

end TiltedIsing.Impl.RG.Packet3
