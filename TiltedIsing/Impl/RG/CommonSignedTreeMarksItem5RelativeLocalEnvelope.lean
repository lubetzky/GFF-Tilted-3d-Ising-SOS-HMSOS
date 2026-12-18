-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SplitPlacedChild
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeFactors
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedChildCover

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchInheritedSourceEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchSiblingMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeFactors

/-! # The running prescribed local on the relative source carrier -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- A running source local has one site and an ordered bilinear label.
The envelope includes the three edge directions and sums every retained
leg word. The bound also applies when the entrywise cap is zero. -/
theorem item5_relativeSingletonLocal_env_of_activity
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (κ b s C : ℝ)
    (hΓ : ∀ e v w, ‖Γ e v w‖ ≤ C) :
    Env (fun u (r : Item5RelativeSourceSlot 0) =>
      item5PlacedSingletonLocal r.2.2 Γ κ b s u r.2.1)
      ((Fintype.card (Fin 2 → JetLeg) : ENNReal) * (3 * ENNReal.ofReal (b ^ 2 / 2 * C))) := by
  choose B hB hcap using
    (fun l : Fin 2 → JetLeg => item5PlacedSingletonLocal_env_of_activity l Γ κ b s C hΓ)
  let A : (n : ℕ) → (Item5SourcePlacement (n + 2) 0 0 × (Fin (n + 2) → JetLeg)) → ENNReal
    | 0 => fun r => B r.2 r.1
    | _ + 1 => fun _ => 0
  have hA (u : Pt) (r : Item5RelativeSourceSlot 0) :
      item5PlacedSingletonLocal r.2.2 Γ κ b s u r.2.1 ≤ A r.1 r.2 := by
    rcases r with ⟨n, p, l⟩
    cases n with
    | zero =>
      exact hB l u p
    | succ n =>
      simp [A, item5PlacedSingletonLocal, sourceLocal, liftBilinear, sourceRGRawSector]
  refine ⟨fun r => A r.1 r.2, hA, ?_⟩
  rw [ENNReal.tsum_sigma']
  let R (n : ℕ) := ∑' r, A n r
  change (∑' n, R n) ≤ _
  rw [tsum_eq_single 0 (fun n hn => by
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => simp [R, A])]
  change (∑' r : Item5SourcePlacement 2 0 0 × (Fin 2 → JetLeg), B r.2 r.1) ≤ _
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm, tsum_fintype]
  exact (Finset.sum_le_sum (fun l _ => hcap l)).trans_eq (by simp [nsmul_eq_mul])

/-- The actual prepared positive local is dominated by the singleton
envelope. Above singleton order the prepared positive local vanishes,
including at the initial shell. -/
theorem item5_relativePreparedLocal_env_of_activity {D : KernelChart} {j : ℕ}
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (m : ℕ)
    (κ b s C : ℝ) (hΓ : ∀ e v w, ‖Γ e v w‖ ≤ C) :
    Env (fun u (r : Item5RelativeSourceSlot m) =>
      let p := r.atAnchor u
      r.weight κ b s s u *
        ‖(Item5CenteredState.localState D).prepared H Γ p.word p.degree p.legs p.positions‖ₑ)
      (if m = 0 then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
        (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0) := by
  cases m with
  | zero =>
    rw [ite_eq_left rfl]
    apply (item5_relativeSingletonLocal_env_of_activity Γ κ b s C hΓ).of_le _ le_rfl
    intro u r
    let p := item5TranslateSourcePlacement (r.1 + 2) 0 0 u r.2.1
    have he : (r.atAnchor u).word = [p.2.val 0] := by
      change List.ofFn p.2.val = _
      simp only [List.ofFn_succ, List.ofFn_zero]
    dsimp only
    rw [he, Item5CenteredState.prepared_singleton_localState]
    by_cases h : j = 0
    · simp only [h, ite_true, enorm_zero, mul_zero]
      exact zero_le
    · simp only [h, ite_false]
      exact le_rfl
  | succ m =>
    refine ⟨fun _ => 0, ?_, by simp⟩
    intro u r
    let p := item5TranslateSourcePlacement (r.1 + 2) (m + 1) 0 u r.2.1
    have he : (r.atAnchor u).word =
        p.2.val 0 :: p.2.val 1 :: List.ofFn (p.2.val ∘ Fin.succ ∘ Fin.succ) := by
      change List.ofFn p.2.val = _
      simp only [List.ofFn_succ]
      rfl
    dsimp only
    rw [he]
    simp [Item5CenteredState.prepared, Item5CenteredState.localState,
      KernelChart.sourceInput, sourceRGRawNormalize, sourceRGRawAdd]

/-- The genuine local request of a positively allocated regular child
has the same relative envelope at every rooted placement. It has no
ordinary endpoint tag, so a restriction that rejects the empty tag
list makes the request vanish on every cutoff. -/
theorem item5_rootedBranch_positiveLocal_envelope_of_activity
    {D : KernelChart} {r q n m o d j : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1))
    (ho : (item5AllocationSlots owner i).length = o + 1) (hn : (a.words i).length = d + 2)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (κ b s C : ℝ) (hΓ : ∀ e v w, ‖Γ e v w‖ ≤ C) :
    let cap := if o = 0 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
      (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0
    ∃ B : Item5ChildAllocation (L := JetLeg) a pivot owner i → ENNReal,
      (∑' v, B v) ≤ cap ∧
      ∀ (u : Pt) (z : (k : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner k)
        (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}),
        let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
        let S := item5RootedBranchChildRequest a pivot owner u z x i
        let V := item5BranchChildSourceSlot a pivot owner i ho hn (z i)
        let v := item5BranchChildSourceAnchor owner i ho (z i).2 (item5BranchAbsolutePivot u z x i)
        let L := (Item5CenteredState.localState D).childPart H Γ S.word .regular a mask i p.1 (.inr ())
        V.weight κ b s s v * (Item5AddressFamily.single L).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ keep) ≤ B (z i) := by
  intro cap
  let slot := item5BranchChildSourceSlot a pivot owner i ho hn
  obtain ⟨B, hB, hsum⟩ := item5_relativePreparedLocal_env_of_activity (D := D) H Γ o κ b s C hΓ
  refine ⟨fun y => if keep [] then B (slot y) else 0, ?_, ?_⟩
  · by_cases hk : keep []
    · simp only [hk, ite_true, cap, and_true]
      exact (ENNReal.tsum_comp_le_tsum_of_injective
        (item5BranchChildSourceSlot_injective a pivot owner i ho hn) B).trans hsum
    · simp [hk, cap]
  · intro u z x p S V v L
    have hS : S = V.atAnchor v :=
      (item5PinnedBranchEquiv_symm_childSlot a pivot owner u z x i).symm.trans
        (item5PinnedBranchEquiv_symm_inheritedSourceSlot a pivot owner i ho hn u z x)
    let Z := (Item5CenteredState.localState D).prepared H Γ S.word S.degree S.legs S.positions
    have hlocal : L = if mask i S.legs then Z else 0 := by
      have hne : S.word ≠ [] := by
        intro hz
        have hlen : (V.atAnchor v).word.length = o + 1 := List.length_ofFn
        rw [← hS, hz] at hlen
        exact Nat.succ_ne_zero o hlen.symm
      let Q := item5PinnedBranchChildRequest a owner p i
      have hQ : Q = S := item5PinnedBranchEquiv_symm_childSlot a pivot owner u z x i
      change (Item5CenteredState.localState D).childPart H Γ S.word .regular a mask i p.1
        (.inr ()) = _
      simp only [Item5CenteredState.childPart, Item5CenteredState.component, hne, and_false,
        ite_false, item5CenteredChild]
      have hindices {Q S : Item5RemainderSlot} (he : Q = S) :
          HEq Q.legs S.legs ∧ HEq Q.positions S.positions := by
        subst S
        exact ⟨HEq.rfl, HEq.rfl⟩
      have hlegs : Q.legs = S.legs := eq_of_heq (hindices hQ).1
      have hpos : Q.positions = S.positions := eq_of_heq (hindices hQ).2
      change (if mask i Q.legs then (Item5CenteredState.localState D).prepared H Γ S.word
        (a.words i).length Q.legs Q.positions else 0) =
        (if mask i S.legs then (Item5CenteredState.localState D).prepared H Γ S.word
          (a.words i).length S.legs S.positions else 0)
      rw [hlegs, hpos]
    have hweight : (Item5AddressFamily.single L).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep) = if keep [] then ‖L‖ₑ else 0 :=
      Item5CenteredAddress.cutoffMass_localRequest_eq (D := D)
        (fun _ => .single 0) (fun _ => .single 0) (fun _ => .single 0) none L F τ keep
    rw [hweight]
    by_cases hk : keep []
    · simp only [hk, ite_true]
      have hL : ‖L‖ₑ ≤ ‖Z‖ₑ := by rw [hlocal]; split_ifs <;> simp
      refine (mul_le_mul_right hL _).trans ?_
      have hZ : Z = (Item5CenteredState.localState D).prepared H Γ (V.atAnchor v).word
          (V.atAnchor v).degree (V.atAnchor v).legs (V.atAnchor v).positions :=
        congrArg (fun p : Item5RemainderSlot =>
          (Item5CenteredState.localState D).prepared H Γ p.word p.degree p.legs p.positions) hS
      exact (congrArg (fun c : ℂ => V.weight κ b s s v * ‖c‖ₑ) hZ).le.trans (hB v V)
    · simp [hk]

end TiltedIsing.Impl.RG.Packet3
