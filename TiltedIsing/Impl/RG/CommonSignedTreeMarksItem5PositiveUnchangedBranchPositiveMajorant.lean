-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchPositiveEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveLabelSlices
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchEmptyRequest

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestSibling
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryProjectedMass

/-! # Close the sourced child slices against their actual predecessor envelopes -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

open Item5ChildRequest
open Item5RemainderSlot (trimOccurrenceMass)
open Item5BranchPlacementLabel (rootedChildSlot rootedSiblingLocal rootedSiblingFactor placement_fields)

/-- A failed complete color mask kills both requests of a positively
allocated regular child, on the original cutoff. -/
theorem rootedRequestMass_positive_eq_zero_of_mask
    {D : KernelChart} {r m o : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2))
    (ho : (item5AllocationSlots owner i).length = o + 1)
    (π : Equiv.Perm (Fin d.external)) (h : ChannelIx d.family)
    (c : Fin (r + 2) → Item5InputComponent) (hc : c i = .regular)
    (z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family pivot owner i)
    (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0})
    (hm : ¬ d.mask i (Prod.fst ∘ (z i).1.val))
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop) (u : Pt) :
    let v : Item5UntouchedRootedLabel d.family m pivot := ⟨π, owner, h, c, z, x⟩
    ∀ a, rootedRequestMass X j d pivot v F κ τ i keep u a = 0 := by
  intro v a
  let H : Hist j := fun t => X.history t.val
  let p := item5BranchChildSourceSlot d.family pivot owner i ho (d.length i) (z i)
  obtain ⟨E, hE⟩ := rootedPositive_equiv X j d pivot v i ho (d.length i)
  obtain ⟨a, rfl⟩ := E.surjective a
  let S := rootedChildSlot d pivot v.geometry i u
  let current := rootedSiblingLocal D H (X.source j) d pivot v.geometry i u
  let fac := rootedSiblingFactor H d pivot v.geometry i u
  let Q := (item5PinnedBranchEquiv d.family pivot owner u).symm (z, x)
  have hlegs : S.legs = Prod.fst ∘ (z i).1.val := rfl
  have hmask : ¬ d.mask i S.legs := hlegs.symm ▸ hm
  have hfac : fac = 0 := by
    unfold fac rootedSiblingFactor
    exact ite_eq_right (fun h => hmask h.2)
  have hcurrent : current = 0 := by
    have hword : S.word ≠ [] := by
      intro he
      have he' := congrArg List.length he
      change (((item5AllocationSlots owner i).map (z i).2).map _).length = [].length at he'
      simp [ho] at he'
    let P' := item5PinnedBranchChildRequest d.family owner Q i
    have hslot : P' = S := item5PinnedBranchEquiv_symm_childSlot d.family pivot owner u z x i
    have hslotLegs {P' S : Item5RemainderSlot} (h : P' = S) : HEq P'.legs S.legs := by
      cases h
      rfl
    have hl : P'.legs = S.legs := eq_of_heq (hslotLegs hslot)
    change (Item5CenteredState.localState D).childPart H (X.source j) S.word
      (c i) d.family d.mask i Q.1 (.inr ()) = _
    simp only [hc, Item5CenteredState.childPart, Item5CenteredState.component,
      hword, and_false, ite_false, item5CenteredChild]
    change (if d.mask i P'.legs then _ else 0) = _
    exact ite_eq_right (fun h => hmask (hl ▸ h))
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  have hcast (A : Item5AddressFamily) (a : A.Ix) (W : ENNReal) :
      trimOccurrenceMass A F w W a = W * trimOccurrenceMass A F w 1 a := by
    unfold trimOccurrenceMass
    split_ifs <;> simp only [one_mul, mul_zero]
  have hz := hE u F w 0 1 1 1 a
  have hw : p.weight 0 1 1 1 (item5BranchChildSourceAnchor owner i ho (z i).2
      (item5BranchAbsolutePivot u z x i)) ≠ 0 := by
    unfold Item5RelativeSourceSlot.weight
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    positivity
  have hz' := hz.trans (show _ = 0 by
    cases a with
    | inl =>
      change _ * (Item5AddressFamily.single current).cutoffMass F w = 0
      rw [hcurrent]
      simp [Item5AddressFamily.cutoffMass, Item5AddressFamily.single]
    | inr =>
      change ‖fac‖ₑ * _ = 0
      rw [hfac, enorm_zero, zero_mul])
  rw [hcast, mul_eq_zero] at hz'
  have hz'' := hz'.resolve_left hw
  have hrow := rootedRequestMass_eq_childCover X j d pivot v F κ τ i keep u (E a)
  exact hrow.trans (mul_eq_zero.mpr (.inr hz''))

/-- The untouched sourced sibling has one majorant summed across all
degrees, labels and allocations of its order. Its tagged version uses
the same predecessor cap and drops the running singleton when the
restriction rejects the empty tag list. -/
theorem rootedRequestMass_positive_env_of_commonMajorant
    {D : KernelChart} {r m o : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2))
    (ho : (item5AllocationSlots owner i).length = o + 1)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (κ b C : ℝ) (hb : 0 ≤ b) (hC : ∀ e v w, ‖X.source j e v w‖ ≤ C)
    (cap : ENNReal) :
    let s := infraredScale D.shell j
    let H : Hist j := fun k => X.history k.val
    let ζ := 1 + KernelChart.z H
    let P := X.addressRemainder j
    let T := D.item5PositiveAddressTransport.remainder X j
    ζ ≠ 0 →
    Env (item5RelativeOccurrenceRow P (T o) F
      (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s s) cap →
    ∃ B : Item5RelativeSourceSlot o → ENNReal,
      (∑' z, B z) ≤ cap + ‖ζ‖ₑ *
        (if o = 0 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
          (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0) ∧
      ∀ (d : JetKernelOneStepColorDatum (r + 2))
        (pivot : (a : Fin (r + 2)) → Fin (d.family.words a).length)
        (π : Equiv.Perm (Fin d.external)) (h : ChannelIx d.family)
        (c : Fin (r + 2) → Item5InputComponent) (_hc : c i = .regular)
        (z : (a : Fin (r + 2)) → Item5ChildAllocation (L := JetLeg) d.family pivot owner a)
        (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
        let f := d.degree i
        let v : Item5UntouchedRootedLabel d.family m pivot := ⟨π, owner, h, c, z, x⟩
        let p := item5BranchChildSourceSlot d.family pivot owner i ho (d.length i) (z i)
        let e := ENNReal.ofReal (b ^ (f + 2) / (f + 2).factorial *
          s ^ (-engineeringDimension (f + 2) (o + 1)) * s ^ jetWordOrder p.2.2)
        Env (fun u a => e * rootedRequestMass X j d pivot v F κ τ i keep u a)
          (‖ζ⁻¹ ^ ((f + 2) / 2)‖ₑ *
            (if d.mask i (Prod.fst ∘ (z i).1.val) then B p else 0)) := by
  intro s H ζ P T hζ hpred
  obtain ⟨R, hR, hRsum⟩ := hpred
  obtain ⟨L, hLs, hL, hLsum⟩ :=
    item5_relativePreparedLocal_env_of_bilinear_support H (X.source j) o κ b s C hC
  let R' (p : Item5RelativeSourceSlot o) := ∑' a : (P (p.atAnchor 0)).Ix, R ⟨p, a⟩
  let L' (p : Item5RelativeSourceSlot o) := if keep [] then L p else 0
  let B (p : Item5RelativeSourceSlot o) := R' p + ‖ζ‖ₑ * L' p
  refine ⟨B, ?_, ?_⟩
  · rw [show (∑' p, B p) = (∑' p, R' p) + ‖ζ‖ₑ * ∑' p, L' p by
      rw [show B = fun p => R' p + ‖ζ‖ₑ * L' p from rfl, ENNReal.tsum_add, ENNReal.tsum_mul_left],
      ← ENNReal.tsum_sigma' R]
    apply add_le_add hRsum
    apply mul_le_mul_right
    by_cases hk : keep []
    · simpa only [L', hk, ite_true, and_true] using hLsum
    · simp only [L', hk, ite_false, tsum_zero, and_false, le_refl]
  intro d pivot π h c hc z x f v p e
  by_cases hm : d.mask i (Prod.fst ∘ (z i).1.val)
  · rw [ite_eq_left hm]
    have henv := rootedRequestMass_positive_env_of_labelMajorants X j d pivot owner
      i ho (d.length i) F τ keep κ b hb L R hL hR π h c hc z x
    refine henv.of_le (fun _ _ => le_rfl) ?_
    let N := ‖ζ⁻¹ ^ ((f + 2) / 2)‖ₑ
    change L' p + N * R' p ≤ N * B p
    have hlocal : N * ‖ζ‖ₑ * L' p = L' p := by
      by_cases hf : f = 0
      · have hn : N = ‖ζ⁻¹‖ₑ := by simp [N, hf]
        rw [hn, ← enorm_mul, inv_mul_cancel₀ hζ, enorm_one, one_mul]
      · have hL' : L' p = 0 := by
          unfold L'
          rw [hLs p hf, ite_self]
        rw [hL', mul_zero]
    rw [show N * B p = N * R' p + N * ‖ζ‖ₑ * L' p by simp only [B, mul_add, mul_assoc],
      hlocal, add_comm]
  · refine ⟨fun _ => 0, fun u a => ?_, by simp⟩
    exact (mul_eq_zero.mpr (Or.inr (rootedRequestMass_positive_eq_zero_of_mask
      X j d pivot owner i ho π h c hc z x hm F κ τ keep u a))).le

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
