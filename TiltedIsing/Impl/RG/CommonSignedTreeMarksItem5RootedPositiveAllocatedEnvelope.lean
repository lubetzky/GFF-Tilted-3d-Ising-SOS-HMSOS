-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveLabelSlices
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestMarked

/-! # Close the sourced child slices against their actual predecessor envelopes -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5ChildRequest

/-- The untouched sourced sibling has one majorant summed across all
degrees, labels and allocations of its order. Its tagged version uses
the same predecessor cap and drops the running singleton when the
restriction rejects the empty tag list. -/
theorem rootedRequestMass_positiveSibling_env_of_commonMajorant
    {D : KernelChart} {r m o : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (owner : Fin (m + 1) → Fin (r + 2)) (k i : Fin (r + 2)) (hik : i ≠ k)
    (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j)
    (ho : (item5AllocationSlots owner i).length = o + 1)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (κ b C : ℝ) (hb : 0 ≤ b) (hC : ∀ e v w, ‖X.source j e v w‖ ≤ C)
    (cap : ENNReal) :
    let s := infraredScale D.shell j
    let H : Hist j := fun k => X.history k.val
    let ζ := 1 + KernelChart.z H
    let side := decide (i < k)
    let P := siblingSide (X.addressRemainder j) (Y.addressRemainder j) side
    let T := siblingRelativeTransport X Y j side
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
        let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
        let p := item5BranchChildSourceSlot d.family pivot owner i ho (d.length i) (z i)
        let e := ENNReal.ofReal (b ^ (f + 2) / (f + 2).factorial *
          s ^ (-engineeringDimension (f + 2) (o + 1)) * s ^ jetWordOrder p.2.2)
        Env (fun u a => e * rootedRequestMass X Y j d pivot v F κ τ i keep u a)
          (‖ζ⁻¹ ^ ((f + 2) / 2)‖ₑ *
            (if d.mask i (Prod.fst ∘ (z i).1.val) then B p else 0)) := by
  intro s H ζ side P T hζ hpred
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
    have henv := rootedRequestMass_positiveSibling_env_of_labelMajorants X Y j d pivot owner
      k i hik hh hΓ ho (d.length i) F τ keep κ b hb L R hL hR π h c hc z x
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
    change e * rootedRequestMass X Y j d pivot v F κ τ i keep u a ≤ 0
    rw [rootedRequestMass_eq_zero_of_inheritedMask X Y j d pivot v i k rfl hh hΓ hm F κ τ keep,
      mul_zero]

/-- For the positively allocated marked child, the common majorant is
exactly the projection of the marked predecessor envelope onto its
relative query. A failed mask has zero mass on the same cutoff. -/
theorem rootedRequestMass_positiveMarked_env_of_commonMajorant
    {D : KernelChart} {r m o : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (owner : Fin (m + 1) → Fin (r + 2)) (k : Fin (r + 2))
    (hh : X.history j = Y.history j) (hΓ : X.source j = Y.source j)
    (ho : (item5AllocationSlots owner k).length = o + 1)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (κ b : ℝ) (hb : 0 ≤ b) (cap : ENNReal) :
    let s := infraredScale D.shell j
    let H : Hist j := fun k => X.history k.val
    let ζ := 1 + KernelChart.z H
    let A := X.addressRemainderChange Y j
    let T := D.item5PositiveAddressTransport.marked X Y j
    Env (item5RelativeOccurrenceRow A (T o) F
      (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s s) cap →
    ∃ B : Item5RelativeSourceSlot o → ENNReal,
      (∑' z, B z) ≤ cap ∧
      ∀ (d : JetKernelOneStepColorDatum (r + 2))
        (pivot : (a : Fin (r + 2)) → Fin (d.family.words a).length)
        (π : Equiv.Perm (Fin d.external)) (h : ChannelIx d.family)
        (c : Fin (r + 2) → Item5InputComponent)
        (z : (a : Fin (r + 2)) → Item5ChildAllocation (L := JetLeg) d.family pivot owner a)
        (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
        let f := d.degree k
        let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
        let p := item5BranchChildSourceSlot d.family pivot owner k ho (d.length k) (z k)
        let e := ENNReal.ofReal (b ^ (f + 2) / (f + 2).factorial *
          s ^ (-engineeringDimension (f + 2) (o + 1)) * s ^ jetWordOrder p.2.2)
        Env (fun u a => e * rootedRequestMass X Y j d pivot v F κ τ k keep u a)
          (‖ζ⁻¹ ^ ((f + 2) / 2)‖ₑ *
            (if d.mask k (Prod.fst ∘ (z k).1.val) then B p else 0)) := by
  intro s H ζ A T hpred
  obtain ⟨R, hR, hRsum⟩ := hpred
  refine ⟨fun p => ∑' a : (A (p.atAnchor 0)).Ix, R ⟨p, a⟩,
    (ENNReal.tsum_sigma' R).symm.trans_le hRsum, ?_⟩
  intro d pivot π h c z x f v p e
  by_cases hm : d.mask k (Prod.fst ∘ (z k).1.val)
  · rw [ite_eq_left hm]
    exact rootedRequestMass_marked_env_of_predecessor X Y j d pivot v k rfl hh hΓ ho
      (d.length k) F τ keep κ b hb R hR
  · refine ⟨fun _ => 0, fun u a => ?_, by simp⟩
    change e * rootedRequestMass X Y j d pivot v F κ τ k keep u a ≤ 0
    rw [rootedRequestMass_eq_zero_of_inheritedMask X Y j d pivot v k k rfl hh hΓ hm F κ τ keep,
      mul_zero]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
