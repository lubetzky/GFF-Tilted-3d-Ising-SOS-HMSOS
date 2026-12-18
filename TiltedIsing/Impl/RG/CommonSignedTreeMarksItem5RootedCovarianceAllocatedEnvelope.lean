-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovariancePositiveEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveLabelSlices

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyRequestEnvelope

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchChildActivity
import Mathlib.Tactic

/-! # Complete positive covariance birth label majorants -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5ChildRequest

/-- A failed color mask kills both requests at a covariance birth.
The test depends on the relative ordered child label. -/
theorem rootedRequestMass_eq_zero_of_covarianceMask
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (i : Fin (r + 2))
    (mark : Fin v.2.2.1.1.val.toList.length ⊕
      (Fin (d.pairs - v.2.2.1.1.val.toList.length) × Fin (d.pairs - v.2.2.1.1.val.toList.length)))
    (hk : v.2.2.2.1.2 = .inr mark)
    (hm : ¬d.mask i (Prod.fst ∘ (v.2.2.2.2.1 i).1.val))
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop)
    (u : Pt) (a : (rootedRequestFamily X Y j d pivot v 0 i).Ix) :
    rootedRequestMass X Y j d pivot v F κ τ i keep u a = 0 := by
  let S := rootedChildSlot d pivot v i u
  let H : Hist j := fun j => Y.history j.val
  let old := X.addressRemainder j
  let new := Y.addressRemainder j
  let marked := X.addressRemainderChange Y j
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let p := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
  have hmS : ¬d.mask i S.legs := hm
  have hζ : rootedSiblingFactor H d pivot v i u = 0 := by
    unfold rootedSiblingFactor
    exact ite_eq_right (fun h => hmS h.2)
  have hmask : ¬d.mask i (Prod.fst ∘ p.1 ∘ (d.family.words i).get) := by
    have heq : item5PinnedBranchChildRequest d.family v.2.1 p i = S :=
      item5PinnedBranchEquiv_symm_childSlot d.family pivot v.2.1 u v.2.2.2.2.1 v.2.2.2.2.2 i
    have ho {p q : Item5RemainderSlot} (he : p = q) : HEq p.legs q.legs := by cases he; rfl
    have hl := ho heq
    have he : (Prod.fst ∘ p.1 ∘ (d.family.words i).get) = S.legs := eq_of_heq hl
    exact fun hb => hmS (he ▸ hb)
  have hL : rootedSiblingLocal D H (Y.source j) d pivot v i u = 0 :=
    Item5PrimitivePrefix.centeredChild_coeff_eq_zero_of_not_mask d.family d.mask _ i p.1 hmask
  let A (q : Option ℕ × List Item5ChildRequest) := addressList old new marked q.1 q.2
  have hzero (site : Option ℕ) :
      (addressFamily old new marked site (.localTerm 0)).cutoffMass F w = 0 := by
    cases site <;> simp [addressFamily, Item5AddressFamily.cutoffMass,
      Item5AddressFamily.single, Item5AddressFamily.atOrdinaryEndpoint]
  have hscaled (B : Item5AddressFamily) : (B.scale 0).cutoffMass F w = 0 := by
    simp only [Item5AddressFamily.cutoffMass_scale, enorm_zero, zero_mul]
  have hnew (site : Option ℕ) : (addressFamily old new marked site (.newRemainder S 0)).cutoffMass F w = 0 := by
    cases site <;> exact hscaled (new S)
  have hlist (site : Option ℕ) (R : List Item5ChildRequest)
      (hR : ∀ j, (addressFamily old new marked site (R.get j)).cutoffMass F w = 0) :
      (addressList old new marked site R).cutoffMass F w = 0 := by
    rw [addressList, Item5AddressFamily.cutoffMass_bind]
    exact Finset.sum_eq_zero fun j _ => hR j
  have hcut : (rootedRequestFamily X Y j d pivot v u i).cutoffMass F w = 0 := by
    have hr : rootedRequest X Y j d pivot v u i =
        (if j ≠ 0 ∧ S.word = [] then some j else none,
          siblingRequests true S (rootedSiblingLocal D H (Y.source j) d pivot v i u)
            (rootedSiblingFactor H d pivot v i u)) :=
      rootedRequest_eq_covariance X Y j d pivot v u i mark hk
    change (A (rootedRequest X Y j d pivot v u i)).cutoffMass F w = 0
    rw [hr, hζ, hL]
    change (addressList old new marked _ (siblingRequests true S 0 0)).cutoffMass F w = 0
    apply hlist
    intro j
    fin_cases j
    · exact hzero _
    · exact hnew _
  have hsum := rootedRequestMass_tsum_eq_cutoffMass X Y j d pivot v F κ τ i keep u
  have hs : (∑' a, rootedRequestMass X Y j d pivot v F κ τ i keep u a) = 0 := by
    refine hsum.trans ?_
    rw [hcut, mul_zero]
  exact le_antisymm ((ENNReal.le_tsum a).trans_eq hs) zero_le

/-- One common new-side relative majorant controls all positively
allocated covariance children at a given order. The incoming divisor
is kept outside the label slice, and the local singleton vanishes
when the tag restriction excludes the empty list. -/
theorem rootedRequestMass_positiveCovariance_env_of_commonMajorant
    {D : KernelChart} {r m o : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2))
    (ho : (item5AllocationSlots owner i).length = o + 1)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (κ b C : ℝ) (hb : 0 ≤ b) (hC : ∀ e v w, ‖Y.source j e v w‖ ≤ C)
    (cap : ENNReal) :
    let s := infraredScale D.shell j
    let H : Hist j := fun k => Y.history k.val
    let ζ := 1 + KernelChart.z H
    let P := Y.addressRemainder j
    let T := D.item5PositiveAddressTransport.remainder Y j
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
        (k : Fin h.1.val.toList.length ⊕
          (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length)))
        (c : Fin (r + 2) → Item5InputComponent) (_hc : c i = .regular)
        (z : (a : Fin (r + 2)) → Item5ChildAllocation (L := JetLeg) d.family pivot owner a)
        (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
        let f := d.degree i
        let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inr k⟩, z, x⟩
        let p := item5BranchChildSourceSlot d.family pivot owner i ho (d.length i) (z i)
        let e := ENNReal.ofReal (b ^ (f + 2) / (f + 2).factorial *
          s ^ (-engineeringDimension (f + 2) (o + 1)) * s ^ jetWordOrder p.2.2)
        Env (fun u a => e * rootedRequestMass X Y j d pivot v F κ τ i keep u a)
          (‖ζ⁻¹ ^ ((f + 2) / 2)‖ₑ *
            (if d.mask i (Prod.fst ∘ (z i).1.val) then B p else 0)) := by
  intro s H ζ P T hζ hpred
  obtain ⟨R, hR, hRsum⟩ := hpred
  obtain ⟨L, hLs, hL, hLsum⟩ :=
    item5_relativePreparedLocal_env_of_bilinear_support H (Y.source j) o κ b s C hC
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
  intro d pivot π h k c hc z x f v p e
  by_cases hm : d.mask i (Prod.fst ∘ (z i).1.val)
  · rw [ite_eq_left hm]
    have henv := rootedRequestMass_positiveCovariance_env_of_labelMajorants X Y j d pivot owner
      i ho (d.length i) F τ keep κ b hb L R hL hR π h k c hc z x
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
    rw [rootedRequestMass_eq_zero_of_covarianceMask X Y j d pivot v i k rfl hm F κ τ keep,
      mul_zero]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
