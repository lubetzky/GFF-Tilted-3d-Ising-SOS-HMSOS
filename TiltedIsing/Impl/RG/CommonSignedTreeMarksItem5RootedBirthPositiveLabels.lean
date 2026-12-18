-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthSelectedEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveLabelSlices

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryRatioDegreeReserve
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeChildren
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeFactors
import Mathlib.Tactic

/-! # Relative label majorant of a sourced branch birth -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

private theorem rootedSiblingLocal_regular_of_nonempty {D : KernelChart} {r m j : ℕ}
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k : Fin (r + 2)) (u : Pt)
    (hc : v.2.2.2.1.1 k = .regular) (hw : (rootedChildSlot d pivot v k u).word ≠ []) :
    let S := rootedChildSlot d pivot v k u
    rootedSiblingLocal D H Γ d pivot v k u =
      if d.mask k S.legs then
        (Item5CenteredState.localState D).prepared H Γ S.word S.degree S.legs S.positions
      else 0 := by
  intro S
  let p := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
  let W := item5PinnedBranchChildRequest d.family v.2.1 p k
  have h := Item5CenteredState.childPart_local_regular (D := D) H Γ S.word hw
    d.family d.mask k p.1
  have hslot : W = S := item5PinnedBranchEquiv_symm_childSlot d.family pivot v.2.1 u
    v.2.2.2.2.1 v.2.2.2.2.2 k
  have hfields {p q : Item5RemainderSlot} (h : p = q) :
      HEq p.legs q.legs ∧ HEq p.positions q.positions := by
    cases h
    exact ⟨HEq.rfl, HEq.rfl⟩
  have hl : W.legs = S.legs := eq_of_heq (hfields hslot).1
  have hx : W.positions = S.positions := eq_of_heq (hfields hslot).2
  change (Item5CenteredState.localState D).childPart H Γ S.word (v.2.2.2.1.1 k)
    d.family d.mask k p.1 (.inr ()) = _
  rw [hc]
  change _ = (if d.mask k W.legs then (Item5CenteredState.localState D).prepared H Γ
    S.word (d.family.words k).length W.legs W.positions else 0) at h
  rw [hl, hx] at h
  exact h

private theorem prepared_sub_of_nonempty {D : KernelChart} {j : ℕ}
    (H K : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (S : Item5RemainderSlot) (hw : S.word ≠ []) :
    let value (J : Hist j) G := (Item5CenteredState.localState D).prepared J G
      S.word S.degree S.legs S.positions
    value K Γ' - value H Γ = value H (fun e v w => Γ' e v w - Γ e v w) := by
  rcases S with ⟨(_ | ⟨e, _ | ⟨f, fs⟩⟩), n, a, x⟩
  · exact (hw rfl).elim
  · simp only [Item5CenteredState.prepared_singleton_localState]
    by_cases hj : j = 0
    · simp [hj]
    · simp only [hj, ite_false, item5_sourceLocal_sub]
  · simp [Item5CenteredState.prepared, Item5CenteredState.localState, KernelChart.sourceInput,
      sourceRGRawNormalize, sourceRGRawAdd]

/-- A positively allocated selected child at its chronological birth
uses a common label majorant assembled from the local source difference
and the old remainder. The old-side ratio price carries the degree
allowance for the derivative of the incoming normalizer. -/
theorem rootedRequestMass_positiveBirth_env_of_predecessor
    {D : KernelChart} {r m o : ℕ} (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (owner : Fin (m + 1) → Fin (r + 2)) (k : Fin (r + 2))
    (ho : (item5AllocationSlots owner k).length = o + 1)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (κ b C : ℝ) (hb : 0 ≤ b) (cap : ENNReal) :
    let X := P.replaceBefore Q j
    let Y := P.replaceBefore Q (j + 1)
    let H : Hist j := fun i => X.history i.val
    let K : Hist j := fun i => Y.history i.val
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z K
    let s := infraredScale D.shell j
    let A := X.addressRemainder j
    let T := D.item5PositiveAddressTransport.remainder X j
    let diff := ENNReal.ofReal (18 * ‖ξ - ζ‖)
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    (∀ e v w, ‖Y.source j e v w - X.source j e v w‖ ≤ C) →
    Env (item5RelativeOccurrenceRow A (T o) F
      (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s s) cap →
    ∃ B : Item5RelativeSourceSlot o → ENNReal,
      (∑' p, B p) ≤ diff * cap + ‖ζ‖ₑ *
        (if o = 0 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
          (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0) ∧
      ∀ (d : JetKernelOneStepColorDatum (r + 2))
        (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
        (π : Equiv.Perm (Fin d.external)) (h : ChannelIx d.family)
        (c : Fin (r + 2) → Item5InputComponent) (_hc : c k = .regular)
        (z : (i : Fin (r + 2)) → Item5ChildAllocation (L := JetLeg) d.family pivot owner i)
        (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
        let f := d.degree k
        let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
        let p := item5BranchChildSourceSlot d.family pivot owner k ho (d.length k) (z k)
        let e := ENNReal.ofReal (b ^ (f + 2) / (f + 2).factorial *
          s ^ (-engineeringDimension (f + 2) (o + 1)) * s ^ jetWordOrder p.2.2)
        Env (fun u a => e * rootedRequestMass X Y j d pivot v F κ τ k keep u a)
          ((ENNReal.ofReal ((17 / 16 : ℝ) ^ (f + 2)) * ‖ζ⁻¹ ^ ((f + 2) / 2)‖ₑ) *
            (if d.mask k (Prod.fst ∘ (z k).1.val) then B p else 0)) := by
  intro X Y H K ζ ξ s A T diff hx hy hmax hΓ hpred
  let Γ (e : CoefficientRgEdge) (v w : Fin 2) := Y.source j e v w - X.source j e v w
  obtain ⟨Λ, hΛ₀, hΛ, hΛsum⟩ := item5_relativePreparedLocal_env_of_bilinear_support (D := D) H Γ o κ b s C hΓ
  obtain ⟨R, hR, hRsum⟩ := hpred
  let B₀ (p : Item5RelativeSourceSlot o) := ∑' i : (A (p.atAnchor 0)).Ix, R ⟨p, i⟩
  let L (p : Item5RelativeSourceSlot o) := if keep [] then Λ p else 0
  let B (p : Item5RelativeSourceSlot o) := diff * B₀ p + ‖ζ‖ₑ * L p
  refine ⟨B, ?_, ?_⟩
  · change (∑' p, (diff * B₀ p + ‖ζ‖ₑ * L p)) ≤ _
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ← ENNReal.tsum_sigma' R]
    refine add_le_add (mul_le_mul_right hRsum diff) (mul_le_mul_right ?_ ‖ζ‖ₑ)
    by_cases ht : keep []
    · simpa only [L, ht, ite_true, and_true] using hΛsum
    · simp only [L, ht, ite_false, tsum_zero, and_false, le_refl]
  intro d pivot π h c hc z x f v p e
  let mask := d.mask k (Prod.fst ∘ (z k).1.val)
  let Dg := ENNReal.ofReal ((17 / 16 : ℝ) ^ (f + 2))
  let N := ‖ζ⁻¹ ^ ((f + 2) / 2)‖ₑ
  let a := if mask then L p else 0
  let bR := if mask then Dg * N * diff else 0
  have hS u :
      rootedChildSlot d pivot v k u =
        p.atAnchor (item5BranchChildSourceAnchor owner k ho (z k).2
          (item5BranchAbsolutePivot u z x k)) :=
    (item5PinnedBranchEquiv_symm_childSlot d.family pivot owner u z x k).symm.trans
      (item5PinnedBranchEquiv_symm_inheritedSourceSlot d.family pivot owner k ho (d.length k) u z x)
  have henv := rootedRequestMass_positiveBirth_env_of_majorants P Q j d pivot v k rfl ho
    (d.length k) F τ keep κ b hb R a bR hR
  have hbound : Env (fun u i => e * rootedRequestMass X Y j d pivot v F κ τ k keep u i)
      (a + bR * B₀ p) := by
    apply henv
    · intro u
      let y := item5BranchChildSourceAnchor owner k ho (z k).2 (item5BranchAbsolutePivot u z x k)
      let S := rootedChildSlot d pivot v k u
      have hw : S.word ≠ [] := by
        have hlen : (p.atAnchor y).word.length = o + 1 := List.length_ofFn
        rw [← hS u] at hlen
        change S.word.length = _ at hlen
        intro hz
        rw [hz, List.length_nil] at hlen
        omega
      have hOld := rootedSiblingLocal_regular_of_nonempty (D := D) H (X.source j) d pivot v k u hc hw
      have hNew := rootedSiblingLocal_regular_of_nonempty (D := D) K (Y.source j) d pivot v k u hc hw
      rw [hOld, hNew]
      have hm : d.mask k S.legs = mask := rfl
      rw [hm]
      by_cases hs : mask
      · simp only [hs, ite_true, a]
        have hslot : S = p.atAnchor y := hS u
        rw [prepared_sub_of_nonempty (D := D) H K _ _ _ hw, hslot]
        by_cases ht : keep []
        · simpa only [L, ht, ite_true] using hΛ y p
        · simp only [L, ht, ite_false, mul_zero, le_refl]
      · simp [hs, a]
    · intro u
      change ‖(if c k = .regular ∧ mask then ξ⁻¹ ^ ((d.family.words k).length / 2) else 0) -
        (if c k = .regular ∧ mask then ζ⁻¹ ^ ((d.family.words k).length / 2) else 0)‖ₑ ≤ bR
      by_cases hm : mask
      · rw [ite_eq_left ⟨hc, hm⟩, ite_eq_left ⟨hc, hm⟩, d.length k, show bR = Dg * N * diff from ite_eq_left hm]
        have hn : (f + 2) / 2 + (f + 2) / 2 ≤ f + 2 := by omega
        have hs : (17 / 16 : ℝ) ^ ((f + 2) / 2 + (f + 2) / 2) ≤ (17 / 16 : ℝ) ^ (f + 2) :=
          pow_le_pow_right₀ (by norm_num) hn
        unfold Dg N diff
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ 18 * ‖ξ - ζ‖ * (17 / 16 : ℝ) ^ ((f + 2) / 2 + (f + 2) / 2) *
              ‖ζ⁻¹ ^ ((f + 2) / 2)‖ := item5_unaryRatio_power_le hx hy hmax _
          _ ≤ 18 * ‖ξ - ζ‖ * (17 / 16 : ℝ) ^ (f + 2) * ‖ζ⁻¹ ^ ((f + 2) / 2)‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (norm_nonneg _)
          _ = _ := by ring
      · simp [hm, bR]
  refine hbound.of_le (fun _ _ => le_rfl) ?_
  change a + bR * B₀ p ≤ (Dg * N) * (if mask then B p else 0)
  by_cases hm : mask
  · simp only [hm, ite_true, a, bR, B, mul_add]
    have hN : N * (‖ζ‖ₑ * L p) = L p := by
      rw [← mul_assoc]
      by_cases hf : f = 0
      · have hζ : ζ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hx)
        have hn : N = ‖ζ⁻¹‖ₑ := by simp [N, hf]
        rw [hn, ← enorm_mul, inv_mul_cancel₀ hζ, enorm_one, one_mul]
      · have hLp : L p = 0 := by
          unfold L
          rw [hΛ₀ p hf, ite_self]
        rw [hLp, mul_zero]
    have hl : (Dg * N) * (‖ζ‖ₑ * L p) = Dg * L p := by rw [mul_assoc, hN]
    have hDg : 1 ≤ Dg := ENNReal.one_le_ofReal.mpr (one_le_pow₀ (by norm_num))
    calc
      _ ≤ Dg * L p + Dg * N * diff * B₀ p :=
        add_le_add (le_mul_of_one_le_left' hDg) le_rfl
      _ = _ := by rw [hl]; ac_rfl
  · simp [hm, a, bR]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
