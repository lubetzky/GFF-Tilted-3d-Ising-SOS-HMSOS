-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthSiblingEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveColorSlices

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestCurrent

/-! # Color majorants for an untouched sourced child at a birth shell -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5ChildRequest

/-- The sums of an untouched child's original cutoff occurrences and
of its diagonal request on the chronological side agree. -/
theorem rootedRequestMass_birthSibling_tsum_eq_diagonal
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k i : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k) (hik : i ≠ k)
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop)
    (u : Pt) :
    let Z := if i < k then Y else X
    (∑' a, rootedRequestMass X Y j d pivot v F κ τ i keep u a) =
      ∑' a, rootedRequestMass Z Z j d pivot v F κ τ i keep u a := by
  intro Z
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let S := rootedChildSlot d pivot v i u
  let site := if j ≠ 0 ∧ S.word = [] then some j else none
  let H : Hist j := fun t => Z.history t.val
  let L := rootedSiblingLocal D H (Z.source j) d pivot v i u
  let ξ := rootedSiblingFactor H d pivot v i u
  have hfamily : (rootedRequestFamily X Y j d pivot v u i).cutoffMass F w =
      (rootedRequestFamily Z Z j d pivot v u i).cutoffMass F w := by
    unfold rootedRequestFamily
    rw [rootedRequest_eq_birthSibling X Y j d pivot v u k i hk hik,
      rootedRequest_eq_inheritedSibling_of_current Z Z j d pivot v u k i hk hik rfl rfl]
    have join (side : Bool) :
        let Z' := if side then Y else X
        let req := siblingRequests side S L ξ
        (addressList (X.addressRemainder j) (Y.addressRemainder j)
          (X.addressRemainderChange Y j) site req).cutoffMass F w =
        (addressList (Z'.addressRemainder j) (Z'.addressRemainder j)
          (Z'.addressRemainderChange Z' j) site req).cutoffMass F w := by
      intro Z' req
      rw [addressList, addressList, Item5AddressFamily.cutoffMass_bind,
        Item5AddressFamily.cutoffMass_bind]
      change (∑ n : Fin 2, (addressFamily (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j) site (req.get n)).cutoffMass F w) =
        ∑ n : Fin 2, (addressFamily (Z'.addressRemainder j) (Z'.addressRemainder j)
          (Z'.addressRemainderChange Z' j) site (req.get n)).cutoffMass F w
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      cases side <;> cases site <;> rfl
    have hZ : (if decide (i < k) then Y else X) = Z := by
      by_cases h : i < k
      · rw [ite_eq_left (decide_eq_true h), show Z = Y from ite_eq_left h]
      · rw [ite_eq_right (fun hh => h (of_decide_eq_true hh)), show Z = X from ite_eq_right h]
    have hjoin := join (decide (i < k))
    dsimp only at hjoin
    rw [hZ] at hjoin
    exact hjoin
  have hrow := rootedRequestMass_tsum_eq_cutoffMass X Y j d pivot v F κ τ i keep u
  have hdiag := rootedRequestMass_tsum_eq_cutoffMass Z Z j d pivot v F κ τ i keep u
  exact hrow.trans ((congrArg (_ * ·) hfamily).trans hdiag.symm)

private theorem rootedRequestMass_birthSibling_eq_zero_of_mask
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : ∀ i, Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k i : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k) (hik : i ≠ k)
    (hm : ¬d.mask i (Prod.fst ∘ (v.2.2.2.2.1 i).1.val))
    (F : Item5Cutoff) (κ τ : ℝ) (keep : List (Option ℕ) → Prop)
    (u : Pt) (a : (rootedRequestFamily X Y j d pivot v 0 i).Ix) :
    rootedRequestMass X Y j d pivot v F κ τ i keep u a = 0 := by
  let Z := if i < k then Y else X
  have hsum := rootedRequestMass_birthSibling_tsum_eq_diagonal X Y j d pivot v k i
    hk hik F κ τ keep u
  have hz : (∑' a, rootedRequestMass Z Z j d pivot v F κ τ i keep u a) = 0 := by
    simp only [rootedRequestMass_eq_zero_of_inheritedMask Z Z j d pivot v i k hk rfl rfl
      hm F κ τ keep u, tsum_zero]
  exact le_antisymm ((ENNReal.le_tsum a).trans_eq (hsum.trans hz)) zero_le

/-- An untouched sourced sibling uses the predecessor envelope and local
singleton from its chronological side. The factor from the side’s
normalizer is kept until the color sum. The singleton contributes
only when the tag restriction accepts the empty list. -/
theorem rootedRequestMass_positiveBirthSibling_env_of_commonMajorant
    {D : KernelChart} {r m o : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (owner : Fin (m + 1) → Fin (r + 2)) (k i : Fin (r + 2)) (hik : i ≠ k)
    (ho : (item5AllocationSlots owner i).length = o + 1)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (κ b C : ℝ) (hb : 0 ≤ b) (cap : ENNReal) :
    let s := infraredScale D.shell j
    let Z := if i < k then Y else X
    let H : Hist j := fun k => Z.history k.val
    let ζ := 1 + KernelChart.z H
    let side := decide (i < k)
    let P := siblingSide (X.addressRemainder j) (Y.addressRemainder j) side
    let T := siblingRelativeTransport X Y j side
    (∀ e v w, ‖Z.source j e v w‖ ≤ C) →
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
  intro s Z H ζ side P T hC hζ hpred
  obtain ⟨R, hR, hRsum⟩ := hpred
  obtain ⟨L, hLs, hL, hLsum⟩ :=
    item5_relativePreparedLocal_env_of_bilinear_support H (Z.source j) o κ b s C hC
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
    have henv := rootedRequestMass_positiveBirthSibling_env_of_labelMajorants X Y j d pivot owner
      k i hik ho (d.length i) F τ keep κ b hb L R hL hR π h c hc z x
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
    rw [rootedRequestMass_birthSibling_eq_zero_of_mask X Y j d pivot v k i rfl hik hm F κ τ keep,
      mul_zero]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
