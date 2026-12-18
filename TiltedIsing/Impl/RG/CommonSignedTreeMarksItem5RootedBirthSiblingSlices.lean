-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthSiblingLabels

/-! # Eligible color slices for an untouched sourced sibling at birth -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- The chronological sides can use the same normalizer in the
color count with one degree allowance. -/
theorem item5_birthSiblingNormalizer_enorm_le {ζ ξ : ℂ}
    (hξ : (95 / 96 : ℝ) ≤ ‖ξ‖) (hz : ζ ≠ 0) (hζ : ‖ζ‖ ≤ 97 / 96) (n : ℕ) :
    ‖ξ⁻¹ ^ (n / 2)‖ₑ ≤ ‖ζ⁻¹ ^ (n / 2)‖ₑ * ENNReal.ofReal ((17 / 16 : ℝ) ^ n) := by
  have hx' : 0 < ‖ξ‖ := (by norm_num : (0 : ℝ) < 95 / 96).trans_le hξ
  have hz' : 0 < ‖ζ‖ := norm_pos_iff.mpr hz
  have hmul : ‖ζ‖ ≤ (17 / 16 : ℝ) * ‖ξ‖ := by linarith
  have hratio : ‖ξ‖⁻¹ ≤ ‖ζ‖⁻¹ * (17 / 16 : ℝ) := by
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ hz').mpr
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hx').mpr hmul
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  simp only [norm_pow, norm_inv]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (‖ζ‖⁻¹ * (17 / 16 : ℝ)) ^ (n / 2) := pow_le_pow_left₀ (by positivity) hratio _
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

/-- Count the untouched sourced sibling on the chronological side
using the original child weights. Its common normalization allowance
is charged at each fixed degree before the color sum. -/
theorem positiveBirthSiblingLabelSlices_of_predecessor
    {D : KernelChart} {r m o : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (owner : Fin (m + 1) → Fin (r + 2)) (k i : Fin (r + 2)) (hik : i ≠ k)
    (ho : (item5AllocationSlots owner i).length = o + 1)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (κ b C : ℝ) (hb : 0 ≤ b) (cap : ENNReal) :
    let side := decide (i < k)
    let Z := if i < k then Y else X
    let H : Hist j := fun i => X.history i.val
    let K : Hist j := fun t => Z.history t.val
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z K
    let s := infraredScale D.shell j
    let A := Item5ChildRequest.siblingSide (X.addressRemainder j) (Y.addressRemainder j) side
    let T := siblingRelativeTransport X Y j side
    ζ ≠ 0 → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    (∀ e v w, ‖Z.source j e v w‖ ≤ C) →
    Env (item5RelativeOccurrenceRow A (T o) F
      (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s s) cap →
    ∃ B : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
      (∑' n, ∑ α, B n α) ≤ cap + ‖ξ‖ₑ *
        (if o = 0 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
          (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0) ∧
      ∀ (d : JetKernelOneStepColorDatum (r + 2))
        (pivot : ∀ i, Fin (d.family.words i).length)
        (c : Fin (r + 2) → Item5InputComponent) (M : ℝ),
        let a := d.family
        let Z i := Item5ChildAllocation (L := JetLeg) a pivot owner i
        let n := (a.words i).length
        let g := b ^ n / n.factorial * s ^ (-engineeringDimension n (item5AllocationSlots owner i).length)
        ∃ U : Z i → ENNReal,
          (∑' z, U z) ≤ ‖ζ⁻¹ ^ (n / 2)‖ₑ * (ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree i + 2)) *
            ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then B (d.degree i) l else 0) ∧
          ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx a)
            (z : ∀ i, Z i) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
            let α i := (jetKernelOneStepRelativeOccurrence a pivot (fun i => (z i).1) i).1
            let v : Item5BranchRootedLabel a m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
            let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
            let L := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
              (X.source j) ((item5AllocationSlots owner i).map (z i).2) (c i)) i
              (fun i => (α i, 0))).1
            ((∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2)) →
              Env (fun u p => e * rootedRequestMass X Y j d pivot v F κ τ i keep u p) (U (z i))) ∧
              ENNReal.ofReal (L.elim 1 (fun _ => M)) * U (z i) ≤ U (z i) := by
  intro side Z H K ζ ξ s A T hζ hξ hmax hΓ hpred
  have hξ' : ξ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hξ)
  obtain ⟨B, hB, hprice⟩ := rootedRequestMass_positiveBirthSibling_env_of_commonMajorant
    X Y j owner k i hik ho F τ keep κ b C hb cap hΓ hξ' hpred
  let B' (p : Item5RelativeSourceSlot o) := ENNReal.ofReal ((17 / 16 : ℝ) ^ (p.1 + 2)) * B p
  let slice (n : ℕ) (l : Fin (n + 2) → JetLeg) :=
    ∑' p : Item5SourcePlacement (n + 2) o 0, B ⟨n, p, l⟩
  have hscaled (d : JetKernelOneStepColorDatum (r + 2))
      (pivot : ∀ i, Fin (d.family.words i).length)
      (π : Equiv.Perm (Fin d.external)) (h : ChannelIx d.family)
      (c : Fin (r + 2) → Item5InputComponent) (hc : c i = .regular)
      (z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family pivot owner i)
      (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}) :
      let f := d.degree i
      let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
      let p := item5BranchChildSourceSlot d.family pivot owner i ho (d.length i) (z i)
      let e := ENNReal.ofReal (b ^ (f + 2) / (f + 2).factorial *
        s ^ (-engineeringDimension (f + 2) (o + 1)) * s ^ jetWordOrder p.2.2)
      Env (fun u a => e * rootedRequestMass X Y j d pivot v F κ τ i keep u a)
        (‖ζ⁻¹ ^ ((f + 2) / 2)‖ₑ * (if d.mask i (Prod.fst ∘ (z i).1.val) then B' p else 0)) := by
    intro f v p e
    refine (hprice d pivot π h c hc z x).of_le (fun _ _ => le_rfl) ?_
    let allowance := ENNReal.ofReal ((17 / 16 : ℝ) ^ (f + 2))
    let N := ‖ζ⁻¹ ^ ((f + 2) / 2)‖ₑ
    let mask := d.mask i (Prod.fst ∘ (z i).1.val)
    change ‖ξ⁻¹ ^ ((f + 2) / 2)‖ₑ * (if mask then B p else 0) ≤
      N * (if mask then allowance * B p else 0)
    by_cases hm : mask
    · rw [ite_eq_left hm, ite_eq_left hm, ← mul_assoc]
      exact mul_le_mul_left (item5_birthSiblingNormalizer_enorm_le hξ hζ hmax (f + 2)) _
    · simp only [hm, ite_false, mul_zero, le_refl]
  obtain ⟨_, hcolors⟩ := rootedRequestMass_positive_env_and_colorSum_of_majorant X Y j owner k i ho
    F κ τ b keep B' hscaled
  refine ⟨slice, (item5RelativeSourceSlot_tsum_colorSlices_eq B).trans_le hB, ?_⟩
  intro d pivot c M a Z n g
  obtain ⟨U, hU, hrow⟩ := hcolors d pivot c M
  refine ⟨U, hU.trans_eq ?_, hrow⟩
  apply congrArg (‖ζ⁻¹ ^ (n / 2)‖ₑ * ·)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  split_ifs
  · change (∑' p : Item5SourcePlacement (d.degree i + 2) o 0,
      ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree i + 2)) * B ⟨d.degree i, p, l⟩) = _
    exact ENNReal.tsum_mul_left
  · rw [mul_zero]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
