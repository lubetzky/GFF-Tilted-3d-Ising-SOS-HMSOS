-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumPositiveSibling

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveLabelSlices
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumEngineering
import Mathlib.Tactic

/-! # Complete color slices of the positive vacuum child majorant -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

/-- The map from a positive allocation to its relative source query
is onto the relevant degree slice and preserves the original mask.
Consequently the common majorant can be summed against the vacuum
color partition without paying for a second copy of any label. -/
theorem tsum_positiveAllocation_mask_eq_colorSlice {r m o : ℕ}
    (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1))
    (ho : (item5AllocationSlots owner i).length = o + 1)
    (A : Item5RelativeSourceSlot o → ENNReal) :
    let S := item5BranchChildSourceSlot d.family d.vacuumPivot owner i ho (d.length i)
    (∑' z, if d.mask i (Prod.fst ∘ z.1.val) then A (S z) else 0) =
      ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        ∑' p : Item5SourcePlacement (d.degree i + 2) o 0, A ⟨d.degree i, p, l⟩ else 0 := by
  intro S
  have hmask (z : Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i) :
      d.mask i (Prod.fst ∘ z.1.val) ↔ jetKernelOneStepWordColorMask (d.color i) (S z).2.2 := by
    unfold SourceRGVacuumColorDatum.mask jetKernelOneStepWordColorMask
    change (∀ j, _) ↔ ∀ k, (((z.1.val (Fin.cast (d.length i).symm k)).1).1.val % 2 = 0 ↔
      d.color i k = true)
    constructor
    · intro h k
      simpa only [Fin.cast_cast, Fin.cast_eq_self, Function.comp_apply] using
        (h (Fin.cast (d.length i).symm k))
    · intro h j
      simpa only [Fin.cast_cast, Fin.cast_eq_self, Function.comp_apply] using
        (h (Fin.cast (d.length i) j))
  let B (a : Σ _ : Item5RelativeSourceSlot o, Unit) := A a.1
  have h := item5BranchChildSourceSlot_tsum_mask_eq_labelSum d.family d.vacuumPivot owner i
    ho (d.length i) (fun _ => Item5AddressFamily.single 0) B
    (jetKernelOneStepWordColorMask (d.color i))
  calc
    _ = ∑' z, if jetKernelOneStepWordColorMask (d.color i) (S z).2.2 then A (S z) else 0 :=
      tsum_congr fun z => if_congr (hmask z) rfl rfl
    _ = _ := by
      simpa only [S, B, Item5AddressFamily.single, tsum_fintype (f := fun _ : Unit => _),
        Fintype.sum_unique] using h

/-- A regular positive child has no displacement factor. Its incoming
normalization splits into the degree weight, the assigned source power
and the jet costs of its contracted slots. -/
theorem childRequestWeight_eq_degree_mul_legCosts {r m : ℕ}
    (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (u : Pt)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}) (i : Fin (r + 1))
    (b s R : ℝ) (hs : 0 < s) :
    let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
    childRequestWeight S b s =
      ENNReal.ofReal (sineBranchDegreeWeight b s S.degree * s ^ S.word.length *
        ∏ k, item5CenteredLegCost R s none (S.legs k)) := by
  intro S
  have hscale : s ^ (-engineeringDimension S.degree S.word.length) =
      s ^ ((S.degree : ℝ) / 2 - 2) * s ^ S.word.length := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hs]
    congr 1
    unfold engineeringDimension
    ring
  unfold childRequestWeight sineBranchDegreeWeight
  simp only [item5CenteredLegCost, Option.elim_none, one_mul, Finset.prod_pow_eq_pow_sum]
  rw [hscale, jetWordOrder]
  congr 1
  ring

/-- At any positive allocated order, choose the complete label array
before the canonical vacuum color. The selected case reads the marked
predecessor, while an untouched sibling reads the ordered side of the
same switch. The latter can supply the required ordinary tag. -/
theorem inheritedPositiveChild_labelSlices_of_predecessor {D : KernelChart} {r m o : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (owner : Fin (m + 1) → Fin (r + 1))
    (k i : Fin (r + 1)) (ho : (item5AllocationSlots owner i).length = o + 1)
    (hH : Y.history j = X.history j)
    (hΓ : Y.source j = X.source j)
    (F : Item5Cutoff) (κ τ b C : ℝ) (hb : 0 ≤ b)
    (hC : ∀ e v w, ‖X.source j e v w‖ ≤ C)
    (keep : List (Option ℕ) → Prop) {cap : ENNReal} :
    let s := infraredScale D.shell j
    let ζ := 1 + KernelChart.z (fun t : Fin (j + 1) => X.history t.val)
    let marked := X.addressRemainderChange Y j
    let T := D.item5PositiveAddressTransport.marked X Y j
    let side := decide (i < k)
    let sibling := Item5ChildRequest.siblingSide (X.addressRemainder j) (Y.addressRemainder j) side
    let K := Item5BranchPlacementLabel.siblingRelativeTransport X Y j side
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    ζ ≠ 0 →
    (i = k → Env (item5RelativeOccurrenceRow marked (T o) F w κ b s s) cap) →
    (i ≠ k → Env (item5RelativeOccurrenceRow sibling (K o) F w κ b s s) cap) →
    ∃ A : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
      (∑' n, ∑ l, A n l) ≤ cap +
        (if i ≠ k ∧ o = 0 ∧ keep [] then ‖ζ‖ₑ *
          ((Fintype.card (Fin 2 → JetLeg) : ENNReal) * (3 * ENNReal.ofReal (b ^ 2 / 2 * C)))
        else 0) ∧
      ∀ (d : SourceRGVacuumColorDatum (r + 1)),
        let Z t := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner t
        ∃ U : Z i → ENNReal,
          (∑' z, U z) ≤ ‖ζ⁻¹ ^ ((d.degree i + 2) / 2)‖ₑ *
            (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A (d.degree i) l else 0) ∧
          ∀ (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent)
            (_hc : c i = .regular) (u : Pt) (z : ∀ t, Z t)
            (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}),
            let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
            let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
            childRequestWeight S b s * childMass X Y j d u v F κ τ i keep ≤ U (z i) := by
  intro s ζ marked T side sibling K w hζ hmarked hsibling
  let localCap := (Fintype.card (Fin 2 → JetLeg) : ENNReal) * (3 * ENNReal.ofReal (b ^ 2 / 2 * C))
  let total := cap + if i ≠ k ∧ o = 0 ∧ keep [] then ‖ζ‖ₑ * localCap else 0
  have hmajor : ∃ B : Item5RelativeSourceSlot o → ENNReal, (∑' p, B p) ≤ total ∧
      ∀ (d : SourceRGVacuumColorDatum (r + 1)) (h : ChannelIx d.family)
        (c : Fin (r + 1) → Item5InputComponent), c i = .regular →
        ∀ (u : Pt)
          (z : (t : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner t)
          (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}),
          let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
          let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
          let P := item5BranchChildSourceSlot d.family d.vacuumPivot owner i ho (d.length i) (z i)
          childRequestWeight S b s * childMass X Y j d u v F κ τ i keep ≤
            if d.mask i S.legs then ‖ζ⁻¹ ^ (S.degree / 2)‖ₑ * B P else 0 := by
    by_cases hik : i = k
    · subst k
      obtain ⟨B, hB, henv⟩ := childMass_inheritedPositive_le_of_predecessor
        X Y j owner i ho hH hΓ F κ τ b hb keep (hmarked rfl)
      refine ⟨B, hB.trans (by simp [total]), ?_⟩
      intro d h c hc u z x
      simpa only [hc, true_and] using henv d h c u z x
    · obtain ⟨B, hB, henv⟩ := childMass_inheritedPositiveSibling_le_of_predecessor
        X Y j owner k i hik ho hH hΓ F κ τ b C hb hC keep hζ (hsibling hik)
      refine ⟨B, hB.trans_eq ?_, henv⟩
      by_cases ht : o = 0 ∧ keep [] <;> simp [total, hik, ht, localCap, ζ]
  obtain ⟨B, hB, henv⟩ := hmajor
  let A (n : ℕ) (l : Fin (n + 2) → JetLeg) := ∑' p : Item5SourcePlacement (n + 2) o 0, B ⟨n, p, l⟩
  refine ⟨A, (item5RelativeSourceSlot_tsum_colorSlices_eq B).trans_le hB, ?_⟩
  intro d Z
  let P := item5BranchChildSourceSlot d.family d.vacuumPivot owner i ho (d.length i)
  let N := ‖ζ⁻¹ ^ ((d.degree i + 2) / 2)‖ₑ
  let U (z : Z i) := N * (if d.mask i (Prod.fst ∘ z.1.val) then B (P z) else 0)
  refine ⟨U, ?_, ?_⟩
  · rw [show (∑' z, U z) = N * ∑' z, if d.mask i (Prod.fst ∘ z.1.val) then B (P z) else 0
      from ENNReal.tsum_mul_left, tsum_positiveAllocation_mask_eq_colorSlice d owner i ho B]
  · intro h c hc u z x v S
    have hd : S.degree = d.degree i + 2 := d.length i
    have hl : S.legs = Prod.fst ∘ (z i).1.val := rfl
    have hpoint := henv d h c hc u z x
    change childRequestWeight S b s * childMass X Y j d u v F κ τ i keep ≤
      if d.mask i S.legs then ‖ζ⁻¹ ^ (S.degree / 2)‖ₑ * B (P (z i)) else 0 at hpoint
    have hnorm : ‖ζ⁻¹ ^ (S.degree / 2)‖ₑ = N := congrArg (fun n : ℕ => ‖ζ⁻¹ ^ (n / 2)‖ₑ) hd
    rw [hnorm, hl] at hpoint
    exact hpoint.trans_eq (by unfold U; split_ifs <;> simp)

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
