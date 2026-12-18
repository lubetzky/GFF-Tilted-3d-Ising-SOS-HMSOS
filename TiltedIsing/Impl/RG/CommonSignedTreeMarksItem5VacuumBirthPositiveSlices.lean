-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RelativeBirthMajorant
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumChildBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumPositiveColorSlices

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeChildren
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveLabelSlices

/-! # Positive selected-child birth slices of the original scalar cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

/-- The selected, positively allocated child at a scalar birth uses the same
relative majorant for all arities, allocations, colors, and placements.
The degree reserve for the differentiated ratio is kept on the color
slice. The label budget itself is measured at the original weights. -/
theorem vacuumPositiveBirthChild_labelSlices_of_predecessor {D : KernelChart} {r m o : ℕ}
    (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1))
    (ho : (item5AllocationSlots owner i).length = o + 1)
    (F : Item5Cutoff) (κ τ b C : ℝ) (hb : 0 ≤ b)
    (keep : List (Option ℕ) → Prop) {cap : ENNReal} :
    let X := P.replaceBefore Q j
    let Y := P.replaceBefore Q (j + 1)
    let H : Hist j := fun a => X.history a.val
    let K : Hist j := fun a => Y.history a.val
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z K
    let s := infraredScale D.shell j
    let A := X.addressRemainder j
    let T := D.item5PositiveAddressTransport.remainder X j
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    (∀ e v w, ‖Y.source j e v w - X.source j e v w‖ ≤ C) →
    Env (item5RelativeOccurrenceRow A (T o) F w κ b s s) cap →
    ∃ B : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
      (∑' n, ∑ l, B n l) ≤ ENNReal.ofReal (18 * ‖ξ - ζ‖) * cap + ‖ζ‖ₑ *
        (if o = 0 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
          (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0) ∧
      ∀ (d : SourceRGVacuumColorDatum (r + 1)),
        let Z t := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner t
        let n := d.degree i + 2
        ∃ U : Z i → ENNReal,
          (∑' z, U z) ≤
            (ENNReal.ofReal ((17 / 16 : ℝ) ^ n) * ‖ζ⁻¹ ^ (n / 2)‖ₑ) *
              (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then B (d.degree i) l else 0) ∧
          ∀ (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent)
            (_hc : c i = .regular) (u : Pt) (z : ∀ t, Z t)
            (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}),
            let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl i⟩, z, x⟩
            let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
            childRequestWeight S b s * childMass X Y j d u v F κ τ i keep ≤ U (z i) := by
  intro X Y H K ζ ξ s A T w hx hy hmax hΓ hpred
  obtain ⟨B, hB, hpoint⟩ := item5_relativeBirthMajorant_of_predecessor H K
    (X.source j) (Y.source j) A T F τ κ b s C keep hx hy hmax hΓ hpred
  let slice (n : ℕ) (l : Fin (n + 2) → JetLeg) :=
    ∑' p : Item5SourcePlacement (n + 2) o 0, B ⟨n, p, l⟩
  refine ⟨slice, (item5RelativeSourceSlot_tsum_colorSlices_eq B).trans_le hB, ?_⟩
  intro d Z n
  let R := item5BranchChildSourceSlot d.family d.vacuumPivot owner i ho (d.length i)
  let V := ENNReal.ofReal ((17 / 16 : ℝ) ^ n) * ‖ζ⁻¹ ^ (n / 2)‖ₑ
  let U (z : Z i) := V * (if d.mask i (Prod.fst ∘ z.1.val) then B (R z) else 0)
  refine ⟨U, ?_, ?_⟩
  · rw [show (∑' z, U z) =
        V * ∑' z, if d.mask i (Prod.fst ∘ z.1.val) then B (R z) else 0
      from ENNReal.tsum_mul_left, tsum_positiveAllocation_mask_eq_colorSlice d owner i ho B]
  intro h c hc u z x v S
  let p := R (z i)
  let y := item5BranchChildSourceAnchor owner i ho (z i).2 (item5BranchAbsolutePivot u z x i)
  let W := ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s S.endpointPositions)))
  let q := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
  let L (J : Hist j) Γ := (Item5CenteredState.localState D).childPart
    J Γ S.word (c i) d.family d.mask i q.1 (.inr ())
  let value (J : Hist j) Γ (S : Item5RemainderSlot) :=
    (Item5CenteredState.localState D).prepared J Γ S.word S.degree S.legs S.positions
  have hS : S = p.atAnchor y :=
    (item5PinnedBranchEquiv_symm_childSlot d.family d.vacuumPivot owner u z x i).symm.trans
      (item5PinnedBranchEquiv_symm_inheritedSourceSlot d.family d.vacuumPivot owner i ho
        (d.length i) u z x)
  have hw : S.word ≠ [] := by
    have hl : (p.atAnchor y).word.length = o + 1 := List.length_ofFn
    rw [← hS] at hl
    intro he
    rw [he, List.length_nil] at hl
    exact Nat.succ_ne_zero o hl.symm
  have hL (J : Hist j) Γ : L J Γ = if d.mask i S.legs then value J Γ S else 0 := by
    let S₀ := item5PinnedBranchChildRequest d.family owner q i
    have hslot : S₀ = S := item5PinnedBranchEquiv_symm_childSlot d.family d.vacuumPivot owner u z x i
    have hlegs : S₀.legs = S.legs := eq_of_heq (show HEq S₀.legs S.legs from hslot ▸ HEq.rfl)
    unfold L
    rw [hc, Item5CenteredState.childPart_local_regular J Γ S.word hw]
    change (if d.mask i S₀.legs then (Item5CenteredState.localState D).prepared J Γ
      S.word S₀.degree S₀.legs S₀.positions else 0) = _
    have hval := congrArg (fun slot : Item5RemainderSlot =>
      (Item5CenteredState.localState D).prepared J Γ S.word slot.degree slot.legs slot.positions) hslot
    exact if_congr (iff_of_eq (congrArg (d.mask i) hlegs)) hval rfl
  have hweight : p.weight κ b s s y = childRequestWeight S b s * W :=
    weight_eq_childRequestWeight_mul_cover d owner i ho u z x κ b s hb
      (div_pos D.shell.dStar.property (by positivity))
  have hd : S.degree = n := d.length i
  have hl : S.legs = Prod.fst ∘ (z i).1.val := rfl
  change childRequestWeight S b s * childMass X Y j d u ⟨owner, ⟨h, c, .inl i⟩, z, x⟩ F κ τ i keep ≤ _
  rw [childMass_at_birth_eq_local_add_ratio P Q j d owner h c i z x u F κ τ keep]
  change childRequestWeight S b s * (W * ((if keep [] then ‖L K (Y.source j) - L H (X.source j)‖ₑ else 0) +
    if c i = .regular ∧ d.mask i S.legs then
      ‖ξ⁻¹ ^ (S.degree / 2) - ζ⁻¹ ^ (S.degree / 2)‖ₑ * (A S).cutoffMass F w else 0)) ≤ _
  rw [hL, hL, ← mul_assoc, ← hweight]
  by_cases hm : d.mask i S.legs
  · have hmask : d.mask i (Prod.fst ∘ (z i).1.val) := hl ▸ hm
    simp only [hc, hm, hmask, true_and, ite_true, U]
    have hn : p.1 + 2 = n := (congrArg Item5RemainderSlot.degree hS).symm.trans hd
    rw [hd, hS]
    simpa only [hn, V, p, value] using hpoint y p
  · simp [hm, hc, U, ← hl]

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
