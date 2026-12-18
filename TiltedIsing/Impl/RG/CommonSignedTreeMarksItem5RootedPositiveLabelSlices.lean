-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveLabelMajorants

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeFactors
import Mathlib.Tactic

/-! # Color slices of the common relative source majorants -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- A single relative source majorant can be sliced according to the
canonical color of the actual ordered child, with the full degree fixed. -/
theorem item5BranchChildSourceSlot_tsum_color_eq {r m o : ℕ}
    (d : JetKernelOneStepColorDatum r) (pivot : ∀ i, Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin r) (i : Fin r)
    (ho : (item5AllocationSlots owner i).length = o + 1)
    (A : Item5RelativeSourceSlot o → ENNReal) :
    let S := item5BranchChildSourceSlot d.family pivot owner i ho (d.length i)
    (∑' z, if d.mask i (Prod.fst ∘ z.1.val) then A (S z) else 0) =
      ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
        ∑' p : Item5SourcePlacement (d.degree i + 2) o 0, A ⟨d.degree i, p, l⟩ else 0 := by
  intro S
  have hmask (z : Item5ChildAllocation (L := JetLeg) d.family pivot owner i) :
      d.mask i (Prod.fst ∘ z.1.val) ↔ jetKernelOneStepWordColorMask (d.color i) (S z).2.2 := by
    unfold JetKernelOneStepColorDatum.mask jetKernelOneStepWordColorMask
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
  have h := item5BranchChildSourceSlot_tsum_mask_eq_labelSum d.family pivot owner i
    ho (d.length i) (fun _ => Item5AddressFamily.single 0) B
    (jetKernelOneStepWordColorMask (d.color i))
  calc
    _ = ∑' z, if jetKernelOneStepWordColorMask (d.color i) (S z).2.2 then A (S z) else 0 :=
      tsum_congr fun z => if_congr (hmask z) rfl rfl
    _ = _ := by
      simpa only [S, B, Item5AddressFamily.single, tsum_fintype (f := fun _ : Unit => _),
        Fintype.sum_unique] using h

/-- Partition a common majorant over relative source queries into its
complete degree-and-label activities. -/
theorem item5RelativeSourceSlot_tsum_colorSlices_eq {o : ℕ}
    (A : Item5RelativeSourceSlot o → ENNReal) :
    (∑' n : ℕ, ∑ l : Fin (n + 2) → JetLeg,
      ∑' p : Item5SourcePlacement (n + 2) o 0, A ⟨n, p, l⟩) = ∑' x, A x := by
  let B (a : Σ _ : Item5RelativeSourceSlot o, Unit) := A a.1
  have h := item5RelativeSourceSlot_tsum_labelSum_eq (fun _ => Item5AddressFamily.single 0) B
  let E : (Σ _ : Item5RelativeSourceSlot o, Unit) ≃ Item5RelativeSourceSlot o :=
    Equiv.sigmaUnique _ _
  refine (show _ = ∑' a, A (E a) from ?_).trans (E.tsum_eq A)
  simpa only [B, E, Equiv.sigmaUnique_apply, Item5AddressFamily.single, tsum_fintype (f := fun _ : Unit => _),
    Fintype.sum_unique] using h

/-- The running prescribed local uses only the bilinear degree. The
common majorant can therefore carry one factor of the incoming ratio
before the color is chosen, even when the tagged local is absent. -/
theorem item5_relativePreparedLocal_env_of_bilinear_support {D : KernelChart} {j : ℕ}
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (o : ℕ)
    (κ b s C : ℝ) (hΓ : ∀ e v w, ‖Γ e v w‖ ≤ C) :
    ∃ L : Item5RelativeSourceSlot o → ENNReal,
      (∀ v, v.1 ≠ 0 → L v = 0) ∧
      (∀ u (r : Item5RelativeSourceSlot o),
        let p := r.atAnchor u
        r.weight κ b s s u *
          ‖(Item5CenteredState.localState D).prepared H Γ p.word p.degree p.legs p.positions‖ₑ ≤ L r) ∧
      (∑' r, L r) ≤ if o = 0 then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
        (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0 := by
  obtain ⟨L, hL, hsum⟩ := item5_relativePreparedLocal_env_of_activity H Γ o κ b s C hΓ
  let B (r : Item5RelativeSourceSlot o) := if r.1 = 0 then L r else 0
  refine ⟨B, fun r hr => ite_eq_right hr, ?_, ?_⟩
  · intro u r
    by_cases hr : r.1 = 0
    · simpa only [B, hr, ite_true] using hL u r
    · rw [show B r = 0 from ite_eq_right hr]
      rcases r with ⟨n, p, l⟩
      cases n with
      | zero => exact (hr rfl).elim
      | succ n =>
        cases o with
        | zero =>
          let P := item5TranslateSourcePlacement (n + 1 + 2) 0 0 u p
          have hw : (Item5RelativeSourceSlot.atAnchor (⟨n + 1, p, l⟩ :
              Item5RelativeSourceSlot 0) u).word = [P.2.val 0] := by
            change List.ofFn P.2.val = _
            simp only [List.ofFn_succ, List.ofFn_zero]
          dsimp only
          rw [hw, Item5CenteredState.prepared_singleton_localState]
          split_ifs <;>
            simp [sourceLocal, liftBilinear, sourceRGRawSector, Item5RelativeSourceSlot.atAnchor]
        | succ o =>
          have hzero : L ⟨n + 1, p, l⟩ = 0 :=
            le_antisymm ((ENNReal.le_tsum _).trans (hsum.trans_eq (ite_eq_right
              (Nat.succ_ne_zero o)))) zero_le
          exact (hL u _).trans_eq hzero
  · exact (ENNReal.tsum_le_tsum fun r => by unfold B; split_ifs <;> simp).trans hsum

end TiltedIsing.Impl.RG.Packet3
