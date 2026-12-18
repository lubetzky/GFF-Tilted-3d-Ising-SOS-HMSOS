-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumCovariancePositive
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumPositiveColorSlices

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveLabelSlices

/-! # Complete label sums for the positive new-side covariance child -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

/-- Collect the common new-side majorant by degree and labels before choosing
the vacuum color, keeping the original color mask and source-word allocation. -/
theorem covariancePositiveChild_labelSlices_of_predecessor {D : KernelChart} {r m o : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (owner : Fin (m + 1) → Fin (r + 1))
    (i : Fin (r + 1)) (ho : (item5AllocationSlots owner i).length = o + 1)
    (F : Item5Cutoff) (κ τ b C : ℝ) (hb : 0 ≤ b)
    (hC : ∀ e v w, ‖Y.source j e v w‖ ≤ C)
    (keep : List (Option ℕ) → Prop) {cap : ENNReal} :
    let s := infraredScale D.shell j
    let ζ := 1 + KernelChart.z (fun t : Fin (j + 1) => Y.history t.val)
    let A := Y.addressRemainder j
    let T := D.item5PositiveAddressTransport.remainder Y j
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    ζ ≠ 0 → Env (item5RelativeOccurrenceRow A (T o) F w κ b s s) cap →
    ∃ A : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
      (∑' n, ∑ l, A n l) ≤ cap + ‖ζ‖ₑ *
        (if o = 0 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
          (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0) ∧
      ∀ (d : SourceRGVacuumColorDatum (r + 1)),
        let Z t := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner t
        ∃ U : Z i → ENNReal,
          (∑' z, U z) ≤ ‖ζ⁻¹ ^ ((d.degree i + 2) / 2)‖ₑ *
            (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A (d.degree i) l else 0) ∧
          ∀ (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent)
            (_hc : c i = .regular) (u : Pt) (z : ∀ t, Z t)
            (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
            (k : Fin h.1.val.toList.length ⊕
              (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length))),
            let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inr k⟩, z, x⟩
            let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
            childRequestWeight S b s * childMass X Y j d u v F κ τ i keep ≤ U (z i) := by
  intro s ζ A T w hζ hEnv
  obtain ⟨B, hB, henv⟩ :=
    childMass_covariancePositive_le_of_predecessor X Y j owner i ho F κ τ b C hb hC keep hζ hEnv
  let slices (n : ℕ) (l : Fin (n + 2) → JetLeg) := ∑' p : Item5SourcePlacement (n + 2) o 0, B ⟨n, p, l⟩
  refine ⟨slices, (item5RelativeSourceSlot_tsum_colorSlices_eq B).trans_le hB, ?_⟩
  intro d Z
  let P := item5BranchChildSourceSlot d.family d.vacuumPivot owner i ho (d.length i)
  let N := ‖ζ⁻¹ ^ ((d.degree i + 2) / 2)‖ₑ
  let U (z : Z i) := N * (if d.mask i (Prod.fst ∘ z.1.val) then B (P z) else 0)
  refine ⟨U, ?_, ?_⟩
  · rw [show (∑' z, U z) = N * ∑' z, if d.mask i (Prod.fst ∘ z.1.val) then B (P z) else 0
      from ENNReal.tsum_mul_left, tsum_positiveAllocation_mask_eq_colorSlice d owner i ho B]
  · intro h c hc u z x k v S
    have hd : S.degree = d.degree i + 2 := d.length i
    have hl : S.legs = Prod.fst ∘ (z i).1.val := rfl
    have hpoint := henv d h c hc u z x k
    change childRequestWeight S b s * childMass X Y j d u v F κ τ i keep ≤
      if d.mask i S.legs then ‖ζ⁻¹ ^ (S.degree / 2)‖ₑ * B (P (z i)) else 0 at hpoint
    have hnorm : ‖ζ⁻¹ ^ (S.degree / 2)‖ₑ = N := congrArg (fun n : ℕ => ‖ζ⁻¹ ^ (n / 2)‖ₑ) hd
    rw [hnorm, hl] at hpoint
    exact hpoint.trans_eq (by unfold U; split_ifs <;> simp)

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
