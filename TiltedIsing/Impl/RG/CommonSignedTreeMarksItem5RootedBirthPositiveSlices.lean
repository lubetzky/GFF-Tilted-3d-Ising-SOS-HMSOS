-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthPositiveLabels
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveColorSlices

/-! # Eligible color slices for the positively allocated selected birth child -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- Place the selected positive-source birth in the canonical color
count. Its normalization allowance stays on the fixed color, while
the summed label array keeps the activity cap at the original weights. -/
theorem positiveBirthChildLabelSlices_of_predecessor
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
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    (∀ e v w, ‖Y.source j e v w - X.source j e v w‖ ≤ C) →
    Env (item5RelativeOccurrenceRow A (T o) F
      (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s s) cap →
    ∃ B : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
      (∑' n, ∑ α, B n α) ≤ ENNReal.ofReal (18 * ‖ξ - ζ‖) * cap + ‖ζ‖ₑ *
        (if o = 0 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
          (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0) ∧
      ∀ (d : JetKernelOneStepColorDatum (r + 2))
        (pivot : ∀ i, Fin (d.family.words i).length)
        (c : Fin (r + 2) → Item5InputComponent) (M : ℝ),
        let a := d.family
        let Z i := Item5ChildAllocation (L := JetLeg) a pivot owner i
        let n := (a.words k).length
        let g := b ^ n / n.factorial * s ^ (-engineeringDimension n (item5AllocationSlots owner k).length)
        ∃ U : Z k → ENNReal,
          (∑' z, U z) ≤ ‖ζ⁻¹ ^ (n / 2)‖ₑ * (ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree k + 2)) *
            ∑ l, if jetKernelOneStepWordColorMask (d.color k) l then B (d.degree k) l else 0) ∧
          ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx a)
            (z : ∀ i, Z i) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
            let α i := (jetKernelOneStepRelativeOccurrence a pivot (fun i => (z i).1) i).1
            let v : Item5BranchRootedLabel a m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
            let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words k).get))
            let L := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
              (X.source j) ((item5AllocationSlots owner k).map (z k).2) (c k)) k
              (fun i => (α i, 0))).1
            ((∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2)) →
              Env (fun u p => e * rootedRequestMass X Y j d pivot v F κ τ k keep u p) (U (z k))) ∧
              ENNReal.ofReal (L.elim 1 (fun _ => M)) * U (z k) ≤ U (z k) := by
  intro X Y H K ζ ξ s A T hx hy hmax hΓ hpred
  obtain ⟨B, hB, hprice⟩ := rootedRequestMass_positiveBirth_env_of_predecessor P Q j owner k ho
    F τ keep κ b C hb cap hx hy hmax hΓ hpred
  let B' (p : Item5RelativeSourceSlot o) := ENNReal.ofReal ((17 / 16 : ℝ) ^ (p.1 + 2)) * B p
  let slice (n : ℕ) (l : Fin (n + 2) → JetLeg) :=
    ∑' p : Item5SourcePlacement (n + 2) o 0, B ⟨n, p, l⟩
  have hscaled (d : JetKernelOneStepColorDatum (r + 2))
      (pivot : ∀ i, Fin (d.family.words i).length)
      (π : Equiv.Perm (Fin d.external)) (h : ChannelIx d.family)
      (c : Fin (r + 2) → Item5InputComponent) (hc : c k = .regular)
      (z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family pivot owner i)
      (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}) :
      let f := d.degree k
      let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
      let p := item5BranchChildSourceSlot d.family pivot owner k ho (d.length k) (z k)
      let e := ENNReal.ofReal (b ^ (f + 2) / (f + 2).factorial *
        s ^ (-engineeringDimension (f + 2) (o + 1)) * s ^ jetWordOrder p.2.2)
      Env (fun u a => e * rootedRequestMass X Y j d pivot v F κ τ k keep u a)
        (‖ζ⁻¹ ^ ((f + 2) / 2)‖ₑ * (if d.mask k (Prod.fst ∘ (z k).1.val) then B' p else 0)) := by
    intro f v p e
    refine (hprice d pivot π h c hc z x).of_le (fun _ _ => le_rfl) ?_
    let C := ENNReal.ofReal ((17 / 16 : ℝ) ^ (f + 2))
    let N := ‖ζ⁻¹ ^ ((f + 2) / 2)‖ₑ
    let mask := d.mask k (Prod.fst ∘ (z k).1.val)
    change (C * N) * (if mask then B p else 0) ≤ N * (if mask then C * B p else 0)
    by_cases hm : mask
    · rw [ite_eq_left hm, ite_eq_left hm, mul_comm C N, mul_assoc]
    · rw [ite_eq_right hm, ite_eq_right hm, mul_zero, mul_zero]
  obtain ⟨_, hcolors⟩ := rootedRequestMass_positive_env_and_colorSum_of_majorant X Y j owner k k ho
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
  · change (∑' p : Item5SourcePlacement (d.degree k + 2) o 0,
      ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree k + 2)) * B ⟨d.degree k, p, l⟩) = _
    exact ENNReal.tsum_mul_left
  · rw [mul_zero]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
