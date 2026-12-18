-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceAllocatedEnvelope

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelSlices

/-! # Color slices of positive allocations at a covariance birth -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- Split the common positive child envelope by degree and complete
leg label. Each color sum leaves the incoming ratio factor outside
the slice, for the joint Wick count to absorb with its degree weights. -/
theorem positiveCovarianceColorSlices_of_predecessor
    {D : KernelChart} {r m o : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2))
    (ho : (item5AllocationSlots owner i).length = o + 1)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (κ b C : ℝ) (hb : 0 ≤ b) (hC : ∀ e v w, ‖Y.source j e v w‖ ≤ C)
    (cap : ENNReal) :
    let s := infraredScale D.shell j
    let ζ := 1 + (Y.history j).2
    let P := Y.addressRemainder j
    let T := D.item5PositiveAddressTransport.remainder Y j
    ζ ≠ 0 →
    Env (item5RelativeOccurrenceRow P (T o) F
      (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s s) cap →
    ∃ B : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
      (∑' n, ∑ l, B n l) ≤ cap + ‖ζ‖ₑ *
        (if o = 0 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
          (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0) ∧
      ∀ (d : JetKernelOneStepColorDatum (r + 2))
        (pivot : ∀ t, Fin (d.family.words t).length)
        (c : Fin (r + 2) → Item5InputComponent) (_hc : c i = .regular),
        let a := d.family
        let Z t := Item5ChildAllocation (L := JetLeg) a pivot owner t
        let n := (a.words i).length
        let g := b ^ n / n.factorial * s ^ (-engineeringDimension n (item5AllocationSlots owner i).length)
        ∃ U : Z i → ENNReal,
          (∑' z, U z) ≤ ‖ζ⁻¹ ^ (n / 2)‖ₑ *
            (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then B (d.degree i) l else 0) ∧
          ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx a)
            (z : ∀ t, Z t) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0})
            (mark : Fin h.1.val.toList.length ⊕
              (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length))),
            let α t := (jetKernelOneStepRelativeOccurrence a pivot (fun t => (z t).1) t).1
            let v : Item5BranchRootedLabel a m pivot := ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩
            let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
            Env (fun u p => e * rootedRequestMass X Y j d pivot v F κ τ i keep u p) (U (z i)) := by
  intro s ζ P T hζ hpred
  obtain ⟨M, hM, hpoint⟩ := rootedRequestMass_positiveCovariance_env_of_commonMajorant
    X Y j owner i ho F τ keep κ b C hb hC cap hζ hpred
  refine ⟨fun n l => ∑' p : Item5SourcePlacement (n + 2) o 0, M ⟨n, p, l⟩,
    (item5RelativeSourceSlot_tsum_colorSlices_eq M).trans_le hM, ?_⟩
  intro d pivot c hc a Z n g
  let p := item5BranchChildSourceSlot a pivot owner i ho (d.length i)
  let K := ‖ζ⁻¹ ^ ((d.degree i + 2) / 2)‖ₑ
  let U (z : Z i) := K * (if d.mask i (Prod.fst ∘ z.1.val) then M (p z) else 0)
  refine ⟨U, ?_, ?_⟩
  · have hn : n = d.degree i + 2 := d.length i
    rw [hn]
    exact ENNReal.tsum_mul_left.trans_le (mul_le_mul_right
      (item5BranchChildSourceSlot_tsum_color_eq d pivot owner i ho M).le K)
  · intro π h z x mark α v e
    have hl := relativeOccurrence_childLegs a pivot owner z i
    have hm : (α ∘ (a.words i).get) ∘ Fin.cast (d.length i).symm = (p (z i)).2.2 :=
      congrArg (fun f => f ∘ Fin.cast (d.length i).symm) hl
    have hjet {n n' : ℕ} (h : n = n') (f : Fin n → JetLeg) :
        jetWordOrder f = jetWordOrder (f ∘ Fin.cast h.symm) := by
      subst n'
      rfl
    have hj : jetWordOrder (α ∘ (a.words i).get) = jetWordOrder (p (z i)).2.2 :=
      (hjet (d.length i) _).trans (congrArg (fun f : Fin (d.degree i + 2) → JetLeg => jetWordOrder f) hm)
    have he : e = ENNReal.ofReal (b ^ (d.degree i + 2) / (d.degree i + 2).factorial *
        s ^ (-engineeringDimension (d.degree i + 2) (o + 1)) * s ^ jetWordOrder (p (z i)).2.2) := by
      unfold e g
      rw [ho, hj, show n = d.degree i + 2 from d.length i]
    rw [he]
    exact hpoint d pivot π h mark c hc z x

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
