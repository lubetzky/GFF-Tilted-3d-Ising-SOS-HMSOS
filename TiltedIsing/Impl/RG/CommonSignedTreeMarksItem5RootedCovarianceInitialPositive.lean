-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceAllocatedEnvelope

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelSlices
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialSourceOccurrenceEnvelope
import Mathlib.Tactic

/-! # Positive allocations of an initial covariance birth -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- At shell zero every positive allocation uses the paid initial
source endpoint. Slice its translation-uniform envelope by complete
leg label before summing the covariance birth. -/
theorem initialPositiveCovarianceColorSlices_of_endpointMass
    {D : KernelChart} {r m o : ℕ} (X Y : Item5PrimitivePrefix D)
    (hz : (Y.history 0).2 = 0) (hY : SourceTranslation D.p Y.initial)
    (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2))
    (ho : (item5AllocationSlots owner i).length = o + 1)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    {κ κWide b ρ : ℝ} (hb : 0 ≤ b) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hρ : 0 < ρ)
    (hwide : κ + 12 * τ ≤ κWide) {cap : ENNReal}
    (hcap : item5EndpointMass (Item5Expansion.positiveWords Y.initial) κWide b
      (infraredScale D.shell 0) ρ ≤ cap) :
    let s := infraredScale D.shell 0
    ∃ B : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
      (∑' n, ∑ l, B n l) ≤ (if keep [] then cap / ENNReal.ofReal (ρ ^ (o + 1)) else 0) ∧
      ∀ (d : JetKernelOneStepColorDatum (r + 2))
        (pivot : ∀ t, Fin (d.family.words t).length)
        (c : Fin (r + 2) → Item5InputComponent) (_hc : c i = .regular),
        let a := d.family
        let Z t := Item5ChildAllocation (L := JetLeg) a pivot owner t
        let n := (a.words i).length
        let g := b ^ n / n.factorial * s ^ (-engineeringDimension n (item5AllocationSlots owner i).length)
        ∃ U : Z i → ENNReal,
          (∑' z, U z) ≤ (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then B (d.degree i) l else 0) ∧
          ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx a)
            (z : ∀ t, Z t) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0})
            (mark : Fin h.1.val.toList.length ⊕
              (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length))),
            let α t := (jetKernelOneStepRelativeOccurrence a pivot (fun t => (z t).1) t).1
            let v : Item5BranchRootedLabel a m pivot := ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩
            let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
            Env (fun u p => e * rootedRequestMass X Y 0 d pivot v F κ τ i keep u p) (U (z i)) := by
  intro s
  let P := Y.addressRemainder 0
  let H : Hist 0 := fun k => Y.history k.val
  have hH : KernelChart.z H = 0 := hz
  obtain ⟨R, hR, hRsum⟩ :=
    Y.initialSourceOccurrence_env_of_endpointMass hY hκ hb hρ hτ hwide o F keep hcap
  let M (p : Item5RelativeSourceSlot o) := ∑' k : (P (p.atAnchor 0)).Ix, R ⟨p, k⟩
  have hM : (∑' p, M p) ≤ if keep [] then cap / ENNReal.ofReal (ρ ^ (o + 1)) else 0 :=
    (ENNReal.tsum_sigma' R).symm.trans_le hRsum
  refine ⟨fun n l => ∑' p : Item5SourcePlacement (n + 2) o 0, M ⟨n, p, l⟩,
    (item5RelativeSourceSlot_tsum_colorSlices_eq M).trans_le hM, ?_⟩
  intro d pivot c hc a Z n g
  let p := item5BranchChildSourceSlot a pivot owner i ho (d.length i)
  let U (z : Z i) := if d.mask i (Prod.fst ∘ z.1.val) then M (p z) else 0
  refine ⟨U, (item5BranchChildSourceSlot_tsum_color_eq d pivot owner i ho M).le, ?_⟩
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
    by_cases hm : d.mask i (Prod.fst ∘ (z i).1.val)
    · have hlocal (u : Pt) (r : Item5RelativeSourceSlot o) :
          let q := r.atAnchor u
          r.weight κ b s s u * ‖(Item5CenteredState.localState D).prepared H (Y.source 0)
            q.word q.degree q.legs q.positions‖ₑ ≤ 0 := by
        intro q
        have hn : q.word ≠ [] := by
          have hlen : q.word.length = o + 1 := List.length_ofFn
          intro hz
          rw [hz, List.length_nil] at hlen
          omega
        have heq : (Item5CenteredState.localState D).prepared H (Y.source 0)
            q.word q.degree q.legs q.positions = 0 := by
          cases hw : q.word with
          | nil => exact (hn hw).elim
          | cons f fs =>
            simp only [Item5CenteredState.prepared, Item5CenteredState.localState, hw,
              KernelChart.sourceInput, sourceRGRawNormalize, sourceRGRawAdd, mul_zero,
              ne_eq, not_true_eq_false, false_and, ite_false, add_zero]
        rw [heq, enorm_zero, mul_zero]
      have hh := rootedRequestMass_positiveCovariance_env_of_labelMajorants X Y 0 d pivot owner i
        ho (d.length i) F τ keep κ b hb (fun _ => 0) R hlocal hR π h mark c hc z x
      refine hh.of_le (fun _ _ => le_rfl) ?_
      change (if keep [] then 0 else 0) + ‖(1 + KernelChart.z H)⁻¹ ^ ((d.degree i + 2) / 2)‖ₑ *
        M (p (z i)) ≤ U (z i)
      simp only [hH, add_zero, inv_one, one_pow, enorm_one, one_mul, ite_self, U, hm, ite_true, zero_add, le_refl]
    · refine ⟨fun _ => 0, fun u p₀ => ?_, by simp⟩
      change _ * rootedRequestMass X Y 0 d pivot v F κ τ i keep u p₀ ≤ 0
      rw [rootedRequestMass_eq_zero_of_covarianceMask X Y 0 d pivot v i mark rfl hm F κ τ keep,
        mul_zero]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
