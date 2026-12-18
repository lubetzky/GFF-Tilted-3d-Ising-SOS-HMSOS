-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveAllocatedEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialSourceOccurrenceEnvelope

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelSlices
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveSibling
import Mathlib.Tactic

/-! # Positive children of the initial endpoint comparison -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5ChildRequest

/-- The paid source endpoint bounds the complete label slices of the
selected child and of both chronological sibling sides. The localized
source input vanishes at shell zero. -/
theorem initialPositiveEndpointColorSlices_of_endpointMass
    {D : KernelChart} {r m o : ℕ} (X Y : Item5PrimitivePrefix D)
    (hh : X.history 0 = Y.history 0) (hΓ : X.source 0 = Y.source 0)
    (hz : (X.history 0).2 = 0)
    (hX : SourceTranslation D.p X.initial) (hY : SourceTranslation D.p Y.initial)
    (owner : Fin (m + 1) → Fin (r + 2)) (k i : Fin (r + 2))
    (ho : (item5AllocationSlots owner i).length = o + 1)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    {κ κWide b ρ : ℝ} (hb : 0 ≤ b) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hρ : 0 < ρ)
    (hwide : κ + 12 * τ ≤ κWide) (cap : ENNReal)
    (hcap : if i = k then item5EndpointMass
      (item5Difference (Item5Expansion.positiveWords X.initial) (Item5Expansion.positiveWords Y.initial))
      κWide b (infraredScale D.shell 0) ρ ≤ cap
      else item5EndpointMass (Item5Expansion.positiveWords (if i < k then Y else X).initial)
        κWide b (infraredScale D.shell 0) ρ ≤ cap) :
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
            (z : ∀ t, Z t) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
            let α t := (jetKernelOneStepRelativeOccurrence a pivot (fun t => (z t).1) t).1
            let v : Item5BranchRootedLabel a m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
            let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
            Env (fun u p => e * rootedRequestMass X Y 0 d pivot v F κ τ i keep u p) (U (z i)) := by
  intro s
  let C := if keep [] then cap / ENNReal.ofReal (ρ ^ (o + 1)) else 0
  let H : Hist 0 := fun k => X.history k.val
  have hH : KernelChart.z (fun k : Fin 1 => X.history k.val) = 0 := hz
  suffices hchild : ∃ M : Item5RelativeSourceSlot o → ENNReal, (∑' p, M p) ≤ C ∧
      ∀ (d : JetKernelOneStepColorDatum (r + 2))
        (pivot : ∀ t, Fin (d.family.words t).length)
        (c : Fin (r + 2) → Item5InputComponent), c i = .regular →
        ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx d.family)
          (z : ∀ t, Item5ChildAllocation (L := JetLeg) d.family pivot owner t)
          (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
          let p := item5BranchChildSourceSlot d.family pivot owner i ho (d.length i) (z i)
          let v : Item5BranchRootedLabel d.family m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
          let f := d.degree i + 2
          let e := ENNReal.ofReal (b ^ f / f.factorial *
            s ^ (-engineeringDimension f (o + 1)) * s ^ jetWordOrder p.2.2)
          Env (fun u a => e * rootedRequestMass X Y 0 d pivot v F κ τ i keep u a)
            (if d.mask i (Prod.fst ∘ (z i).1.val) then M p else 0) by
    obtain ⟨M, hM, hpoint⟩ := hchild
    refine ⟨fun n l => ∑' p : Item5SourcePlacement (n + 2) o 0, M ⟨n, p, l⟩,
      (item5RelativeSourceSlot_tsum_colorSlices_eq M).trans_le hM, ?_⟩
    intro d pivot c hc a Z n g
    let p := item5BranchChildSourceSlot a pivot owner i ho (d.length i)
    let U (z : Z i) := if d.mask i (Prod.fst ∘ z.1.val) then M (p z) else 0
    refine ⟨U, (item5BranchChildSourceSlot_tsum_color_eq d pivot owner i ho M).le, ?_⟩
    intro π h z x α v e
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
    exact hpoint d pivot c hc π h z x
  by_cases hi : i = k
  · subst i
    rw [ite_eq_left rfl] at hcap
    have h := rootedRequestMass_positiveMarked_env_of_commonMajorant X Y 0 owner k hh hΓ ho
      F τ keep κ b hb C (X.initialSourceChangeOccurrence_env_of_endpointMass Y hX hY
        hκ hb hρ hτ hwide o F keep hcap)
    obtain ⟨M, hM, hpoint⟩ := h
    refine ⟨M, hM, ?_⟩
    intro d pivot c hc π h z x
    simpa only [hH, add_zero, inv_one, one_pow, enorm_one, one_mul] using hpoint d pivot π h c z x
  · rw [ite_eq_right hi] at hcap
    let side := decide (i < k)
    let P := siblingSide (X.addressRemainder 0) (Y.addressRemainder 0) side
    let T := siblingRelativeTransport X Y 0 side
    have hpred : Env (item5RelativeOccurrenceRow P (T o) F
        (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s s) C := by
      let pred (z : Bool) := Env (item5RelativeOccurrenceRow
        (siblingSide (X.addressRemainder 0) (Y.addressRemainder 0) z)
        (siblingRelativeTransport X Y 0 z o) F
        (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s s) C
      change pred (decide (i < k))
      by_cases hs : i < k
      · rw [ite_eq_left hs] at hcap
        rw [decide_eq_true hs]
        exact Y.initialSourceOccurrence_env_of_endpointMass hY hκ hb hρ hτ hwide o F keep hcap
      · rw [ite_eq_right hs] at hcap
        rw [decide_eq_false hs]
        exact X.initialSourceOccurrence_env_of_endpointMass hX hκ hb hρ hτ hwide o F keep hcap
    obtain ⟨R, hR, hRsum⟩ := hpred
    let M (p : Item5RelativeSourceSlot o) := ∑' a : (P (p.atAnchor 0)).Ix, R ⟨p, a⟩
    refine ⟨M, (ENNReal.tsum_sigma' R).symm.trans_le hRsum, ?_⟩
    have hlocal (u : Pt) (p : Item5RelativeSourceSlot o) :
        let q := p.atAnchor u
        p.weight κ b s s u * ‖(Item5CenteredState.localState D).prepared H (X.source 0)
          q.word q.degree q.legs q.positions‖ₑ ≤ 0 := by
      intro q
      have hw : q.word ≠ [] := by
        have hlen : q.word.length = o + 1 := List.length_ofFn
        intro h
        rw [h, List.length_nil] at hlen
        omega
      have hzero : (Item5CenteredState.localState D).prepared H (X.source 0)
          q.word q.degree q.legs q.positions = 0 := by
        cases h : q.word with
        | nil => exact (hw h).elim
        | cons f fs =>
          simp only [Item5CenteredState.prepared, Item5CenteredState.localState,
            KernelChart.sourceInput, sourceRGRawNormalize, sourceRGRawAdd, mul_zero,
            ne_eq, not_true_eq_false, false_and, ite_false, add_zero]
      rw [hzero, enorm_zero, mul_zero]
    intro d pivot c hc π h z x p v f e
    by_cases hm : d.mask i (Prod.fst ∘ (z i).1.val)
    · have he := rootedRequestMass_positiveSibling_env_of_labelMajorants X Y 0 d pivot owner
        k i hi hh hΓ ho (d.length i) F τ keep κ b hb (fun _ => 0) R hlocal hR π h c hc z x
      simpa only [hH, add_zero, inv_one, one_pow, enorm_one, one_mul, ite_self, zero_add, hm, ite_true] using he
    · refine ⟨fun _ => 0, fun u a => ?_, by simp [hm]⟩
      change e * rootedRequestMass X Y 0 d pivot v F κ τ i keep u a ≤ 0
      rw [rootedRequestMass_eq_zero_of_inheritedMask X Y 0 d pivot v i k rfl hh hΓ hm F κ τ keep, mul_zero]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
