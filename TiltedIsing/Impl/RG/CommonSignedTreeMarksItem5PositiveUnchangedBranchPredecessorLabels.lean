-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchPositiveColor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchPositiveMajorant
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchEmptyEnvelope

/-! # Child label arrays from the original inherited predecessors -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

open Item5BranchPlacementLabel (emptyChildLabelMass)

/-- Bound one assigned child in the rooted inherited branch directly
from its earlier occurrence envelope or ordinary joined mass. The
array is chosen before the canonical color and its positive-source
part carries the running singleton only on the untouched side. -/
theorem untouchedChildLabelSlices_of_predecessor
    {D : KernelChart} {r m : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2))
    (c : Fin (r + 2) → Item5InputComponent)
    (F : Item5Cutoff) (κ τ b R C : ℝ) (hb : 0 < b) (hR : 0 ≤ R)
    (hC : ∀ e v w, ‖X.source (j + 1) e v w‖ ≤ C)
    (keep : List (Option ℕ) → Prop) (pred : ENNReal) :
    let s := infraredScale D.shell (j + 1)
    let H : Hist (j + 1) := fun t => X.history t.val
    let ζ := 1 + KernelChart.z H
    let k := owner 0
    let l := (item5AllocationSlots owner i).length
    let empty := if c i ∈ Item5CenteredState.selection D (j + 1) [] then
      ∑' n, ∑ α, emptyChildLabelMass X X j F κ τ b R keep k i (c i) n α else 0
    let positive := if c i = .regular then
      pred + if l = 1 ∧ keep [] then ‖ζ‖ₑ *
        ((Fintype.card (Fin 2 → JetLeg) : ENNReal) * (3 * ENNReal.ofReal (b ^ 2 / 2 * C)))
        else 0
      else 0
    let P := X.addressRemainder (j + 1)
    let S := D.item5PositiveAddressTransport.remainder X (j + 1)
    ζ ≠ 0 →
    (l = 0 → Item5OrdinaryRow.mass
      (X.inheritedOrdinaryRegularRows X (j + 1) F τ keep k i) κ b s s < ⊤) →
    (l = 0 → D.loc = .taylor →
      Item5OrdinaryRow.mass (fun v => X.inheritedTaylorChild X (j + 1) F τ keep k i
        (v.1 + 1) v.2.1 v.2.2.val) κ b s s < ⊤) →
    (∀ o, l = o + 1 → Env (item5RelativeOccurrenceRow P (S o) F
      (Item5AddressFamily.allSegmentsWeight D τ keep) κ b s s) pred) →
    ∃ B : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
      (∑' n, ∑ α, B n α) ≤ (if l = 0 then empty else positive) ∧
      ∀ (d : JetKernelOneStepColorDatum (r + 2))
        (pivot : ∀ t, Fin (d.family.words t).length),
        let a := d.family
        let Z t := Item5ChildAllocation (L := JetLeg) a pivot owner t
        let n := (a.words i).length
        let g := b ^ n / n.factorial * s ^ (-engineeringDimension n l)
        ∃ U U' : Z i → ENNReal,
          (∑' z, U' z) ≤ ‖ζ⁻¹ ^ (n / 2)‖ₑ *
            (∑ α, if jetKernelOneStepWordColorMask (d.color i) α then B (d.degree i) α else 0) ∧
          ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx a)
            (z : ∀ t, Z t) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
            let α t := (jetKernelOneStepRelativeOccurrence a pivot (fun t => (z t).1) t).1
            let v : Item5UntouchedRootedLabel a m pivot := ⟨π, owner, h, c, z, x⟩
            let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
            let L := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
              (X.source (j + 1)) ((item5AllocationSlots owner i).map (z i).2) (c i)) i
              (fun t => (α t, 0))).1
            ((∀ t, c t ∈ Item5CenteredState.selection D (j + 1) ((item5AllocationSlots owner t).map (z t).2)) →
              Env (fun u p => e * rootedRequestMass X (j + 1) d pivot v F κ τ i keep u p) (U (z i))) ∧
              ENNReal.ofReal (L.elim 1 (fun _ => R)) * U (z i) ≤ U' (z i) := by
  intro s H ζ k l empty positive P S hζ hreg hTaylor hpred
  by_cases hzero : l = 0
  · have hi : item5AllocationSlots owner i = [] := List.length_eq_zero_iff.mp hzero
    have hik : i ≠ k := by
      intro h
      have hm : ∃ t : Fin (m + 1), owner t = i := ⟨0, h.symm⟩
      obtain ⟨t, ht⟩ := hm
      have hmem := item5AllocationSlots_mem owner i
        (⟨t, ht⟩ : {t : Fin (m + 1) // owner t = i})
      rw [hi] at hmem
      exact List.not_mem_nil hmem
    rw [ite_eq_left hzero]
    by_cases hc : c i ∈ Item5CenteredState.selection D (j + 1) []
    · refine ⟨emptyChildLabelMass X X j F κ τ b R keep k i (c i), (ite_eq_left hc).symm.le, ?_⟩
      intro d pivot a Z n g
      obtain ⟨U, U', hU, hsum⟩ := rootedRequestMass_empty_env_and_colorSum_of_regularMass
        X j d pivot owner k i hik hi c hc F κ τ b R hb hR keep hζ (hreg hzero) (hTaylor hzero)
      refine ⟨U, U', hsum, ?_⟩
      intro π h z x α v e L
      have hL : L = (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
          (X.source (j + 1)) [] (c i)) i (fun t => (α t, 0))).1 := by simp only [L, hi, List.map_nil]
      have he : e = ENNReal.ofReal (sineBranchDegreeWeight b s n *
          s ^ jetWordOrder (α ∘ (a.words i).get)) := by
        unfold e g sineBranchDegreeWeight engineeringDimension
        rw [hzero]
        ring_nf
      rw [he, hL]
      exact ⟨fun _ => (hU π h z x).1, (hU π h z x).2⟩
    · refine ⟨fun _ _ => 0, by simp, ?_⟩
      intro d pivot a Z n g
      refine ⟨fun _ => 0, fun _ => 0, by simp, ?_⟩
      intro π h z x α v e L
      refine ⟨fun hsel => ?_, by simp⟩
      exact (hc (by simpa only [hi, List.map_nil] using hsel i)).elim
  · rw [ite_eq_right hzero]
    obtain ⟨o, ho⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    by_cases hc : c i = .regular
    · have hmajor : ∃ B : Item5RelativeSourceSlot o → ENNReal,
          (∑' p, B p) ≤ positive ∧
          ∀ (d : JetKernelOneStepColorDatum (r + 2))
            (pivot : ∀ t, Fin (d.family.words t).length)
            (π : Equiv.Perm (Fin d.external)) (h : ChannelIx d.family)
            (c : Fin (r + 2) → Item5InputComponent) (_hc : c i = .regular)
            (z : ∀ t, Item5ChildAllocation (L := JetLeg) d.family pivot owner t)
            (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
            let f := d.degree i
            let v : Item5UntouchedRootedLabel d.family m pivot := ⟨π, owner, h, c, z, x⟩
            let p := item5BranchChildSourceSlot d.family pivot owner i ho (d.length i) (z i)
            let e := ENNReal.ofReal (b ^ (f + 2) / (f + 2).factorial *
              s ^ (-engineeringDimension (f + 2) (o + 1)) * s ^ jetWordOrder p.2.2)
            Env (fun u a => e * rootedRequestMass X (j + 1) d pivot v F κ τ i keep u a)
              (‖ζ⁻¹ ^ ((f + 2) / 2)‖ₑ * (if d.mask i (Prod.fst ∘ (z i).1.val) then B p else 0)) := by
        obtain ⟨B, hB, henv⟩ := rootedRequestMass_positive_env_of_commonMajorant
          X (j + 1) owner i ho F τ keep κ b C hb.le hC pred hζ (hpred o ho)
        refine ⟨B, hB.trans_eq ?_, henv⟩
        by_cases ht : o = 0 ∧ keep [] <;> simp [positive, hc, ho, ht, ζ, H]
      obtain ⟨B, hB, henv⟩ := hmajor
      obtain ⟨hpartition, hU⟩ := rootedRequestMass_positive_env_and_colorSum_of_majorant
        X (j + 1) owner i ho F κ τ b keep B henv
      refine ⟨fun n α => ∑' p : Item5SourcePlacement (n + 2) o 0, B ⟨n, p, α⟩,
        hpartition.trans_le hB, ?_⟩
      intro d pivot a Z n g
      obtain ⟨U, hm, hu⟩ := hU d pivot c R
      exact ⟨U, U, hm, hu⟩
    · refine ⟨fun _ _ => 0, by simp, ?_⟩
      intro d pivot a Z n g
      refine ⟨fun _ => 0, fun _ => 0, by simp, ?_⟩
      intro π h z x α v e L
      refine ⟨fun hsel => ?_, by simp⟩
      have hword : ((item5AllocationSlots owner i).map (z i).2) ≠ [] := by
        intro hnil
        exact hzero (by simpa only [List.length_map, List.length_nil] using congrArg List.length hnil)
      exact (hc (by simpa [Item5CenteredState.selection, hword] using hsel i)).elim

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
