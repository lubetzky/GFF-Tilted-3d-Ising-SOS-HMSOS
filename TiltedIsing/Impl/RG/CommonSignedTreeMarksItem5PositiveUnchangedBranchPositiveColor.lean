-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchPositiveEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveLabelSlices
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedEmptyLabelSlices

/-! # The allocated positive predecessor in the complete color count -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

/-- A positive allocation can use only the regular component. Its
child request has no sine displacement and its common source-relative
majorant partitions by the complete child label. -/
theorem rootedRequestMass_positive_env_and_colorSum_of_majorant
    {D : KernelChart} {r m o : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (owner : Fin (m + 1) → Fin (r + 2)) (i : Fin (r + 2))
    (ho : (item5AllocationSlots owner i).length = o + 1)
    (F : Item5Cutoff) (κ τ b : ℝ) (keep : List (Option ℕ) → Prop)
    (B : Item5RelativeSourceSlot o → ENNReal) :
    let s := infraredScale D.shell j
    let H : Hist j := fun t => X.history t.val
    let ζ := 1 + KernelChart.z H
    let A (n : ℕ) (l : Fin (n + 2) → JetLeg) :=
      ∑' p : Item5SourcePlacement (n + 2) o 0, B ⟨n, p, l⟩
    (∀ (d : JetKernelOneStepColorDatum (r + 2))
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
      Env (fun u a => e * rootedRequestMass X j d pivot v F κ τ i keep u a)
        (‖ζ⁻¹ ^ ((f + 2) / 2)‖ₑ * (if d.mask i (Prod.fst ∘ (z i).1.val) then B p else 0))) →
    (∑' n, ∑ l, A n l) = (∑' p, B p) ∧
    ∀ (d : JetKernelOneStepColorDatum (r + 2))
      (pivot : ∀ t, Fin (d.family.words t).length)
      (c : Fin (r + 2) → Item5InputComponent) (R : ℝ),
      let a := d.family
      let Z t := Item5ChildAllocation (L := JetLeg) a pivot owner t
      let n := (a.words i).length
      let g := b ^ n / n.factorial * s ^ (-engineeringDimension n (item5AllocationSlots owner i).length)
      ∃ U : Z i → ENNReal,
        (∑' z, U z) ≤ ‖ζ⁻¹ ^ (n / 2)‖ₑ *
          (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A (d.degree i) l else 0) ∧
        ∀ (π : Equiv.Perm (Fin d.external)) (h : ChannelIx a)
          (z : ∀ t, Z t) (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}),
          let α t := (jetKernelOneStepRelativeOccurrence a pivot (fun t => (z t).1) t).1
          let v : Item5UntouchedRootedLabel a m pivot := ⟨π, owner, h, c, z, x⟩
          let e := ENNReal.ofReal (g * s ^ jetWordOrder (α ∘ (a.words i).get))
          let L := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
            (X.source j) ((item5AllocationSlots owner i).map (z i).2) (c i)) i
            (fun t => (α t, 0))).1
          ((∀ t, c t ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner t).map (z t).2)) →
            Env (fun u p => e * rootedRequestMass X j d pivot v F κ τ i keep u p) (U (z i))) ∧
            ENNReal.ofReal (L.elim 1 (fun _ => R)) * U (z i) ≤ U (z i) := by
  intro s H ζ A hmajor
  refine ⟨item5RelativeSourceSlot_tsum_colorSlices_eq B, ?_⟩
  intro d pivot c R a Z n g
  by_cases hc : c i = .regular
  · let p := item5BranchChildSourceSlot a pivot owner i ho (d.length i)
    let C := ‖ζ⁻¹ ^ ((d.degree i + 2) / 2)‖ₑ
    let U (z : Z i) := C * (if d.mask i (Prod.fst ∘ z.1.val) then B (p z) else 0)
    refine ⟨U, ?_, ?_⟩
    · have hn : n = d.degree i + 2 := d.length i
      rw [hn]
      exact ENNReal.tsum_mul_left.trans_le (mul_le_mul_right
        (item5BranchChildSourceSlot_tsum_color_eq d pivot owner i ho B).le C)
    intro π h z x α v e L
    have hL : L = none := by
      simp only [L, hc, Item5CenteredState.component, item5CenteredChild]
    refine ⟨fun _ => ?_, by simp only [hL, Option.elim_none, ENNReal.ofReal_one, one_mul, le_refl]⟩
    have hl := Item5BranchPlacementLabel.relativeOccurrence_childLegs a pivot owner z i
    have hm : (α ∘ (a.words i).get) ∘ Fin.cast (d.length i).symm = (p (z i)).2.2 := by
      exact congrArg (fun f => f ∘ Fin.cast (d.length i).symm) hl
    have hjet {n n' : ℕ} (h : n = n') (f : Fin n → JetLeg) :
        jetWordOrder f = jetWordOrder (f ∘ Fin.cast h.symm) := by
      subst n'
      rfl
    have hjet' : jetWordOrder (α ∘ (a.words i).get) = jetWordOrder (p (z i)).2.2 :=
      (hjet (d.length i) _).trans (congrArg (fun f : Fin (d.degree i + 2) → JetLeg => jetWordOrder f) hm)
    have he : e = ENNReal.ofReal (b ^ (d.degree i + 2) / (d.degree i + 2).factorial *
        s ^ (-engineeringDimension (d.degree i + 2) (o + 1)) * s ^ jetWordOrder (p (z i)).2.2) := by
      unfold e g
      rw [ho, hjet', show n = d.degree i + 2 from d.length i]
    rw [he]
    exact hmajor d pivot π h c hc z x
  · refine ⟨fun _ => 0, by simp, ?_⟩
    intro π h z x α v e L
    refine ⟨fun hsel => ?_, by simp⟩
    have hn : ((item5AllocationSlots owner i).map (z i).2) ≠ [] := by
      intro he
      have hlen := congrArg List.length he
      simp [ho] at hlen
    exact (hc (by simpa [Item5CenteredState.selection, hn] using hsel i)).elim

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
