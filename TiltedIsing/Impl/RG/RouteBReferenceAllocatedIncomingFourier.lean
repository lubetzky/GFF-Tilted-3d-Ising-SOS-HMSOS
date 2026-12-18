-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRootedChild
public import TiltedIsing.Impl.RG.RouteBReferencePreparedEndpoint
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BilinearSector

/-! # Incoming Fourier identities on an ordered allocation fibre -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference

/-- Relative positions and allocated sources at a child whose pivot is a field. -/
abbrev RouteBFieldChildAllocation {r N m : ℕ} (A : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (A.words i).length) (owner : Fin m → Fin r) (i : Fin r) :=
  {z : Fin (A.words i).length → JetLeg × Pt // (z (pivot i)).2 = 0} ×
    ({j : Fin m // owner j = i} → CoefficientRgEdge)

/-- The field-pinned incoming Fourier sum reads directly on the actual
first-field-pinned child fibre. The list of source edges and every
source frequency keep the order induced by the owner allocation. -/
theorem packet9RouteB_allocatedIncoming_hasSum
    {r N m : ℕ} (F : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (F.words i).length) (owner : Fin m → Fin r)
    (i : Fin r) (hf : 2 ≤ (F.words i).length) (hPivot : pivot i = ⟨0, by omega⟩)
    (U : SourceWord → Raw) :
    let f := (F.words i).length
    let l := (item5AllocationSlots owner i).length
    let slots := item5AllocationSlotsEquiv owner i
    ∀ (α : Fin f → Fin 4) (col : Fin l → Fin 3)
      (p : Fin f → ℝ × ℝ) (η : Fin l → ℝ × ℝ) (v : ℂ),
      let s := nativeUVC3LatticeSlots f l hf
      HasSum (fun y : (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+l-1) =>
        let x := y.2.val ∘ s.symm
        let e := fun t => (selectedPatchFourierCoord (x (.inr t)), col t)
        U (List.ofFn e) f (fun t => (α t,y.1 t)) (x ∘ Sum.inl) *
          (jetSymbolPhase α p (x ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
          ∏ t, o4WardSamplingPhase (η t) (rgIntegerDisplacement (x (.inr t)))) v →
      HasSum (fun z : {z : RouteBFieldChildAllocation F pivot owner i //
          (∀ t, (z.1.val t).1.1 = α t) ∧ (∀ t, (z.2 (slots t)).2 = col t)} =>
        let x t := (z.val.1.val t).2
        let a t := (z.val.1.val t).1
        U ((item5AllocationSlots owner i).map z.val.2) f a x *
          (jetSymbolPhase α p x * jetWordMultiplier α (fun t => (a t).2) p) *
          ∏ t, o4WardSamplingPhase (η t) (rgIntegerDisplacement (anchor (z.val.2 (slots t))))) v := by
  intro f l slots α col p η v s hSum
  let A := {z : RouteBFieldChildAllocation F pivot owner i //
    (∀ t, (z.1.val t).1.1 = α t) ∧ (∀ t, (z.2 (slots t)).2 = col t)}
  let E : ((Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+l-1)) ≃ A :=
    { toFun := fun y =>
        let x := y.2.val ∘ s.symm
        ⟨(⟨fun t => ((α t,y.1 t),x (.inl t)), by
            rw [hPivot]
            change y.2.val (s.symm (.inl ⟨0, by omega⟩)) = 0
            rw [← nativeUVC3LatticeSlots_zero f l hf, s.symm_apply_apply]
            exact y.2.property⟩,
          fun t => (selectedPatchFourierCoord (x (.inr (slots.symm t))), col (slots.symm t))),
          fun _ => rfl, fun t => congrArg col (slots.symm_apply_apply t)⟩
      invFun := fun z =>
        (fun t => (z.val.1.val t).1.2,
          ⟨Sum.elim (fun t => (z.val.1.val t).2) (fun t => anchor (z.val.2 (slots t))) ∘ s, by
            rw [Function.comp_apply, nativeUVC3LatticeSlots_zero f l hf, Sum.elim_inl, ← hPivot]
            exact z.val.1.property⟩)
      left_inv := by
        intro y
        refine Prod.ext rfl (Subtype.ext (funext fun t => ?_))
        change Sum.elim (fun t => y.2.val (s.symm (.inl t)))
          (fun t => anchor (selectedPatchFourierCoord (y.2.val (s.symm (.inr (slots.symm (slots t))))),
            col (slots.symm (slots t)))) (s t) = _
        simp only [slots.symm_apply_apply, physicalT2_anchor_coord, physicalT2_flip_coord]
        rcases he : s t with x | x
        · rw [Sum.elim_inl, ← he, s.symm_apply_apply]
        · rw [Sum.elim_inr, ← he, s.symm_apply_apply]
      right_inv := by
        intro z
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          funext t
          change ((α t, (z.val.1.val t).1.2),
            (Sum.elim (fun t => (z.val.1.val t).2) (fun t => anchor (z.val.2 (slots t))) ∘ s)
              (s.symm (.inl t))) = z.val.1.val t
          simp only [Function.comp_apply, s.apply_symm_apply, Sum.elim_inl]
          rw [← z.property.1 t]
        · funext t
          change (selectedPatchFourierCoord ((Sum.elim (fun t => (z.val.1.val t).2)
            (fun t => anchor (z.val.2 (slots t))) ∘ s) (s.symm (.inr (slots.symm t)))),
            col (slots.symm t)) = z.val.2 t
          have hc : (z.val.2 t).2 = col (slots.symm t) := by
            simpa only [slots.apply_symm_apply] using z.property.2 (slots.symm t)
          simp [physicalT2_anchor_coord, physicalT2_flip_coord, ← hc] }
  apply (E.hasSum_iff).mp
  refine hSum.congr_fun fun y => ?_
  let x := y.2.val ∘ s.symm
  let e (t : Fin l) := (selectedPatchFourierCoord (x (.inr t)), col t)
  have hEdges : (item5AllocationSlots owner i).map (E y).val.2 = List.ofFn e := by
    rw [← List.ofFn_getElem_eq_map]
    apply congrArg List.ofFn
    funext t
    change e (slots.symm ((item5AllocationSlots owner i).get t)) = e t
    exact congrArg e (slots.symm_apply_apply t)
  simp only [Function.comp_apply]
  rw [hEdges]
  let M := U (List.ofFn e) f (fun t => (α t,y.1 t)) (x ∘ Sum.inl) *
    (jetSymbolPhase α p (x ∘ Sum.inl) * jetWordMultiplier α y.1 p)
  change M * (∏ t, o4WardSamplingPhase (η t)
    (rgIntegerDisplacement (anchor (e (slots.symm (slots t)))))) =
      M * ∏ t, o4WardSamplingPhase (η t) (rgIntegerDisplacement (x (.inr t)))
  simp only [slots.symm_apply_apply, e, physicalT2_anchor_coord, physicalT2_flip_coord]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
