-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFieldPinnedPlacement
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlanePairing

/-! # The original Fourier tuple in retained-permutation coordinates -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference

/-- The Fourier tuple and internal word enumerate the complete labelled
occurrences once at a fixed retained permutation. The pin is at the
preimage of the first output field. Source colors stay in output order. -/
@[expose] def routeBOrderedFieldOccurrenceEquiv
    {q f m : ℕ} (hf : 2 ≤ f) (α : Fin f → Fin 4) (col : Fin m → Fin 3)
    (π : Equiv.Perm (Fin f)) :
    (((Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+m-1)) × (Fin (q+q) → JetLeg × Pt)) ≃
      {w : (Fin (q+q+f) → JetLeg × Pt) × (Fin m → CoefficientRgEdge) //
        (w.1 (Fin.natAdd (q+q) (π.symm ⟨0, by omega⟩))).2 = 0 ∧
        (∀ i, (w.1 (Fin.natAdd (q+q) i)).1.1 = α (π i)) ∧ (∀ l, (w.2 l).2 = col l)} := by
  let first : Fin f := ⟨0, by omega⟩
  let E := nativeUVC3LatticeSlots f m hf
  refine
    { toFun := fun ((δ,x),z) =>
        let y := x.val ∘ E.symm
        ⟨(jetKernelOneStepOccurrences z (fun i => (α (π i),δ (π i)))
            (fun i => y (.inl (π i))), fun l => item5SourceAt (y (.inr l)) (col l)), ?_⟩
      invFun := fun w =>
        let field (i : Fin f) := w.val.1 (Fin.natAdd (q+q) (π.symm i))
        ((fun i => (field i).1.2,
          ⟨Sum.elim (fun i => (field i).2) (fun l => anchor (w.val.2 l)) ∘ E, ?_⟩),
          w.val.1 ∘ Fin.castAdd f)
      left_inv := ?_
      right_inv := ?_ }
  · refine ⟨?_, fun i => ?_, fun l => rfl⟩
    · simp only [jetKernelOneStepOccurrences, Fin.append_right, Equiv.apply_symm_apply]
      change x.val (E.symm (.inl first)) = 0
      rw [← nativeUVC3LatticeSlots_zero f m hf, E.symm_apply_apply]
      exact x.property
    · simp only [jetKernelOneStepOccurrences, Fin.append_right]
  · rw [Function.comp_apply, nativeUVC3LatticeSlots_zero f m hf, Sum.elim_inl]
    exact w.property.1
  · rintro ⟨⟨δ,x⟩,z⟩
    apply Prod.ext
    · apply Prod.ext
      · funext i
        simp only [jetKernelOneStepOccurrences, Fin.append_right, Equiv.apply_symm_apply]
      · apply Subtype.ext
        funext i
        simp only [Function.comp_apply, jetKernelOneStepOccurrences, Fin.append_right,
          Equiv.apply_symm_apply, item5SourceAt_anchor]
        cases hi : E i with
        | inl j => rw [Sum.elim_inl, ← hi, E.symm_apply_apply]
        | inr l => rw [Sum.elim_inr, ← hi, E.symm_apply_apply]
    · funext i
      simp only [Function.comp_apply, jetKernelOneStepOccurrences, Fin.append_left]
  · intro w
    apply Subtype.ext
    apply Prod.ext
    · funext i
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · simp only [jetKernelOneStepOccurrences, Fin.append_left, Function.comp_apply]
      · simp only [jetKernelOneStepOccurrences, Fin.append_right, Function.comp_apply,
          E.apply_symm_apply, Sum.elim_inl, Equiv.symm_apply_apply]
        exact Prod.ext (Prod.ext (w.property.2.1 k).symm rfl) rfl
    · funext l
      simp only [Function.comp_apply, E.apply_symm_apply, Sum.elim_inr, ← w.property.2.2 l,
        item5SourceAt_reconstruct]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
