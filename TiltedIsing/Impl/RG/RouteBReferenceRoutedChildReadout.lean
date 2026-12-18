-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceExactMatchingIntegral
public import TiltedIsing.Impl.RG.RouteBReferenceAllocatedIncomingFourier
import all TiltedIsing.Impl.RG.RouteBReferenceVacuumRoutingPhase

/-! # Incoming symbols evaluated on the actual rooted child allocations -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The routed incoming symbol uses the exact child fibre of the
prepared lattice Fourier sum. Local source momenta follow the
original allocation order, and the same jets are summed in both. -/
theorem packet9RouteB_routedChildSymbol_eq_of_allocatedIncoming
    {r q n m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+n))
    (pivot : (i : Fin r) → Fin (A.words i).length) (owner : Fin m → Fin r)
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) (α : Fin n → Fin 4)
    (u : Fin n → ℝ × ℝ) (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3)
    (U : SourceWord → Raw) (t : Fin q → ℝ × ℝ) (v : Fin r)
    (hf : 2 ≤ (A.words v).length) (hPivot : pivot v = ⟨0, by omega⟩) (value : ℂ) :
    let labels (i : Fin r) := routedSlotLabels σ w α ∘ (A.words i).get
    let p := routedSlotMomenta σ t u ∘ (A.words v).get
    let X (i : Fin r) := {y : RouteBFieldChildAllocation A pivot owner i //
      (∀ l, (y.1.val l).1.1 = labels i l) ∧ (∀ l, (y.2 l).2 = col l.val)}
    let K (i : Fin r) (y : X i) :=
      U ((item5AllocationSlots owner i).map y.val.2) (A.words i).length
        (fun l => (y.val.1.val l).1) (fun l => (y.val.1.val l).2)
    let slots := item5AllocationSlotsEquiv owner v
    let f := (A.words v).length
    let l := (item5AllocationSlots owner v).length
    let s := nativeUVC3LatticeSlots f l hf
    HasSum (fun y : (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+l-1) =>
      let x := y.2.val ∘ s.symm
      let e := fun k => (selectedPatchFourierCoord (x (.inr k)), col (slots k).val)
      U (List.ofFn e) f (fun k => (labels v k,y.1 k)) (x ∘ Sum.inl) *
        (jetSymbolPhase (labels v) p (x ∘ Sum.inl) * jetWordMultiplier (labels v) y.1 p) *
        ∏ k, o4WardSamplingPhase (η (slots k).val) (rgIntegerDisplacement (x (.inr k)))) value →
    routeBMatchingIncomingSymbol A σ w α u X K
      (fun _ y k => (y.val.1.val k).2) (fun _ y k => (y.val.1.val k).1.2)
      owner η (fun k y => (finTwoArrowEquiv ℤ).symm (anchor (y.val.2 ⟨k,rfl⟩))) t v = value := by
  intro labels p X K slots f l s h
  have hSum := packet9RouteB_allocatedIncoming_hasSum A pivot owner v hf hPivot U
    (labels v) (fun k => col (slots k).val) p (fun k => η (slots k).val) value h
  let E : X v ≃ {y : RouteBFieldChildAllocation A pivot owner v //
      (∀ k, (y.1.val k).1.1 = labels v k) ∧ (∀ k, (y.2 (slots k)).2 = col (slots k).val)} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun y => by
      change _ ∧ (∀ l, (y.2 l).2 = col l.val) ↔ _ ∧ (∀ l, (y.2 (slots l)).2 = col (slots l).val)
      exact and_congr_right fun _ => ⟨fun h l => h (slots l), fun h l => by
        simpa only [slots.apply_symm_apply] using h (slots.symm l)⟩)
  unfold routeBMatchingIncomingSymbol
  rw [← E.symm.tsum_eq]
  refine (tsum_congr fun y => ?_).trans hSum.tsum_eq
  have hPhase :
      (∏ i : {i : Fin m // owner i = v}, Complex.exp
        (referenceLatticeFourierPairing (referenceWickCenterMomentum (η i.val))
          ((finTwoArrowEquiv ℤ).symm (anchor ((E.symm y).val.2 i))))) =
      ∏ k, o4WardSamplingPhase (η (slots k).val) (rgIntegerDisplacement (anchor (y.val.2 (slots k)))) := by
    rw [← slots.prod_comp]
    apply Finset.prod_congr rfl
    intro k _
    rw [samplingPhase_eq_routed]
    rfl
  have hInv : (E.symm y).val = y.val := rfl
  simp only [hInv] at hPhase ⊢
  congr 1
  rw [← hPhase]
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨i, hi⟩ := i
  subst v
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
