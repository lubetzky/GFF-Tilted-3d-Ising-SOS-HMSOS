-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRoutedChildReadout
public import TiltedIsing.Impl.RG.RouteBReferenceSignedFibreComparison
import TiltedIsing.Impl.RG.RouteBReferenceRoutedIncomingBand

/-! # Reciprocal support of an allocated child with retained field legs -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- A nonzero routed child symbol on a reciprocal branch has zero total
transfer. The incoming induction applies to the child at the actual allocated
source ordinals. The shell support and the retained outgoing band give its
field bound, and a charged child vanishes by the raw source law. -/
theorem packet9RouteB_routedChildSupport_of_preparedIncoming
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j M : ℕ) (band : ℝ)
    {r q n m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+n))
    (pivot : (v : Fin r) → Fin (A.words v).length) (owner : Fin m → Fin r)
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ)
    (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3)
    (U : SourceWord → Raw) (B : SelectedPlaneWords)
    (hm : m ≤ M)
    (hu : ∀ l, momentumNorm (D.A (u l)) < 2 * infraredScale D.shell (j+1))
    (hη : ∀ l, ‖η l‖ ≤ band)
    (hRaw : ∀ e f (a : Fin f → JetLeg) x, (∑ l, referenceFlavorCharge (a l).1) ≠ 0 → U e f a x = 0)
    (hIncoming : Packet9RouteBPreparedIncomingOnBand D j band M U B)
    (t : Fin q → ℝ × ℝ) (v : Fin r) (hf : 2 ≤ (A.words v).length)
    (hPivot : pivot v = ⟨0,by omega⟩) (he : Even (A.words v).length)
    (hLine : ∀ e, criticalComplexShells D z true j (w e) (t e) ≠ 0) :
    let labels (i : Fin r) := routedSlotLabels σ w α ∘ (A.words i).get
    let p := routedSlotMomenta σ t u ∘ (A.words v).get
    let X (i : Fin r) := {y : RouteBFieldChildAllocation A pivot owner i //
      (∀ l, (y.1.val l).1.1 = labels i l) ∧ (∀ l, (y.2 l).2 = col l.val)}
    let K (i : Fin r) (y : X i) := U ((item5AllocationSlots owner i).map y.val.2) (A.words i).length
      (fun l => (y.val.1.val l).1) (fun l => (y.val.1.val l).2)
    let charge := (∑ l, infraredPhysicalMomenta D.shell.p (labels v) p l) +
      ∑ l, if owner l = v then η l else 0
    let F := routeBMatchingIncomingSymbol A σ w α u X K
      (fun _ y k => (y.val.1.val k).2) (fun _ y k => (y.val.1.val k).1.2)
      owner η (fun k y => (finTwoArrowEquiv ℤ).symm (anchor (y.val.2 ⟨k,rfl⟩))) t v
    InfraredReciprocalMomentum charge → F ≠ 0 → charge = 0 := by
  classical
  intro labels p X K charge F hRec hF
  have hNeutral : ∑ l, referenceFlavorCharge (labels v l) = 0 := by
    by_contra h
    apply hF
    have hK (y : X v) : K v y = 0 := by
      apply hRaw
      have hlabels : (∑ l, referenceFlavorCharge (y.val.1.val l).1.1) =
          ∑ l, referenceFlavorCharge (labels v l) :=
        Finset.sum_congr rfl fun l _ => congrArg referenceFlavorCharge (y.property.1 l)
      exact fun hz => h (hlabels.symm.trans hz)
    simp only [F, routeBMatchingIncomingSymbol, hK, zero_mul, tsum_zero]
  let slots := item5AllocationSlotsEquiv owner v
  have hCard : (item5AllocationSlots owner v).length ≤ M :=
    (show (item5AllocationSlots owner v).length ≤ m from by
      simpa only [Fintype.card_fin] using
        Fintype.card_le_of_injective (fun k => (slots k).val) (Subtype.val_injective.comp slots.injective)).trans hm
  have hPhase (k : Fin (item5AllocationSlots owner v).length) :
      referenceWickAngularMomentum (referenceWickCenterMomentum (η (slots k).val)) = η (slots k).val :=
    referenceWickAngularMomentum_center _
  have hOwner : (∑ k, η (slots k).val) = ∑ l, if owner l = v then η l else 0 := by
    rw [Equiv.sum_comp slots (fun k => η k.val)]
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  have hBand (l : Fin (A.words v).length) : momentumNorm (D.A (p l)) < 2 * infraredScale D.shell j :=
    packet9RouteB_routedWord_incomingBand D z j σ w t u hu (Finset.prod_ne_zero_iff.mpr fun e _ => hLine e)
      ((A.words v).get l)
  have h := hIncoming _ _ hf he hCard (labels v) p (fun k => referenceWickCenterMomentum (η (slots k).val))
    (fun k => col (slots k).val) hNeutral hBand (fun k => by rw [hPhase]; exact hη _)
  simp only [hPhase, hOwner] at h
  by_contra hCharge
  have hZero := h hRec
  rw [ite_eq_right hCharge] at hZero
  apply hF
  exact packet9RouteB_routedChildSymbol_eq_of_allocatedIncoming A pivot owner σ w α u η col U t v hf hPivot 0 hZero

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
