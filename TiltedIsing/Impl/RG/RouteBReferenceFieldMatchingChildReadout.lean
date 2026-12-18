-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRoutedChildSupport
import TiltedIsing.Impl.RG.RouteBReferenceRoutedIncomingBand

/-! # Prepared Fourier readout of the masked child in a retained-field matching -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Classical Packet3 PlaneContract

/-- The incoming symbol of an actual branching datum reads the prepared
plane leaf sum on its routed child. The original colour mask is fixed
on this label fibre. The source count can be zero. -/
theorem routeB_fieldMatchingChildReadout_of_preparedIncoming
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j M : ℕ) (band : ℝ)
    {r m : ℕ} (d : JetKernelOneStepColorDatum r)
    (owner : Fin m → Fin r) (σ : Equiv.Perm (Fin d.pairs)) (w : Fin d.pairs → Fin 2)
    (α : Fin d.external → Fin 4) (u : Fin d.external → ℝ × ℝ)
    (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3) (U : SourceWord → Raw) (B : SelectedPlaneWords)
    (hm : m ≤ M) (hu : ∀ l, momentumNorm (D.A (u l)) < 2 * infraredScale D.shell (j+1))
    (hη : ∀ l, ‖η l‖ ≤ band)
    (hRaw : ∀ e f (a : Fin f → JetLeg) x, (∑ l, referenceFlavorCharge (a l).1) ≠ 0 → U e f a x = 0)
    (hIncoming : Packet9RouteBPreparedIncomingOnBand D j band M U B)
    (t : Fin d.pairs → ℝ × ℝ) (v : Fin r)
    (hLine : ∀ e, criticalComplexShells D z true j (w e) (t e) ≠ 0) :
    let A : GaussianOccurrenceFamily (Fin r) (d.pairs+d.pairs+d.external) := d.family
    let f i := (A.words i).length
    let pivot (i : Fin r) : Fin (f i) := ⟨0, by change 0 < (d.family.words i).length; rw [d.length]; omega⟩
    let labels (i : Fin r) := routedSlotLabels σ w α ∘ (A.words i).get
    let p := routedSlotMomenta σ t u ∘ (A.words v).get
    let X (i : Fin r) := {y : RouteBFieldChildAllocation A pivot owner i //
      (∀ l, (y.1.val l).1.1 = labels i l) ∧ (∀ l, (y.2 l).2 = col l.val)}
    let K (i : Fin r) (y : X i) := sourceRGRawMaskedInput A d.mask
      (fun _ => U ((item5AllocationSlots owner i).map y.val.2)) i
        (Prod.fst ∘ y.val.1.val) (Prod.snd ∘ y.val.1.val)
    let charge := (∑ l, infraredPhysicalMomenta D.shell.p (labels v) p l) +
      ∑ l, if owner l = v then η l else 0
    let F := routeBMatchingIncomingSymbol A σ w α u X K
      (fun _ y k => (y.val.1.val k).2) (fun _ y k => (y.val.1.val k).1.2)
      owner η (fun k y => (finTwoArrowEquiv ℤ).symm (anchor (y.val.2 ⟨k,rfl⟩))) t v
    let n := (item5AllocationSlots owner v).length
    let slots := item5AllocationSlotsEquiv owner v
    InfraredReciprocalMomentum charge →
    F = if d.mask v (fun l => (labels v l, JetMultiIndex.zero)) ∧
        (∑ l, referenceFlavorCharge (labels v l)) = 0 ∧ charge = 0 then
      ((f v).factorial : ℂ) / (n.factorial : ℂ) * (packet7C3SeedPhysicalFactor D (f v) : ℂ) *
        ∑ δ : Fin (f v) → JetMultiIndex,
          let β l := routeBVacuumJetLegEquiv D (labels v l, δ l)
          receiverLeaf D (B (f v) n β (fun k => col (slots k).val)) (selectedPlaneDirections ∘ β)
            (Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (labels v l) • p l))
              (fun k => referenceWickCenterMomentum (η (slots k).val)))
      else 0 := by
  classical
  intro A f pivot labels p X K charge F n slots hRec
  have hMask (y : X v) :
      d.mask v (Prod.fst ∘ y.val.1.val) ↔
        d.mask v (fun l => (labels v l, JetMultiIndex.zero)) := by
    unfold JetKernelOneStepColorDatum.mask
    apply forall_congr'
    intro l
    change ((y.val.1.val l).1.1.val % 2 = 0 ↔ _) ↔ ((labels v l).val % 2 = 0 ↔ _)
    rw [y.property.1 l]
  by_cases hColour : d.mask v (fun l => (labels v l, JetMultiIndex.zero))
  swap
  · have hK (y : X v) : K v y = 0 := by
      unfold K sourceRGRawMaskedInput
      split
      · rename_i h
        exact (hColour ((hMask y).mp h)).elim
      · rfl
    simp only [F, routeBMatchingIncomingSymbol, hK, zero_mul, tsum_zero, hColour, false_and, ite_false]
  have hK (y : X v) : K v y = U ((item5AllocationSlots owner v).map y.val.2) (A.words v).length
      (fun l => (y.val.1.val l).1) (fun l => (y.val.1.val l).2) := by
    unfold K sourceRGRawMaskedInput
    split
    · rfl
    · rename_i h
      exact (h ((hMask y).mpr hColour)).elim
  by_cases hn : (∑ l, referenceFlavorCharge (labels v l)) = 0
  swap
  · have hz (y : X v) : K v y = 0 := by
      rw [hK]
      apply hRaw
      have hLabels : (∑ l, referenceFlavorCharge (y.val.1.val l).1.1) =
          ∑ l, referenceFlavorCharge (labels v l) :=
        Finset.sum_congr rfl (fun l _ => congrArg referenceFlavorCharge (y.property.1 l))
      exact fun h => hn (hLabels.symm.trans h)
    simp only [F, routeBMatchingIncomingSymbol, hz, zero_mul, tsum_zero, hn, false_and, and_false, ite_false]
  have hf : 2 ≤ (A.words v).length := by change 2 ≤ (d.family.words v).length; rw [d.length]; omega
  have he : Even ((A.words v).length) := (d.length v).symm ▸ d.even v
  have hOrder : n ≤ M :=
    (show n ≤ m from by
      simpa only [Fintype.card_fin] using
        Fintype.card_le_of_injective (fun k => (slots k).val) (Subtype.val_injective.comp slots.injective)).trans hm
  have hBand (l : Fin (f v)) : momentumNorm (D.A (p l)) < 2 * infraredScale D.shell j :=
    packet9RouteB_routedWord_incomingBand D z j σ w t u hu (Finset.prod_ne_zero_iff.mpr fun e _ => hLine e)
      ((A.words v).get l)
  have hPhase (k : Fin n) :
      referenceWickAngularMomentum (referenceWickCenterMomentum (η (slots k).val)) = η (slots k).val :=
    referenceWickAngularMomentum_center _
  have hOwner : (∑ k, η (slots k).val) = ∑ l, if owner l = v then η l else 0 := by
    rw [Equiv.sum_comp slots (fun k => η k.val)]
    rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  have h := hIncoming _ _ hf he hOrder (labels v) p (fun k => referenceWickCenterMomentum (η (slots k).val))
    (fun k => col (slots k).val) hn hBand (fun k => by rw [hPhase]; exact hη _)
  simp only [hPhase] at h
  have hRec' : InfraredReciprocalMomentum
      ((∑ l, infraredPhysicalMomenta D.shell.p (labels v) p l) + ∑ k, η (slots k).val) := by
    rw [hOwner]
    exact hRec
  have hRead := packet9RouteB_routedChildSymbol_eq_of_allocatedIncoming A pivot owner σ w α u η col
    U t v hf rfl _ (h hRec')
  simp only [hColour, hn, true_and]
  rw [hOwner] at hRead
  refine Eq.trans ?_ hRead
  unfold F routeBMatchingIncomingSymbol
  apply tsum_congr
  intro y
  rw [hK]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
