-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGroupedNativeShellRemainder
import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryTaylorFibre
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Local readout of the grouped native ordinary successor -/

public section

open MeasureTheory Set
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The grouped outgoing native word has precisely the local readout of
its restored contact atoms. Every carry and contracted trim branch has
ordinary grade at least three and hence vanishing local readout. -/
theorem packet9RouteB_groupedNativeShellLocal_eq_contacts
    {I : Fin 2 → Type} (L : NativePositionWordLabels I) (Y : NativePositionWords L)
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (a : ∀ m, NativePositionLocalLabel m → ℂ)
    (V : SelectedPlaneWords) (R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ)
    [Countable (NativePositionShellLabel L (C := NativePositionLocalLabel) 0)] :
    let O := nativePositionShellWordLabels L nativePositionLocalWordLabels
    let U := nativePositionShellRowsP L nativePositionLocalWordLabels D g j Y a
    ∀ (hOut : ∀ t k, (O.directions 0 t k).length ≤ 2) (q : SelectedScalarInputWord),
    let tag := nativePositionGroupedWordIndex O hOut
    let x (t : {t // tag t = q}) : VM q.1.val 0 :=
      cast (congrArg (fun q : SelectedScalarInputWord => VM q.1.val 0) t.property) (U 0 t.val)
    (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x t).variation) < ⊤ →
    (∀ E, MeasurableSet E → HasSum (fun t => x t E) (V q.1.val 0 q.2 Fin.elim0 E)) →
    ∀ p : Slots q.1.val 0 → Plane,
    receiverLocal D (selectedPlaneDirections ∘ q.2) (V q.1.val 0 q.2 Fin.elim0) p =
      ∑' l : {l : NativePositionLocalLabel 0 // tag (.contact l) = q},
        receiverLocal D (selectedPlaneDirections ∘ q.2) (x ⟨.contact l.val,l.property⟩) p := by
  classical
  intro O U hOut q tag x hMass hSet p
  let F (t : {t // tag t = q}) :=
    receiverLocal D (selectedPlaneDirections ∘ q.2) (x t) p
  let put (l : {l : NativePositionLocalLabel 0 // tag (.contact l) = q}) :
      {t // tag t = q} := ⟨.contact l.val,l.property⟩
  have hPut : Function.Injective put := by
    intro l l' h
    apply Subtype.ext
    exact NativePositionShellLabel.contact.inj (congrArg Subtype.val h)
  have hGrade (t : NativePositionShellLabel L (C := NativePositionLocalLabel) 0)
      (ht : ∀ l : NativePositionLocalLabel 0, t ≠ .contact l) :
      3 ≤ (O.degree 0 t)/2 + (ordinaryJetOrder (O.directions 0 t) + 0) := by
    cases t with
    | carry i b => exact (nativePositionCarryTrim L i).irrelevant b
    | wick r i K hK b => exact (K.trim (fun k => L.directions _ (i k))
        (nativePositionSourceDegree_le 0)).irrelevant b
    | contact l => exact (ht l rfl).elim
  have hOff (t : {t // tag t = q}) (ht : t ∉ range put) : F t = 0 := by
    obtain ⟨t,he⟩ := t
    subst q
    have ht' (l : NativePositionLocalLabel 0) : t ≠ .contact l := by
      intro hl
      subst t
      exact ht ⟨⟨l,rfl⟩,rfl⟩
    have hOrder : ordinaryJetOrder (selectedPlaneDirections ∘ (tag t).2) =
        ordinaryJetOrder (O.directions 0 t) := by
      unfold ordinaryJetOrder
      exact Finset.sum_congr rfl fun k _ =>
        (List.perm_iff_count.mpr (receiverJet_counts _ _ (hOut t k))).length_eq
    apply planeTrimLocal_of_keep
    rw [hOrder]
    exact hGrade t ht'
  have h := packet9RouteB_ordinaryTaylor_hasSum_of_setwise (packet7C3Parameters D)
    (packet7C3PositionScale_pos D) R κ hR hκ (selectedPlaneDirections ∘ q.2)
    x (V q.1.val 0 q.2 Fin.elim0) hMass hSet p
  change HasSum F _ at h
  exact ((Function.Injective.hasSum_iff hPut hOff).mpr h).tsum_eq.symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
