-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceConservedSeriesSplit
import all TiltedIsing.Impl.RG.RouteBReferenceGeneratedCarrySeries
import all TiltedIsing.Impl.RG.RouteBReferenceContractedRegroup
import all TiltedIsing.Impl.RG.RouteBReferenceContractedReceiver
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryTaylorFibre

/-! # Native carry read through the signed ordinary fibres -/

public section

open MeasureTheory Set
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Sum the native carry remainders through the incoming setwise grouping.
At the tested degree only the finitely many grouped exterior words contribute.
The native direction order is retained in the read on the left. -/
theorem packet9RouteB_nativeCarryReceiver_hasSum
    {I : Fin 2 → Type*} [Countable (I 0)] (L : NativePositionWordLabels I)
    (Y : NativePositionWords L) (hd : ∀ t k, (L.directions 0 t k).length ≤ 2)
    (D : AdaptedInfraredCutoffData) (U : SelectedPlaneWords)
    {f : ℕ} (he : Even f) (hf : 0 < f) (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane)
    (R κ : ℝ) (hr : 0 < R) (hκ : 0 < κ) :
    let tag := nativePositionGroupedWordIndex L hd
    let x (q : SelectedScalarInputWord) (t : {t // tag t = q}) : VM q.1.val 0 :=
      cast (congrArg (fun q : SelectedScalarInputWord => VM q.1.val 0) t.property) (Y 0 t.val)
    (∀ q, (∑' t, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(x q t).variation) < ⊤) →
    (∀ q E, MeasurableSet E → HasSum (fun t => x q t E) (U q.1.val 0 q.2 Fin.elim0 E)) →
    HasSum (fun t => packet9RouteB_retainedCutReceiver D α μ (tag t).2 (L.directions 0 t) (Y 0 t))
      (receiverAlt α μ (fun β p =>
        receiverLeaf D (U f 0 β Fin.elim0) (selectedPlaneDirections ∘ β) p -
          receiverLocal D (selectedPlaneDirections ∘ β) (U f 0 β Fin.elim0) p)) := by
  classical
  intro tag x hMass hSet
  let A := Σ q : SelectedScalarInputWord, {t // tag t = q}
  let read (z : A) := packet9RouteB_retainedCutReceiver D α μ z.1.2
    (selectedPlaneDirections ∘ z.1.2) (x z.1 z.2)
  let value (q : SelectedScalarInputWord) := packet9RouteB_retainedCutReceiver D α μ q.2
    (selectedPlaneDirections ∘ q.2) (U q.1.val 0 q.2 Fin.elim0)
  let w (β : ReceiverLegs f) : SelectedScalarInputWord := ⟨⟨f,he,hf⟩,β⟩
  have hw : Function.Injective w := by
    intro β γ h
    exact (Sigma.mk.inj_iff.mp h).2.eq
  have hoff (q : SelectedScalarInputWord) (hq : q ∉ range w) : q.1.val ≠ f := by
    obtain ⟨⟨n,hn,hn'⟩,β⟩ := q
    intro h
    change n = f at h
    subst n
    exact hq ⟨β,rfl⟩
  have hGrouped (q : SelectedScalarInputWord) : HasSum (fun t => read ⟨q,t⟩) (value q) := by
    apply retainedCutReceiver_hasSum
    intro p
    exact packet9RouteB_ordinaryRemainder_hasSum_of_setwise q.1.property.2
      (packet7C3Parameters D) (packet7C3PositionScale_pos D) R κ hr hκ
      (selectedPlaneDirections ∘ q.2) (x q) (U q.1.val 0 q.2 Fin.elim0)
      (hMass q) (hSet q) p
  have hOuter : HasSum value (receiverAlt α μ (carryRemainder D U)) := by
    refine (Function.Injective.hasSum_iff hw (fun q hq => ?_)).mp ?_
    · simp [value, packet9RouteB_retainedCutReceiver, hoff q hq]
    · rw [← receiverAlt_sum_singleton α μ (carryRemainder D U)]
      exact (hasSum_fintype _).congr_fun (fun β => by
        simp [value, w, packet9RouteB_retainedCutReceiver, carryRemainder])
  have hNorm : Summable (fun z : A => ‖read z‖) := by
    refine (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun q => (hGrouped q).summable.norm, ?_⟩
    let b (q : SelectedScalarInputWord) := ∑' t, ‖read ⟨q,t⟩‖
    have hZero (q : SelectedScalarInputWord) (hq : q ∉ range w) : b q = 0 := by
      simp [b, read, packet9RouteB_retainedCutReceiver, hoff q hq]
    exact ((Function.Injective.hasSum_iff hw hZero).mp (hasSum_fintype _)).summable
  have hRead : HasSum read (receiverAlt α μ (carryRemainder D U)) := by
    have h := hNorm.of_norm.hasSum
    rw [(h.sigma hGrouped).unique hOuter] at h
    exact h
  let native (t : I 0) :=
    packet9RouteB_retainedCutReceiver D α μ (tag t).2 (L.directions 0 t) (Y 0 t)
  change HasSum native (receiverAlt α μ (carryRemainder D U))
  apply (Equiv.sigmaFiberEquiv tag).hasSum_iff.mp
  refine hRead.congr_fun (fun z => ?_)
  obtain ⟨q,t,hq⟩ := z
  subst q
  change packet9RouteB_retainedCutReceiver D α μ (tag t).2 (L.directions 0 t) (Y 0 t) =
    packet9RouteB_retainedCutReceiver D α μ (tag t).2 (selectedPlaneDirections ∘ (tag t).2) (Y 0 t)
  by_cases h : (tag t).1.val = f
  · simp only [packet9RouteB_retainedCutReceiver, dite_eq_left h]
    apply congrArg (receiverAlt _ _)
    funext β p
    by_cases hβ : β = (tag t).2
    · simp only [ite_eq_left hβ]
      have hPerm (k) : (selectedPlaneDirections ((tag t).2 k)).Perm (L.directions 0 t k) :=
        List.perm_iff_count.mpr (receiverJet_counts _ _ (hd t k))
      exact (ordinaryReceiverRemainder_directionPerm D _ _ hPerm (Y 0 t) p).symm
    · simp only [ite_eq_right hβ]
  · simp only [packet9RouteB_retainedCutReceiver, dite_eq_right h]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
