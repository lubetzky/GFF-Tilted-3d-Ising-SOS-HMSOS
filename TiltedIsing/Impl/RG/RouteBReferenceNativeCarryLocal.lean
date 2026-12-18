-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeCarrySeries
import all TiltedIsing.Impl.RG.RouteBReferenceGeneratedCarrySeries
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryTaylorFibre
import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedLeafDirections

/-! # Local Taylor reads of the native carry and its grouped fibres -/

public section

open MeasureTheory Set
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Read the local Taylor polynomial at one field degree, keeping its native derivative list. -/
@[expose] noncomputable def packet9RouteB_retainedCutLocal
    {f n : ℕ} (D : AdaptedInfraredCutoffData) (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane)
    (β : ReceiverLegs n) (ds : Fin n → List (Fin 2)) (V : VM n 0) : ℂ := by
  classical
  exact if h : n = f then
    receiverAlt (cast (congrArg (fun l => Fin l → Bool × Bool) h.symm) α)
      (cast (congrArg (fun l => Slots l 0 → Plane) h.symm) μ) (fun γ q =>
        if γ = β then receiverLocal D ds V q else 0)
    else 0

private theorem retainedCutLocal_hasSum {J : Type*} {f n : ℕ}
    (D : AdaptedInfraredCutoffData) (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane)
    (β : ReceiverLegs n) (ds : Fin n → List (Fin 2)) (V : J → VM n 0) (W : VM n 0)
    (H : ∀ q, HasSum (fun t => receiverLocal D ds (V t) q)
      (receiverLocal D ds W q)) :
    HasSum (fun t => packet9RouteB_retainedCutLocal D α μ β ds (V t))
      (packet9RouteB_retainedCutLocal D α μ β ds W) := by
  classical
  by_cases hn : n = f
  · subst n
    simp only [packet9RouteB_retainedCutLocal, dite_eq_left rfl, cast_eq, receiverAlt]
    refine hasSum_sum (fun π _ => HasSum.mul_left _ (hasSum_sum (fun γ _ => ?_)))
    by_cases hγ : γ = β
    · simp only [ite_eq_left hγ]
      exact (H _).mul_left _
    · simp only [ite_eq_right hγ, mul_zero]
      exact hasSum_zero
  · simpa only [packet9RouteB_retainedCutLocal, dite_eq_right hn] using
      (hasSum_zero : HasSum (fun _ : J => (0 : ℂ)) 0)

private theorem receiverLocal_eq_of_directionPerm {f : ℕ}
    (D : AdaptedInfraredCutoffData) (d e : Fin f → List (Fin 2))
    (h : ∀ k, (d k).Perm (e k)) (V : VM f 0) (p : Slots f 0 → Plane) :
    receiverLocal D d V p = receiverLocal D e V p := by
  have hOrder : ordinaryJetOrder d = ordinaryJetOrder e :=
    Finset.sum_congr rfl (fun k _ => (h k).length_eq)
  have hProd :
      (∏ k, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        (p (.inl k)) (d k)) =
      ∏ k, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        (p (.inl k)) (e k) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [planeDerivFactor_eq, planeDerivFactor_eq]
    simp only [(List.perm_iff_count.mp (h k)) 0, (List.perm_iff_count.mp (h k)) 1]
  change planeTrimLocal (packet7C3Parameters D) (packet7C3PositionScale_pos D) d V p =
    planeTrimLocal (packet7C3Parameters D) (packet7C3PositionScale_pos D) e V p
  simp only [planeTrimLocal, hOrder, hProd]

/-- Sum the native carry Taylor polynomials through the incoming setwise grouping.
At the tested degree only the finitely many grouped exterior words contribute.
The native direction order is retained in the read on the left. -/
theorem packet9RouteB_nativeCarryLocal_hasSum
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
    HasSum (fun t => packet9RouteB_retainedCutLocal D α μ (tag t).2 (L.directions 0 t) (Y 0 t))
      (receiverLocalAction D U Fin.elim0 α μ) := by
  classical
  intro tag x hMass hSet
  let A := Σ q : SelectedScalarInputWord, {t // tag t = q}
  let read (z : A) := packet9RouteB_retainedCutLocal D α μ z.1.2
    (selectedPlaneDirections ∘ z.1.2) (x z.1 z.2)
  let value (q : SelectedScalarInputWord) := packet9RouteB_retainedCutLocal D α μ q.2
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
    apply retainedCutLocal_hasSum
    intro p
    exact packet9RouteB_ordinaryTaylor_hasSum_of_setwise
      (packet7C3Parameters D) (packet7C3PositionScale_pos D) R κ hr hκ
      (selectedPlaneDirections ∘ q.2) (x q) (U q.1.val 0 q.2 Fin.elim0)
      (hMass q) (hSet q) p
  let localRead (β : ReceiverLegs f) (p : Slots f 0 → Plane) :=
    receiverLocal D (selectedPlaneDirections ∘ β) (U f 0 β Fin.elim0) p
  have hOuter : HasSum value (receiverAlt α μ localRead) := by
    refine (Function.Injective.hasSum_iff hw (fun q hq => ?_)).mp ?_
    · simp [value, packet9RouteB_retainedCutLocal, hoff q hq]
    · rw [← receiverAlt_sum_singleton α μ localRead]
      exact (hasSum_fintype _).congr_fun (fun β => by
        simp [value, w, packet9RouteB_retainedCutLocal, localRead])
  have hNorm : Summable (fun z : A => ‖read z‖) := by
    refine (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun q => (hGrouped q).summable.norm, ?_⟩
    let b (q : SelectedScalarInputWord) := ∑' t, ‖read ⟨q,t⟩‖
    have hZero (q : SelectedScalarInputWord) (hq : q ∉ range w) : b q = 0 := by
      simp [b, read, packet9RouteB_retainedCutLocal, hoff q hq]
    exact ((Function.Injective.hasSum_iff hw hZero).mp (hasSum_fintype _)).summable
  have hRead : HasSum read (receiverAlt α μ localRead) := by
    have h := hNorm.of_norm.hasSum
    rw [(h.sigma hGrouped).unique hOuter] at h
    exact h
  let native (t : I 0) :=
    packet9RouteB_retainedCutLocal D α μ (tag t).2 (L.directions 0 t) (Y 0 t)
  change HasSum native (receiverAlt α μ localRead)
  apply (Equiv.sigmaFiberEquiv tag).hasSum_iff.mp
  refine hRead.congr_fun (fun z => ?_)
  obtain ⟨q,t,hq⟩ := z
  subst q
  change packet9RouteB_retainedCutLocal D α μ (tag t).2 (L.directions 0 t) (Y 0 t) =
    packet9RouteB_retainedCutLocal D α μ (tag t).2 (selectedPlaneDirections ∘ (tag t).2) (Y 0 t)
  by_cases h : (tag t).1.val = f
  · simp only [packet9RouteB_retainedCutLocal, dite_eq_left h]
    apply congrArg (receiverAlt _ _)
    funext β p
    by_cases hβ : β = (tag t).2
    · simp only [ite_eq_left hβ]
      have hPerm (k) : (selectedPlaneDirections ((tag t).2 k)).Perm (L.directions 0 t k) :=
        List.perm_iff_count.mpr (receiverJet_counts _ _ (hd t k))
      exact receiverLocal_eq_of_directionPerm D _ _ (fun k => (hPerm k).symm) (Y 0 t) p
    · simp only [ite_eq_right hβ]
  · simp only [packet9RouteB_retainedCutLocal, dite_eq_right h]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
