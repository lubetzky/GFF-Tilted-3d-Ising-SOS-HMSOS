-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.Reference.PlaneLabelSum
import TiltedIsing.Impl.RG.SelectedReceivingTestedSum
import TiltedIsing.Impl.RG.FiniteWindowTwoRunOccurrenceSums
import Mathlib.Tactic.Ring

/-! # Ordered fermion occurrences of a marked cut in the exterior receiver -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

private theorem receiverAlt_markedSingleWord {f m : ℕ}
    (α : Fin f → Bool × Bool) (β : ReceiverLegs f)
    (p : Slots f m → Plane) (read : (Slots f m → Plane) → ℂ) :
    receiverAlt α p (fun γ q => if γ = β then read q else 0) =
      ∑ σ : Equiv.Perm (Fin f), (Equiv.Perm.sign σ : ℂ) *
        ((if (fun k => (β k).1) = α ∘ σ then (1 : ℂ) else 0) *
          read (p ∘ Equiv.sumCongr σ (Equiv.refl (Fin m)))) := by
  classical
  unfold receiverAlt
  refine Finset.sum_congr rfl fun σ _ => congrArg ((Equiv.Perm.sign σ : ℂ) * ·) ?_
  rw [Finset.sum_eq_single β]
  · simp
  · intro γ _ hγ
    simp [hγ]
  · simp

private theorem receiverAlt_markedSignedPermutation {f m : ℕ}
    (α : Fin f → Bool × Bool) (β : ReceiverLegs f) (p : Slots f m → Plane)
    (π : Equiv.Perm (Fin f)) (read : (Slots f m → Plane) → ℂ) :
    receiverAlt α p (fun γ q => if γ = β ∘ π then
      (Equiv.Perm.sign π : ℂ) * read (q ∘ Equiv.sumCongr π.symm (Equiv.refl (Fin m))) else 0) =
      receiverAlt α p (fun γ q => if γ = β then read q else 0) := by
  classical
  rw [receiverAlt_markedSingleWord, receiverAlt_markedSingleWord]
  refine Fintype.sum_equiv (Equiv.mulRight π.symm) _ _ (fun σ => ?_)
  let τ : Equiv.Perm (Fin f) := σ * π.symm
  let e (σ : Equiv.Perm (Fin f)) := Equiv.sumCongr σ (Equiv.refl (Fin m))
  have hc : (fun k => (β (π k)).1) = α ∘ σ ↔ (fun k => (β k).1) = α ∘ τ := by
    constructor <;> intro h <;> funext k
    · simpa only [τ, Equiv.Perm.mul_apply, Function.comp_apply, Equiv.apply_symm_apply] using
        congrFun h (π.symm k)
    · simpa only [τ, Equiv.Perm.mul_apply, Function.comp_apply, Equiv.symm_apply_apply] using
        congrFun h (π k)
  have hp : (p ∘ e σ) ∘ e π.symm = p ∘ e τ := by
    funext k
    cases k <;> rfl
  have hs : (Equiv.Perm.sign τ : ℂ) = (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign π : ℂ) := by
    change (Equiv.Perm.sign (σ * π⁻¹) : ℂ) = _
    simp only [map_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul]
  change (Equiv.Perm.sign σ : ℂ) * ((if (fun k => (β (π k)).1) = α ∘ σ then (1 : ℂ) else 0) *
      ((Equiv.Perm.sign π : ℂ) * read ((p ∘ e σ) ∘ e π.symm))) =
    (Equiv.Perm.sign τ : ℂ) * ((if (fun k => (β k).1) = α ∘ τ then (1 : ℂ) else 0) * read (p ∘ e τ))
  simp only [hc, hp, hs]
  ring

private theorem receiverLeaf_markedCut_map {f m : ℕ}
    (D : AdaptedInfraredCutoffData) (pin : Slots f m) (π : Equiv.Perm (Fin f))
    (d : Fin f → List (Fin 2)) (p : Slots f m → Plane) (hp : ∑ k, p k = 0)
    (U : VM f m) [IsFiniteMeasure U.variation] (c : ℝ) :
    let e := Equiv.sumCongr π (Equiv.refl (Fin m))
    receiverLeaf D (c • U.map (fun x => referenceUV_reanchor pin (x ∘ e))) (d ∘ π) p =
      (c : ℂ) * receiverLeaf D U d (p ∘ e.symm) := by
  intro e
  let Φ (x : Pos f m) := referenceUV_reanchor pin (x ∘ e)
  have hΦ : Measurable Φ := (referenceUV_reanchor_measurable pin).comp
    (measurable_pi_iff.mpr fun k => measurable_pi_apply (e k))
  let P := packet7C3Parameters D
  let hs := packet7C3PositionScale_pos D
  let F := planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0) P hs p
  have hF : Measurable F :=
    measurable_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0) P hs p
  have hInt : U.Integrable (F ∘ Φ) := by
    refine (integrable_const (1 : ℝ)).mono' (hF.comp hΦ).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x =>
      (norm_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0)
        P hs p (Φ x)).le
  have hRead : (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; c • U.map Φ]) =
      (c : ℂ) * ∫ᵛ x, planeLeafPhase (r := 0) (f := fun _ => f)
        (src := fun _ => m) (v := 0) P hs (p ∘ e.symm) x
        ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
    rw [VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul,
      VectorMeasure.integral_map hΦ hF.aestronglyMeasurable hInt]
    congr 1
    refine VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change planeRetainedTest P hs p (referenceUV_reanchor pin (x ∘ e)) =
      planeRetainedTest P hs (p ∘ e.symm) x
    rw [planeRetainedTest_reanchor P hs p hp]
    unfold planeRetainedTest
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
      Equiv.prod_comp e (fun k => Complex.exp (planeLinePairing P hs (p (e.symm k)) (x k)))
  have hDirs : (∏ k : Fin f, planeDerivFactor P hs (p (.inl k)) (d (π k))) =
      ∏ k : Fin f, planeDerivFactor P hs ((p ∘ e.symm) (.inl k)) (d k) := by
    refine Fintype.prod_equiv π _ _ (fun k => ?_)
    simp [e]
  unfold receiverLeaf planeLeafSymbolTerm planeLeafReadout
  change (∏ k : Fin f, planeDerivFactor P hs (p (.inl k)) (d (π k))) *
      (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; c • U.map Φ]) = _
  rw [hRead, hDirs]
  ring

private theorem receiverLocal_markedCut_map {f m : ℕ}
    (D : AdaptedInfraredCutoffData) (pin : Slots f (m + 1)) (π : Equiv.Perm (Fin f))
    (d : Fin f → List (Fin 2)) (p : Slots f (m + 1) → Plane) (U : VM f (m + 1)) (c : ℝ) :
    let e := Equiv.sumCongr π (Equiv.refl (Fin (m + 1)))
    receiverLocal D (d ∘ π) (c • U.map (fun x => referenceUV_reanchor pin (x ∘ e))) p =
      (c : ℂ) * receiverLocal D d U (p ∘ e.symm) := by
  intro e
  cases m with
  | succ m => simp [receiverLocal]
  | zero =>
    have hOrder : ordinaryJetOrder (d ∘ π) = ordinaryJetOrder d :=
      Equiv.sum_comp π (fun k => (d k).length)
    have he : Measurable (fun x : Pos f 1 => referenceUV_reanchor pin (x ∘ e)) :=
      (referenceUV_reanchor_measurable pin).comp (measurable_pi_iff.mpr fun k => measurable_pi_apply (e k))
    simp only [receiverLocal, hOrder]
    split_ifs
    · rw [smul_apply, VectorMeasure.map_apply _ he MeasurableSet.univ, preimage_univ,
        Complex.real_smul]
    · rw [mul_zero]

private theorem receiverAlt_marked_mul {f m : ℕ}
    (α : Fin f → Bool × Bool) (p : Slots f m → Plane) (a : ℂ)
    (T : ReceiverLegs f → (Slots f m → Plane) → ℂ) :
    receiverAlt α p (fun β q => a * T β q) = a * receiverAlt α p T := by
  classical
  unfold receiverAlt
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm]
  apply congrArg ((Equiv.Perm.sign σ : ℂ) * ·)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => mul_left_comm _ _ _

/-- At positive source degree a cut's signed fermion permutation and change
of pin preserve its exterior Taylor remainder at conserved momenta.
The source slots keep their order, including in the one-source contact read.
The real row price multiplies both reads. -/
theorem routeB_markedCutRemainder_signed_reanchored
    {f m : ℕ} (D : AdaptedInfraredCutoffData) (pin : Slots f (m + 1))
    (α : Fin f → Bool × Bool) (β : ReceiverLegs f) (π : Equiv.Perm (Fin f))
    (p : Slots f (m + 1) → Plane) (hp : ∑ k, p k = 0) (U : VM f (m + 1))
    [IsFiniteMeasure U.variation] (a : ℝ) :
    let d := selectedPlaneDirections ∘ β
    let V := (a * (Equiv.Perm.sign π : ℝ)) • U.map (fun x => referenceUV_reanchor pin
      (x ∘ Equiv.sumCongr π (Equiv.refl (Fin (m + 1)))))
    receiverAlt α p (fun γ q => if γ = β ∘ π then
      receiverLeaf D V (d ∘ π) q - receiverLocal D (d ∘ π) V q else 0) =
    (a : ℂ) * receiverAlt α p (fun γ q => if γ = β then
      receiverLeaf D U d q - receiverLocal D d U q else 0) := by
  classical
  intro d V
  let e (τ : Equiv.Perm (Fin f)) := Equiv.sumCongr τ (Equiv.refl (Fin (m + 1)))
  let read (q : Slots f (m + 1) → Plane) := receiverLeaf D U d q - receiverLocal D d U q
  let T (γ : ReceiverLegs f) (q : Slots f (m + 1) → Plane) :=
    if γ = β ∘ π then (Equiv.Perm.sign π : ℂ) * read (q ∘ e π.symm) else 0
  change _ = (a : ℂ) * receiverAlt α p (fun γ q => if γ = β then read q else 0)
  rw [← receiverAlt_markedSignedPermutation α β p π read]
  change _ = (a : ℂ) * receiverAlt α p T
  rw [← receiverAlt_marked_mul]
  unfold receiverAlt
  refine Finset.sum_congr rfl (fun σ _ => congrArg ((Equiv.Perm.sign σ : ℂ) * ·) ?_)
  refine Finset.sum_congr rfl (fun γ _ => congrArg
    (fun z : ℂ => (if (fun k => (γ k).1) = α ∘ σ then (1 : ℂ) else 0) * z) ?_)
  by_cases hγ : γ = β ∘ π
  · subst γ
    simp only [T, ite_true]
    let q := p ∘ e σ
    have hq : ∑ k, q k = 0 := (Equiv.sum_comp (e σ) p).trans hp
    let c : ℝ := a * (Equiv.Perm.sign π : ℝ)
    change receiverLeaf D V (d ∘ π) q - receiverLocal D (d ∘ π) V q =
      (a : ℂ) * ((Equiv.Perm.sign π : ℂ) * read (q ∘ e π.symm))
    rw [receiverLeaf_markedCut_map D pin π d q hq U c,
      receiverLocal_markedCut_map D pin π d q U c, ← mul_sub]
    simp [c, e, read, mul_assoc]
  · simp only [T, ite_eq_right hγ, mul_zero]

/-- Summing the normalized exterior occurrences of a positive-source cut
gives the cut's own remainder. Fermionic factorials cancel with the
permutation count, while every marked slot remains fixed. -/
theorem routeB_markedCutRemainder_signedOccurrenceAverage
    {f m : ℕ} (D : AdaptedInfraredCutoffData) (pin : Slots f (m + 1))
    (α : Fin f → Bool × Bool) (β : ReceiverLegs f)
    (p : Slots f (m + 1) → Plane) (hp : ∑ k, p k = 0) (U : VM f (m + 1))
    [IsFiniteMeasure U.variation] :
    let d := selectedPlaneDirections ∘ β
    (∑ π : Equiv.Perm (Fin f),
      let V := ((f.factorial : ℝ)⁻¹ * (Equiv.Perm.sign π : ℝ)) • U.map (fun x =>
        referenceUV_reanchor pin (x ∘ Equiv.sumCongr π (Equiv.refl (Fin (m + 1)))))
      receiverAlt α p (fun γ q => if γ = β ∘ π then
        receiverLeaf D V (d ∘ π) q - receiverLocal D (d ∘ π) V q else 0)) =
    receiverAlt α p (fun γ q => if γ = β then
      receiverLeaf D U d q - receiverLocal D d U q else 0) := by
  classical
  intro d
  let z := receiverAlt α p (fun γ q => if γ = β then
    receiverLeaf D U d q - receiverLocal D d U q else 0)
  refine Eq.trans (Finset.sum_congr rfl (g := fun _ : Equiv.Perm (Fin f) =>
    (((f.factorial : ℝ)⁻¹ : ℝ) : ℂ) * z) (fun π _ => ?_)) ?_
  · exact routeB_markedCutRemainder_signed_reanchored D pin α β π p hp U (f.factorial : ℝ)⁻¹
  change (∑ _ : Equiv.Perm (Fin f), (((f.factorial : ℝ)⁻¹ : ℝ) : ℂ) * z) = z
  simp only [Complex.ofReal_inv, Complex.ofReal_natCast, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hFac : (f.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero f
  rw [← mul_assoc, mul_inv_cancel₀ hFac, one_mul]

/-- The Taylor branches from every normalized positive-source occurrence
give the exterior remainder of the original cut at conserved momenta. -/
theorem routeB_markedCutTrim_signedOccurrenceAverage
    {f m : ℕ} (D : AdaptedInfraredCutoffData) (pin : Slots f (m + 1))
    (α : Fin f → Bool × Bool) (β : ReceiverLegs f)
    (p : Slots f (m + 1) → Plane) (hp : ∑ k, p k = 0) (U : VM f (m + 1))
    [IsFiniteMeasure U.variation]
    (h₂ : ∀ a b, Integrable (fun x : Pos f (m + 1) => ‖x a - x b‖ ^ 2) U.variation)
    (t : ∀ π : Equiv.Perm (Fin f),
      NativePositionTrim f (m + 1) (selectedPlaneDirections ∘ β ∘ π)) :
    let d := selectedPlaneDirections ∘ β
    (∑ π : Equiv.Perm (Fin f),
      let V := ((f.factorial : ℝ)⁻¹ * (Equiv.Perm.sign π : ℝ)) • U.map (fun x =>
        referenceUV_reanchor pin (x ∘ Equiv.sumCongr π (Equiv.refl (Fin (m + 1)))))
      receiverAlt α p (fun γ q => if γ = β ∘ π then
        ∑ b : (t π).Branch,
          receiverLeaf D ((t π).measure nativePositionTrimGeometryP V b) ((t π).directions b) q
        else 0)) =
    receiverAlt α p (fun γ q => if γ = β then
      receiverLeaf D U d q - receiverLocal D d U q else 0) := by
  classical
  intro d
  rw [← routeB_markedCutRemainder_signedOccurrenceAverage D pin α β p hp U]
  refine Finset.sum_congr rfl fun π _ => ?_
  let e (σ : Equiv.Perm (Fin f)) := Equiv.sumCongr σ (Equiv.refl (Fin (m + 1)))
  let c := (f.factorial : ℝ)⁻¹ * (Equiv.Perm.sign π : ℝ)
  let Φ (x : Pos f (m + 1)) := referenceUV_reanchor pin (x ∘ e π)
  let V := c • U.map Φ
  have hΦ : Measurable Φ := (referenceUV_reanchor_measurable pin).comp
    (measurable_pi_iff.mpr fun k => measurable_pi_apply (e π k))
  let : IsFiniteMeasure V.variation := by
    change IsFiniteMeasure (c • U.map Φ).variation
    rw [VectorMeasure.variation_smul]
    infer_instance
  have hMoment (i k : Slots f (m + 1)) :
      Integrable (fun x : Pos f (m + 1) => ‖x i - x k‖ ^ 2) V.variation := by
    let F (x : Pos f (m + 1)) : ℝ := ‖x i - x k‖ ^ 2
    have hF : Continuous F := (((continuous_apply i).sub (continuous_apply k)).norm).pow 2
    have hEq : F ∘ Φ = fun x => ‖x (e π i) - x (e π k)‖ ^ 2 := by
      funext x
      simp only [F, Φ, Function.comp_apply, referenceUV_reanchor, sub_sub_sub_cancel_right]
    have hInt : Integrable F (U.variation.map Φ) :=
      (integrable_map_measure hF.aestronglyMeasurable hΦ.aemeasurable).mpr
        (hEq ▸ h₂ (e π i) (e π k))
    change Integrable F (c • U.map Φ).variation
    rw [VectorMeasure.variation_smul]
    exact (hInt.mono_measure VectorMeasure.variation_map_le).smul_measure enorm_lt_top.ne
  unfold receiverAlt
  refine Finset.sum_congr rfl fun σ _ => congrArg ((Equiv.Perm.sign σ : ℂ) * ·) ?_
  refine Finset.sum_congr rfl fun γ _ => congrArg
    (fun z : ℂ => (if (fun k => (γ k).1) = α ∘ σ then (1 : ℂ) else 0) * z) ?_
  by_cases hγ : γ = β ∘ π
  · simp only [ite_eq_left hγ]
    exact receiverTrim_leaf D (t π) V hMoment (p ∘ e σ) ((Equiv.sum_comp (e σ) p).trans hp)
  · simp only [ite_eq_right hγ]

/-- The signed setwise sum of a positive-source fibre gives the sum of
its exterior-word Fourier remainders. Its one-source contact is the
total mass of the derivative-free quadratic word. -/
theorem routeB_markedRemainder_hasSum_of_setwise
    {I : Type*} [Countable I] {f m : ℕ} (D : AdaptedInfraredCutoffData)
    (d : Fin f → List (Fin 2)) (row : I → VM f (m + 1)) (V : VM f (m + 1))
    (hMass : (∑' i, (row i).variation univ) < ⊤)
    (hSet : ∀ E, MeasurableSet E → HasSum (fun i => row i E) (V E))
    (q : Slots f (m + 1) → Plane) :
    HasSum (fun i => receiverLeaf D (row i) d q - receiverLocal D d (row i) q)
      (receiverLeaf D V d q - receiverLocal D d V q) := by
  let P := packet7C3Parameters D
  let hs := packet7C3PositionScale_pos D
  let φ := planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => m + 1) (v := 0) P hs q
  have hφ : Measurable φ :=
    measurable_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => m + 1) (v := 0) P hs q
  have hBound (x : Pos f (m + 1)) : ‖φ x‖ ≤ 1 :=
    (norm_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => m + 1) (v := 0) P hs q x).le
  have hLeaf : HasSum (fun i => receiverLeaf D (row i) d q) (receiverLeaf D V d q) :=
    (receivingWord_hasSum_integral_of_setwise row V hMass.ne hSet φ hφ hBound).mul_left _
  apply hLeaf.sub
  cases m with
  | zero =>
    simp only [receiverLocal]
    split_ifs
    · exact hSet univ MeasurableSet.univ
    · exact hasSum_zero
  | succ m => exact hasSum_zero

/-- The actual positive-source occurrence rows, summed over their signed
ordered word fibres, give the exterior Taylor remainder of the generated
table. Both the shape and the receiver read use the same source colours. -/
theorem routeB_markedExteriorRemainder_hasSum_of_occurrenceRows
    {f m : ℕ} (hf : 0 < f) (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (U V : SelectedPlaneWords) (col : Fin (m + 1) → Fin 3)
    (α : Fin f → Bool × Bool) (p : Slots f (m + 1) → Plane) :
    let row (β : ReceiverLegs f) (d : SelectedPlaneShape (m := m + 1) β) :=
      selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hf⟩)
    (∀ β, (∑' d, (row β d).variation univ) < ⊤) →
    (∀ β E, MeasurableSet E → HasSum (fun d => row β d E) (V f (m + 1) β col E)) →
    HasSum (fun z : Σ β : ReceiverLegs f, SelectedPlaneShape (m := m + 1) β =>
      receiverAlt α p (fun γ q => if γ = z.1 then
        receiverLeaf D (row z.1 z.2) (selectedPlaneDirections ∘ z.1) q -
          receiverLocal D (selectedPlaneDirections ∘ z.1) (row z.1 z.2) q else 0))
      (receiverAlt α p (fun β q =>
        receiverLeaf D (V f (m + 1) β col) (selectedPlaneDirections ∘ β) q -
          receiverLocal D (selectedPlaneDirections ∘ β) (V f (m + 1) β col) q)) := by
  classical
  intro row hMass hSet
  let read (β : ReceiverLegs f) (A : VM f (m + 1)) (q : Slots f (m + 1) → Plane) :=
    receiverLeaf D A (selectedPlaneDirections ∘ β) q -
      receiverLocal D (selectedPlaneDirections ∘ β) A q
  let F (z : Σ β : ReceiverLegs f, SelectedPlaneShape (m := m + 1) β) :=
    receiverAlt α p (fun γ q => if γ = z.1 then read z.1 (row z.1 z.2) q else 0)
  let H (β : ReceiverLegs f) :=
    receiverAlt α p (fun γ q => if γ = β then read β (V f (m + 1) β col) q else 0)
  have hF (β : ReceiverLegs f) : HasSum (fun d => F ⟨β,d⟩) (H β) := by
    simp only [F, H, receiverAlt]
    refine hasSum_sum (fun π _ => HasSum.mul_left _ (hasSum_sum (fun γ _ => ?_)))
    by_cases hγ : γ = β
    · simp only [ite_eq_left hγ]
      exact (routeB_markedRemainder_hasSum_of_setwise D (selectedPlaneDirections ∘ β)
        (row β) (V f (m + 1) β col) (hMass β) (hSet β) _).mul_left _
    · simp only [ite_eq_right hγ, mul_zero]
      exact hasSum_zero
  change HasSum F _
  have hNorm := (summable_sigma_of_nonneg (f := fun z => ‖F z‖) (fun _ => norm_nonneg _)).mpr
    ⟨fun β => (hF β).summable.norm, Summable.of_finite⟩
  have hSum := (hasSum_fintype H).sigma_of_hasSum hF hNorm.of_norm
  convert hSum using 1
  unfold H receiverAlt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [← Finset.mul_sum]
  apply congrArg ((Equiv.Perm.sign π : ℂ) * ·)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [← Finset.mul_sum]
  simp [read]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
