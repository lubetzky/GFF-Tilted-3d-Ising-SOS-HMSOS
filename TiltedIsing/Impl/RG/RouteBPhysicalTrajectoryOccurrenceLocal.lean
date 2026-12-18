-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedMarkedOccurrenceCut

/-! # The local part of a grouped marked cut's occurrence sum -/

public section

open MeasureTheory Set
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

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

/-- The local part of a positive-source cut's signed permuted occurrence. -/
theorem routeB_markedCutLocal_signedOccurrenceAverage
    {f m : ℕ} (D : AdaptedInfraredCutoffData) (pin : Slots f (m + 1))
    (α : Fin f → Bool × Bool) (β : ReceiverLegs f)
    (p : Slots f (m + 1) → Plane) (U : VM f (m + 1)) :
    let d := selectedPlaneDirections ∘ β
    (∑ π : Equiv.Perm (Fin f),
      let V := ((f.factorial : ℝ)⁻¹ * (Equiv.Perm.sign π : ℝ)) • U.map (fun x =>
        referenceUV_reanchor pin (x ∘ Equiv.sumCongr π (Equiv.refl (Fin (m + 1)))))
      receiverAlt α p (fun γ q => if γ = β ∘ π then receiverLocal D (d ∘ π) V q else 0)) =
    receiverAlt α p (fun γ q => if γ = β then receiverLocal D d U q else 0) := by
  classical
  intro d
  let e (τ : Equiv.Perm (Fin f)) := Equiv.sumCongr τ (Equiv.refl (Fin (m + 1)))
  let read (q : Slots f (m + 1) → Plane) := receiverLocal D d U q
  let z := receiverAlt α p (fun γ q => if γ = β then read q else 0)
  have hπ (π : Equiv.Perm (Fin f)) :
      receiverAlt α p (fun γ q => if γ = β ∘ π then receiverLocal D (d ∘ π)
        (((f.factorial : ℝ)⁻¹ * (Equiv.Perm.sign π : ℝ)) • U.map (fun x =>
          referenceUV_reanchor pin (x ∘ e π))) q else 0) =
        (((f.factorial : ℝ)⁻¹ : ℝ) : ℂ) * z := by
    let T (γ : ReceiverLegs f) (q : Slots f (m + 1) → Plane) :=
      if γ = β ∘ π then (Equiv.Perm.sign π : ℂ) * read (q ∘ e π.symm) else 0
    have h0 := receiverAlt_markedSignedPermutation α β p π read
    change receiverAlt α p T = z at h0
    rw [← h0, ← receiverAlt_marked_mul]
    unfold receiverAlt
    refine Finset.sum_congr rfl (fun σ _ => congrArg ((Equiv.Perm.sign σ : ℂ) * ·) ?_)
    refine Finset.sum_congr rfl (fun γ _ => congrArg
      (fun w : ℂ => (if (fun k => (γ k).1) = α ∘ σ then (1 : ℂ) else 0) * w) ?_)
    by_cases hγ : γ = β ∘ π
    · subst γ
      simp only [T, ite_true]
      change receiverLocal D (d ∘ π) (((f.factorial : ℝ)⁻¹ * (Equiv.Perm.sign π : ℝ)) •
          U.map (fun x => referenceUV_reanchor pin (x ∘ e π))) (p ∘ e σ) =
        (((f.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ((Equiv.Perm.sign π : ℂ) * read ((p ∘ e σ) ∘ e π.symm))
      rw [receiverLocal_markedCut_map D pin π d (p ∘ e σ) U]
      simp [read, e, mul_assoc]
    · simp only [T, ite_eq_right hγ, mul_zero]
  refine Eq.trans (Finset.sum_congr rfl (g := fun _ : Equiv.Perm (Fin f) =>
    (((f.factorial : ℝ)⁻¹ : ℝ) : ℂ) * z) (fun π _ => hπ π)) ?_
  simp only [Complex.ofReal_inv, Complex.ofReal_natCast, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hFac : (f.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero f
  rw [← mul_assoc, mul_inv_cancel₀ hFac, one_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
