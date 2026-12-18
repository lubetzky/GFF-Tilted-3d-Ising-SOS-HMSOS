-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverAction
import Mathlib.Tactic

/-! # Exterior read of a fixed cut summed over its ordered occurrences -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

private theorem receiverAlt_singleWord
    {f : ℕ} (α : Fin f → Bool × Bool) (β : ReceiverLegs f)
    (p : Slots f 0 → Plane) (read : (Slots f 0 → Plane) → ℂ) :
    receiverAlt α p (fun γ q => if γ = β then read q else 0) =
      ∑ σ : Equiv.Perm (Fin f), (σ.sign : ℂ) *
        ((if (fun k => (β k).1) = α ∘ σ then (1 : ℂ) else 0) *
          read (p ∘ Equiv.sumCongr σ (Equiv.refl (Fin 0)))) := by
  classical
  unfold receiverAlt
  refine Finset.sum_congr rfl fun σ _ => congrArg ((σ.sign : ℂ) * ·) ?_
  rw [Finset.sum_eq_single β]
  · simp
  · intro γ _ hγ
    simp [hγ]
  · simp

/-- In the exterior receiver, the permutation of a single cut's labels
and its inverse permutation of the tested tuple cancel the occurrence
sign. The factorial divides out when all its ordered occurrences are
summed. -/
theorem packet9RouteB_receiverAlt_signedOccurrenceAverage
    {f : ℕ} (α : Fin f → Bool × Bool) (β : ReceiverLegs f)
    (p : Slots f 0 → Plane) (read : (Slots f 0 → Plane) → ℂ) :
    (∑ π : Equiv.Perm (Fin f),
      receiverAlt α p (fun γ q =>
        if γ = β ∘ π then
          ((π.sign : ℂ) / (f.factorial : ℂ)) *
            read (q ∘ Equiv.sumCongr π.symm (Equiv.refl (Fin 0)))
        else 0)) = receiverAlt α p (fun γ q => if γ = β then read q else 0) := by
  classical
  let z := receiverAlt α p (fun γ q => if γ = β then read q else 0)
  let e (σ : Equiv.Perm (Fin f)) := Equiv.sumCongr σ (Equiv.refl (Fin 0))
  have hOne (π : Equiv.Perm (Fin f)) :
      receiverAlt α p (fun γ q =>
        if γ = β ∘ π then
          ((π.sign : ℂ) / (f.factorial : ℂ)) * read (q ∘ e π.symm)
        else 0) = (f.factorial : ℂ)⁻¹ * z := by
    dsimp only [z]
    rw [receiverAlt_singleWord, receiverAlt_singleWord, Finset.mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulRight π) _ _ (fun σ => ?_)
    change _ = ((σ * π).sign : ℂ) *
      ((if (fun k => (β (π k)).1) = α ∘ (σ * π) then (1 : ℂ) else 0) *
        (((π.sign : ℂ) / (f.factorial : ℂ)) * read ((p ∘ e (σ * π)) ∘ e π.symm)))
    have hColor : (fun k => (β (π k)).1) = α ∘ (σ * π) ↔ (fun k => (β k).1) = α ∘ σ := by
      constructor
      · intro h
        funext k
        simpa only [Equiv.Perm.mul_apply, Function.comp_apply, Equiv.apply_symm_apply] using
          congrFun h (π.symm k)
      · intro h
        funext k
        exact congrFun h (π k)
    have hMom : (p ∘ e (σ * π)) ∘ e π.symm = p ∘ e σ := by
      funext k
      rcases k with k | k
      · change p (.inl ((σ * π) (π.symm k))) = p (.inl (σ k))
        simp
      · exact k.elim0
    have hSign : ((σ * π).sign : ℂ) * (π.sign : ℂ) = (σ.sign : ℂ) := by
      have h : Equiv.Perm.sign (σ * π) * Equiv.Perm.sign π = Equiv.Perm.sign σ := by
        rw [← Equiv.Perm.sign_inv π, ← map_mul, mul_inv_cancel_right]
      simpa only [Units.val_mul, Int.cast_mul] using congrArg (fun x : ℤˣ => ((x : ℤ) : ℂ)) h
    simp only [hColor, hMom]
    rw [div_eq_mul_inv]
    calc
      _ = ((σ * π).sign : ℂ) * (π.sign : ℂ) *
          ((f.factorial : ℂ)⁻¹ *
            ((if (fun k => (β k).1) = α ∘ σ then (1 : ℂ) else 0) * read (p ∘ e σ))) := by
        rw [hSign]
        ring
      _ = _ := by ring
  change (∑ π : Equiv.Perm (Fin f),
    receiverAlt α p (fun γ q =>
      if γ = β ∘ π then
        ((π.sign : ℂ) / (f.factorial : ℂ)) * read (q ∘ e π.symm)
      else 0)) = z
  simp only [hOne, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hFac : (f.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero f
  rw [← mul_assoc, mul_inv_cancel₀ hFac, one_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
