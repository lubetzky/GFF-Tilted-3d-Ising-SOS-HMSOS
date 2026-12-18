-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverAction
public import TiltedIsing.Impl.Reference.PositionQuarticSignReadout
import Mathlib.Tactic

/-! # The alternating local read of an ordinary quartic cut -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

local notation "canonical" => nativePositionLocalQuarticColors
local notation "orient " c:arg => nativePositionQuarticContactSign c canonical

private theorem quarticOrientation_of_perm (σ : Equiv.Perm (Fin 4)) :
    orient (canonical ∘ σ) = (σ.sign : ℂ) := by
  classical
  rw [nativePositionQuarticContactSign_canonical, Fintype.sum_eq_single σ]
  · simp
  · intro τ hτ
    apply ite_eq_right
    intro h
    exact hτ (Equiv.ext fun k => nativePositionLocalQuarticEquiv.injective (congrFun h.symm k))

private theorem quarticOrientation_of_repeated (β : Fin 4 → Bool × Bool)
    (hβ : ¬ Function.Injective β) : orient β = 0 := by
  classical
  rw [nativePositionQuarticContactSign_canonical]
  apply Finset.sum_eq_zero
  intro π _
  rw [ite_eq_right]
  intro h
  apply hβ
  rw [h]
  exact nativePositionLocalQuarticEquiv.injective.comp π.injective

private theorem quarticAlternatingIndicator (α β : Fin 4 → Bool × Bool) :
    (∑ σ : Equiv.Perm (Fin 4), if β = α ∘ σ then (σ.sign : ℂ) else 0) =
      orient α * orient β := by
  classical
  by_cases hα : Function.Injective α
  · let e := Equiv.ofBijective α
      ((Fintype.bijective_iff_injective_and_card α).mpr ⟨hα, by decide⟩)
    let τ : Equiv.Perm (Fin 4) := e.trans nativePositionLocalQuarticEquiv.symm
    have hτ : α = canonical ∘ τ :=
      funext fun k => (nativePositionLocalQuarticEquiv.apply_symm_apply (e k)).symm
    rw [hτ, quarticOrientation_of_perm, nativePositionQuarticContactSign_canonical, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
    change (if β = canonical ∘ τ ∘ σ then (σ.sign : ℂ) else 0) =
      (τ.sign : ℂ) * (if β = canonical ∘ (τ * σ) then ((τ * σ).sign : ℂ) else 0)
    have h : τ.sign * (τ * σ).sign = σ.sign := by
      rw [← Equiv.Perm.sign_inv τ, ← map_mul, inv_mul_cancel_left]
    have hc : (τ.sign : ℂ) * ((τ * σ).sign : ℂ) = (σ.sign : ℂ) := by
      simpa only [Units.val_mul, Int.cast_mul] using
        congrArg (fun z : ℤˣ => ((z : ℤ) : ℂ)) h
    change (if β = canonical ∘ (τ * σ) then (σ.sign : ℂ) else 0) = _
    split
    · exact hc.symm
    · rw [mul_zero]
  · rw [quarticOrientation_of_repeated α hα, zero_mul]
    obtain ⟨i, k, heq, hik⟩ : ∃ i k, α i = α k ∧ i ≠ k := by
      simpa [Function.Injective] using hα
    let τ := Equiv.swap i k
    have hSwap : α ∘ τ = α := by
      funext l
      by_cases hi : l = i
      · subst l
        simpa [τ] using heq.symm
      by_cases hk : l = k
      · subst l
        simpa [τ] using heq
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hi hk]
    let F (σ : Equiv.Perm (Fin 4)) := if β = α ∘ σ then (σ.sign : ℂ) else 0
    have hReindex : ∑ σ, F σ = ∑ σ, -F σ := by
      refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
      change F σ = -F (τ * σ)
      have hComp : α ∘ (τ * σ) = α ∘ σ := congrArg (fun x => x ∘ σ) hSwap
      have hSign : ((τ * σ).sign : ℂ) = -(σ.sign : ℂ) := by
        simp [map_mul, Equiv.Perm.sign_swap hik, τ]
      dsimp only [F]
      rw [hComp, hSign]
      split <;> simp
    change ∑ σ, F σ = 0
    rw [Finset.sum_neg_distrib] at hReindex
    linear_combination hReindex / 2

/-- A fixed degree-four word contributes its canonical signed contact
times the orientation of the tested color word. This identity includes
repeated colors, which give zero after exterior alternation. -/
theorem packet9RouteB_receiverAlt_quarticLocal_eq_contact
    (D : AdaptedInfraredCutoffData) (α : Fin 4 → Bool × Bool) (β : ReceiverLegs 4)
    (U : VM 4 0) (p : Slots 4 0 → Plane)
    (trim : NativePositionTrim 4 0 (selectedPlaneDirections ∘ β)) :
    receiverAlt α p (fun γ q => if γ = β then receiverLocal D
      (selectedPlaneDirections ∘ β) U q else 0) =
      orient α * nativePositionContactAmplitude (m := 0) trim nativePositionTrimGeometryP
        (Prod.fst ∘ β) 1 U (.inr canonical) := by
  classical
  unfold receiverAlt
  rw [nativePositionContactAmplitude_canonical_quartic]
  by_cases h : ordinaryJetOrder (selectedPlaneDirections ∘ β) = 0
  · simp only [h, ite_true, inv_one, one_pow, one_mul]
    have hLocal (q : Slots 4 0 → Plane) :
        receiverLocal D (selectedPlaneDirections ∘ β) U q = U Set.univ := by
      simp [receiverLocal, planeTrimLocal, h]
    simp_rw [hLocal]
    have hRead (π : Equiv.Perm (Fin 4)) :
        (π.sign : ℂ) * (∑ γ : ReceiverLegs 4,
          (if (fun k => (γ k).1) = α ∘ π then (1 : ℂ) else 0) *
            (if γ = β then U Set.univ else 0)) =
          (if (Prod.fst ∘ β) = α ∘ π then (π.sign : ℂ) else 0) * U Set.univ := by
      rw [Finset.sum_eq_single β]
      · change (π.sign : ℂ) * ((if (Prod.fst ∘ β) = α ∘ π then 1 else 0) *
          (if β = β then U Set.univ else 0)) = _
        by_cases hc : (Prod.fst ∘ β) = α ∘ π <;> simp [hc]
      · intro γ _ hγ
        simp [hγ]
      · simp
    simp_rw [hRead]
    rw [← Finset.sum_mul, quarticAlternatingIndicator, mul_assoc]
    rfl
  · simp [receiverLocal, planeTrimLocal, h]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
