-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceConservedExteriorOrder
public import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedShape

/-! # The exterior permutation sum over one fixed retained subset -/

public section

open Classical
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- The signed exterior receiver sum multiplies the single tested Fourier sum by the
exterior factorial on each fixed retained subset. The test keeps all source slots
fixed, so the cancellation holds at every source order. -/
theorem routeB_retainedExterior_sum_eq_factorial
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {r m : ℕ}
    {d src : Fin (r+1) → ℕ} (legs : ∀ v, Fin (d v+2) → SelectedPlaneLeg)
    (K : NativePositionRetainedSubset (fun v => d v+2) (fun v l => (legs v l).1))
    (he : ∀ v, Even (d v+2)) (keep : Fin m ≃ Σ v, Fin (src v))
    (hkeep : ∀ v, StrictMono (fun k => keep.symm ⟨v,k⟩))
    (B : SelectedPlaneWords) (col : Fin m → Fin 3)
    (μ : Fin K.degree ⊕ Fin m → ReferenceSamplingPlane) (γ : Fin K.degree → Bool × Bool) :
    let s := finiteWindowRetainedShape he (fun v => by omega) legs K keep hkeep
    let C (p : Equiv.Perm (Fin K.degree)) (l : Fin K.degree) :=
      (legs (K.pick (.inr (.inr (p l)))).1 (K.pick (.inr (.inr (p l)))).2).1
    let read (p : Equiv.Perm (Fin K.degree)) (k : Fin K.degree ⊕ Fin m → ReferenceSamplingPlane) :=
      routeB_retainedExteriorRead D g j (s p) B col k
    (∑ ξ : Equiv.Perm (Fin K.degree), (ξ.sign : ℂ) *
      ∑ p, if C p = γ ∘ ξ then read p (μ ∘ Equiv.sumCongr ξ (Equiv.refl (Fin m))) else 0) =
      (K.degree.factorial : ℂ) * ∑ p, if C p = γ then read p μ else 0 := by
  intro s C read
  have hShape (p ξ : Equiv.Perm (Fin K.degree)) :
      s (p * ξ) = routeB_relabelPlaneExterior (s p) ξ := by
    dsimp only [s, finiteWindowRetainedShape, routeB_relabelPlaneExterior]
    congr 1
    apply Equiv.ext
    rintro (l | l | l) <;> rfl
  have hRead (p ξ : Equiv.Perm (Fin K.degree)) :
      read (p * ξ) (μ ∘ Equiv.sumCongr ξ (Equiv.refl (Fin m))) = (ξ.sign : ℂ) * read p μ := by
    dsimp only [read]
    rw [hShape p ξ]
    exact routeB_retainedExterior_read_eq D g j (s p) B col μ ξ
  have hEach (ξ : Equiv.Perm (Fin K.degree)) :
      (ξ.sign : ℂ) * (∑ p, if C p = γ ∘ ξ then read p (μ ∘ Equiv.sumCongr ξ (Equiv.refl (Fin m))) else 0) =
        ∑ p, if C p = γ then read p μ else 0 := by
    rw [Finset.mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulRight ξ) _ _ fun p => ?_
    change _ = (ξ.sign : ℂ) * (if C (p * ξ) = γ ∘ ξ then
      read (p * ξ) (μ ∘ Equiv.sumCongr ξ (Equiv.refl (Fin m))) else 0)
    have hColour : C (p * ξ) = γ ∘ ξ ↔ C p = γ := by
      change C p ∘ ξ = γ ∘ ξ ↔ C p = γ
      constructor
      · intro h
        funext l
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using congrFun h (ξ.symm l)
      · rintro h
        rw [h]
    rw [hRead]
    by_cases h : C p = γ
    · rw [ite_eq_left h, ite_eq_left (hColour.mpr h), ← mul_assoc]
      rcases Int.units_eq_one_or ξ.sign with h₁ | h₁ <;> simp [h₁]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (hColour.mp h')), mul_zero]
  simp only [hEach, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
