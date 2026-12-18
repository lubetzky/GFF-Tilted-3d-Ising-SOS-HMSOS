-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceDegreePlaneRead
import TiltedIsing.Impl.RG.RouteBReferenceConservedExteriorSum

/-! # The retained plane occurrence in the grouped signed datum sum -/

public section

open Classical
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- At a retained subset the full exterior alternation pays the exterior
factorial, leaving the guarded datum sum with just the ordered vertex divisor. -/
theorem routeB_exteriorSum_eq_fixedWordPlaneDatumSum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {r m : ℕ}
    {d src : Fin (r+1) → ℕ} (legs : ∀ v, Fin (d v+2) → SelectedPlaneLeg)
    (K : NativePositionRetainedSubset (fun v => d v+2) (fun v l => (legs v l).1))
    (he : ∀ v, Even (d v+2)) (keep : Fin m ≃ Σ v, Fin (src v))
    (hkeep : ∀ v, StrictMono (fun k => keep.symm ⟨v,k⟩)) (hK : r = 0 → 0 < K.pairs)
    (B : SelectedPlaneWords) (col : Fin m → Fin 3)
    (α : Fin K.degree → Fin 4) (u : Fin K.degree → ℝ × ℝ) (η : Fin m → ℝ × ℝ) :
    let s := finiteWindowRetainedShape he (fun v => Nat.zero_lt_succ (d v+1)) legs K keep hkeep
    let κ : Slots K.degree m → Plane := Sum.elim
      (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
      (fun l => referenceWickCenterMomentum (η l))
    let C (p : Equiv.Perm (Fin K.degree)) (l : Fin K.degree) :=
      (legs (K.pick (.inr (.inr (p l)))).1 (K.pick (.inr (.inr (p l)))).2).1
    let a (p : Equiv.Perm (Fin K.degree)) : RouteBFixedWordPick K.degree legs :=
      ⟨⟨K,finiteWindowRetainedPickFibreEquiv he (fun v => Nat.zero_lt_succ (d v+1)) legs K keep hkeep p⟩,
        rfl,hK⟩
    (∑ ξ : Equiv.Perm (Fin K.degree), (ξ.sign : ℂ) *
      ∑ p, if C p = (planeColourOfLabel D ∘ α) ∘ ξ then
        routeB_retainedExteriorRead D g j (s p) B col (κ ∘ Equiv.sumCongr ξ (Equiv.refl (Fin m)))
      else 0) =
      ((r+1).factorial : ℂ)⁻¹ *
        ∑ p, routeB_fixedWordPlaneDatumRead D g j legs he keep hkeep α u η B col (a p) := by
  intro s κ C a
  have hSum := routeB_retainedExterior_sum_eq_factorial D g j legs K he keep hkeep B col κ
    (planeColourOfLabel D ∘ α)
  refine hSum.trans ?_
  have hRead (p : Equiv.Perm (Fin K.degree)) :
      (if C p = planeColourOfLabel D ∘ α then routeB_retainedExteriorRead D g j (s p) B col κ else 0) =
        (((r+1).factorial : ℂ) * K.degree.factorial)⁻¹ *
          routeB_fixedWordPlaneDatumRead D g j legs he keep hkeep α u η B col (a p) := by
    let E := finiteWindowRetainedPickFibreEquiv he (fun v => Nat.zero_lt_succ (d v+1))
      legs K keep hkeep
    have hv := routeB_fixedWordPlaneDatumRead_eq_exteriorRead D g j legs he keep hkeep α u η B col (a p)
    change selectedPlaneOccurrenceFactor (s (E.symm (E p))) *
      routeB_fixedWordPlaneDatumRead D g j legs he keep hkeep α u η B col (a p) =
      (if C (E.symm (E p)) = planeColourOfLabel D ∘ α then
        routeB_retainedExteriorRead D g j (s (E.symm (E p))) B col κ else 0) at hv
    rw [E.symm_apply_apply] at hv
    exact hv.symm
  calc
    _ = (K.degree.factorial : ℂ) * ∑ p,
        (((r+1).factorial : ℂ) * K.degree.factorial)⁻¹ *
          routeB_fixedWordPlaneDatumRead D g j legs he keep hkeep α u η B col (a p) :=
      congrArg ((K.degree.factorial : ℂ) * ·) (Finset.sum_congr rfl fun p _ => hRead p)
    _ = _ := by
      have hFactorial : (K.degree.factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K.degree)
      have hCoeff : (K.degree.factorial : ℂ) * (((r+1).factorial : ℂ) * K.degree.factorial)⁻¹ =
          ((r+1).factorial : ℂ)⁻¹ := by
        rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hFactorial, one_mul]
      rw [← Finset.mul_sum, ← mul_assoc, hCoeff]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
