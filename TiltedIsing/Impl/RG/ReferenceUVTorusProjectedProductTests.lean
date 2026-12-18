-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedPairing
import TiltedIsing.Impl.RG.ReferenceUVRetainedAlternation
import Mathlib.Tactic

/-! # Reading individual product tests from exterior coordinates -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- For an alternating family, summing the exterior determinants
over the retained words recovers the corresponding labeled product
pairing with a factor of `f!`. Repeated test directions are allowed. -/
theorem referenceUV_exteriorPairings_eq_factorial_mul_productPairings
    {f q d : ℕ} (u : Finset (Fin (2*d))) (hu : u.card = f)
    (W : (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hW : ∀ α, IsFiniteMeasure (W α).variation)
    (hperm : ∀ α (p : Equiv.Perm (Fin f)),
      (W α).map (fun y => y ∘ p.sumCongr (Equiv.refl (Fin q))) = (p.sign : ℂ) • W (α ∘ p))
    (ψ : Fin f → (Bool × Bool) → ℝ × ℝ → ℂ) (φ : Fin q → ℝ × ℝ → ℂ)
    (hψ : ∀ i a, Measurable (ψ i a)) (hφ : ∀ i, Measurable (φ i))
    (K : ℝ) (hK : ∀ (α : Fin f → Bool × Bool) (y : (Fin f ⊕ Fin q) → ℝ × ℝ),
      ‖(∏ i, φ i (y (.inr i))) * ∏ i, ψ i (α i) (y (.inl i))‖ ≤ K) :
    let b := fun i : Fin f => (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin hu i)
    let Q := fun a x => ∑ i, ψ i a x • b i
    (∑ α, ∫ᵛ y, referenceUV_exteriorCoefficientTest u α Q φ y
      ∂[ContinuousLinearMap.mul ℝ ℂ; W α]) =
      (f.factorial : ℂ) * ∑ α, ∫ᵛ y, (∏ i, φ i (y (.inr i))) * ∏ i, ψ i (α i) (y (.inl i))
        ∂[ContinuousLinearMap.mul ℝ ℂ; W α] := by
  classical
  subst f
  intro b Q
  let G (α : Fin u.card → Bool × Bool) (y : (Fin u.card ⊕ Fin q) → ℝ × ℝ) :=
    (∏ i, φ i (y (.inr i))) * ∏ i, ψ i (α i) (y (.inl i))
  let R (p : Equiv.Perm (Fin u.card)) (y : (Fin u.card ⊕ Fin q) → ℝ × ℝ) :=
    y ∘ p.sumCongr (Equiv.refl (Fin q))
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hG (α : Fin u.card → Bool × Bool) : Measurable (G α) := by
    exact (Finset.measurable_prod _ fun i _ => (hφ i).comp (measurable_pi_apply _)).mul
      (Finset.measurable_prod _ fun i _ => (hψ i (α i)).comp (measurable_pi_apply _))
  have hR (p : Equiv.Perm (Fin u.card)) : Measurable (R p) :=
    Measurable.of_eval fun i => measurable_pi_apply (p.sumCongr (Equiv.refl (Fin q)) i)
  have hT (α : Fin u.card → Bool × Bool) (y : (Fin u.card ⊕ Fin q) → ℝ × ℝ) :
      referenceUV_exteriorCoefficientTest u α Q φ y =
        ∑ p : Equiv.Perm (Fin u.card), (p.sign : ℂ) * G (α ∘ p) (R p y) := by
    unfold referenceUV_exteriorCoefficientTest
    let Z : Matrix (Fin u.card) (Fin u.card) ℂ := fun i j => ψ j (α i) (y (.inl i))
    rw [show (fun i => Q (α i) (y (.inl i))) =
      (fun i => ∑ j, Z i j • (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl j)) from rfl,
      referenceUV_retainedProbe_coord_eq_det, Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    change _ = (p.sign : ℂ) * ((∏ i, φ i (y (.inr i))) * ∏ i, Z (p i) i)
    ring
  have hpair (α : Fin u.card → Bool × Bool) (p : Equiv.Perm (Fin u.card)) :
      (∫ᵛ y, (p.sign : ℂ) * G (α ∘ p) (R p y) ∂[B; W α]) =
        ∫ᵛ y, G (α ∘ p) y ∂[B; W (α ∘ p)] := by
    have : IsFiniteMeasure (W α).variation := hW α
    have hi : (W α).Integrable (G (α ∘ p) ∘ R p) := Integrable.of_bound
      ((hG _).comp (hR p)).aestronglyMeasurable K
      (Filter.Eventually.of_forall fun y => hK _ (R p y))
    have hpull := VectorMeasure.integral_map (B := B) (μ := W α)
      (hR p) (hG _).aestronglyMeasurable hi
    change (∫ᵛ y, G (α ∘ p) y ∂[B; (W α).map (R p)]) =
      (∫ᵛ y, (G (α ∘ p) ∘ R p) y ∂[B; W α]) at hpull
    have hsign : (p.sign : ℂ) * (p.sign : ℂ) = 1 := by
      rcases Int.units_eq_one_or p.sign with h | h <;> simp [h]
    have hcast : (p.sign : ℂ) = (((p.sign : ℤ) : ℝ) : ℂ) := by norm_cast
    have hl := VectorMeasure.integral_fun_smul (W α) B ((p.sign : ℤ) : ℝ)
      (G (α ∘ p) ∘ R p)
    have hr := referenceUV_pair_real_smul_vectorMeasure (W (α ∘ p)) (G (α ∘ p)) ((p.sign : ℤ) : ℝ)
    simp only [Complex.real_smul, ← hcast] at hl hr
    change (∫ᵛ y, (p.sign : ℂ) * (G (α ∘ p) ∘ R p) y ∂[B; W α]) = _
    rw [hl, ← hpull, show (W α).map (R p) = _ from hperm α p, hr, ← mul_assoc, hsign, one_mul]
  simp_rw [hT]
  have hi (α : Fin u.card → Bool × Bool) (p : Equiv.Perm (Fin u.card)) :
      (W α).Integrable (fun y => (p.sign : ℂ) * G (α ∘ p) (R p y)) := by
    have : IsFiniteMeasure (W α).variation := hW α
    apply Integrable.of_bound (((hG _).comp (hR p)).const_mul _).aestronglyMeasurable
      (‖(p.sign : ℂ)‖ * K)
    exact Filter.Eventually.of_forall fun y => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hK _ (R p y)) (norm_nonneg _)
  have hint (α : Fin u.card → Bool × Bool) :
      (∫ᵛ y, ∑ p : Equiv.Perm (Fin u.card), (p.sign : ℂ) * G (α ∘ p) (R p y)
        ∂[B; W α]) =
        ∑ p : Equiv.Perm (Fin u.card), ∫ᵛ y, G (α ∘ p) y ∂[B; W (α ∘ p)] := by
    refine (VectorMeasure.integral_finsetSum Finset.univ (fun p _ => hi α p)).trans ?_
    exact Finset.sum_congr rfl fun p _ => hpair α p
  change (∑ α, ∫ᵛ y, ∑ p : Equiv.Perm (Fin u.card), (p.sign : ℂ) * G (α ∘ p) (R p y)
    ∂[B; W α]) = (u.card.factorial : ℂ) * ∑ α, ∫ᵛ y, G α y ∂[B; W α]
  simp_rw [hint]
  rw [Finset.sum_comm]
  have hp (p : Equiv.Perm (Fin u.card)) :
      (∑ α, ∫ᵛ y, G (α ∘ p) y ∂[B; W (α ∘ p)]) =
        ∑ α, ∫ᵛ y, G α y ∂[B; W α] :=
    Fintype.sum_equiv (Equiv.arrowCongr p.symm (Equiv.refl (Bool × Bool))) _ _ (fun _ => rfl)
  simp_rw [hp]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

end TiltedIsing.Impl.RG
