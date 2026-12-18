-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredLocalizationOperator
import Mathlib.Tactic

/-! # Ordered localization and field permutations

Permutation of an anchored Fourier kernel also changes its root. On the
momentum-conservation plane, the common translation drops out of the phase
(§5.4.1 [`sec:infrared-scales`]). These identities retain the sign of every field ordering.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Alternation under any field permutation, derived from the kernel's
transposition field rather than imposed as an extra hypothesis. -/
theorem infraredKernel_permute (W : RGTranslationInvariantOrderedKernel)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ∀ (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ),
      W.coefficient n (α ∘ σ) (x ∘ σ) =
        (Equiv.Perm.sign σ : ℤ) * W.coefficient n α x := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro α x; simp
  | swap_mul σ i j hij ih =>
      intro α x
      have hc : α ∘ (Equiv.swap i j * σ) = (α ∘ Equiv.swap i j) ∘ σ := rfl
      have hx : x ∘ (Equiv.swap i j * σ) = (x ∘ Equiv.swap i j) ∘ σ := rfl
      rw [hc, hx, ih]
      rw [show W.coefficient n (α ∘ Equiv.swap i j) (x ∘ Equiv.swap i j) =
        -W.coefficient n α x from W.alternating n i j hij α x]
      simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]

/-- Reanchoring a permuted coefficient preserves its permutation sign. -/
theorem infraredKernel_reanchor_permute (W : RGTranslationInvariantOrderedKernel)
    (k : ℕ) (σ : Equiv.Perm (Fin (k + 1)))
    (α : Fin (k + 1) → Fin 4) (x : RGAnchoredPositionTuple k) :
    W.coefficient (k + 1) (α ∘ σ) (infraredAnchoredReindex σ x).1 =
      (Equiv.Perm.sign σ : ℤ) * W.coefficient (k + 1) α x.1 := by
  have ht := W.translation_invariant (k + 1) (α ∘ σ) (x.1 ∘ σ) (-x.1 (σ 0))
  change W.coefficient (k + 1) (α ∘ σ)
    (fun i => x.1 (σ i) - x.1 (σ 0)) = _
  rw [show (fun i => x.1 (σ i) - x.1 (σ 0)) =
    (fun i => (x.1 ∘ σ) i + -x.1 (σ 0)) by rfl, ht]
  exact infraredKernel_permute W (k + 1) σ α x.1

/-- A conserving phase is unchanged by reordering and reanchoring.
The source absorbs black/white signs into the momenta (§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredLinearTerm_permute {k : ℕ}
    (σ : Equiv.Perm (Fin (k + 1))) (q : Fin (k + 1) → ℝ × ℝ)
    (hq : ∑ i, q i = 0) (x : RGAnchoredPositionTuple k) :
    infraredOrderedLinearTerm (q ∘ σ) (infraredAnchoredReindex σ x) =
      infraredOrderedLinearTerm q x := by
  have hsum : ∑ i, sourceMomentumDot (q (σ i))
      (rgIntegerDisplacement (x.1 (σ i) - x.1 (σ 0))) =
      ∑ i, sourceMomentumDot (q i) (rgIntegerDisplacement (x.1 i)) := by
    have hqx : ∑ i, (q (σ i)).1 = 0 := by
      simpa only [Prod.fst_sum, Prod.fst_zero] using congrArg Prod.fst ((Equiv.sum_comp σ q).trans hq)
    have hqy : ∑ i, (q (σ i)).2 = 0 := by
      simpa only [Prod.snd_sum, Prod.snd_zero] using congrArg Prod.snd ((Equiv.sum_comp σ q).trans hq)
    calc
      _ = (∑ i, sourceMomentumDot (q (σ i)) (rgIntegerDisplacement (x.1 (σ i)))) -
          ((∑ i, (q (σ i)).1) * ((x.1 (σ 0)).1 : ℝ) +
           (∑ i, (q (σ i)).2) * ((x.1 (σ 0)).2 : ℝ)) := by
        simp only [sourceMomentumDot, rgIntegerDisplacement, Prod.fst_sub,
          Prod.snd_sub, Int.cast_sub, mul_sub, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
      _ = _ := by
        rw [hqx, hqy]
        simp only [zero_mul, add_zero, sub_zero]
        exact Equiv.sum_comp σ (fun i => sourceMomentumDot (q i) (rgIntegerDisplacement (x.1 i)))
  change Complex.I * ((∑ i, sourceMomentumDot (q (σ i))
      (rgIntegerDisplacement (x.1 (σ i) - x.1 (σ 0))) : ℝ) : ℂ) = _
  rw [hsum]
  rfl

/-- The Fourier phase obeys the same conserving reindexing identity. -/
theorem infraredPhase_permute {k : ℕ}
    (σ : Equiv.Perm (Fin (k + 1))) (q : Fin (k + 1) → ℝ × ℝ)
    (hq : ∑ i, q i = 0) (x : RGAnchoredPositionTuple k) :
    rgOrderedKernelFourierPhase (q ∘ σ) (infraredAnchoredReindex σ x) =
      rgOrderedKernelFourierPhase q x := by
  have h := infraredLinearTerm_permute σ q hq x
  have he (r : Fin (k + 1) → ℝ × ℝ) (y : RGAnchoredPositionTuple k) :
      rgOrderedKernelFourierPhase r y = Complex.exp (infraredOrderedLinearTerm r y) := by
    simp [rgOrderedKernelFourierPhase, infraredOrderedLinearTerm, rgIntegerDisplacement]
  simp only [he, h]

/-- Alternation of the actual Fourier transform on the conserving plane. -/
theorem infraredFourier_permute (W : RGTranslationInvariantOrderedKernel)
    (k : ℕ) (σ : Equiv.Perm (Fin (k + 1)))
    (α : Fin (k + 1) → Fin 4) (q : Fin (k + 1) → ℝ × ℝ)
    (hq : ∑ i, q i = 0) :
    rgOrderedKernelFourier W k (α ∘ σ) (q ∘ σ) =
      (Equiv.Perm.sign σ : ℤ) * rgOrderedKernelFourier W k α q := by
  unfold rgOrderedKernelFourier
  rw [← (infraredAnchoredReindex σ).tsum_eq]
  simp_rw [infraredKernel_reanchor_permute, infraredPhase_permute σ q hq, mul_assoc]
  exact tsum_mul_left

/-- The ordering's own Taylor jet is alternating, with the correct root
change, on momentum-conserving tuples. -/
theorem infraredQuadraticTaylor_permute (W : RGTranslationInvariantOrderedKernel)
    (σ : Equiv.Perm (Fin 2)) (α : Fin 2 → Fin 4)
    (q : Fin 2 → ℝ × ℝ) (hq : ∑ i, q i = 0) :
    infraredQuadraticTaylor W (α ∘ σ) (q ∘ σ) =
      (Equiv.Perm.sign σ : ℤ) * infraredQuadraticTaylor W α q := by
  have hr :
      rgOrderedKernelFourier W 1 (α ∘ σ) (q ∘ σ) -
          infraredQuadraticTaylor W (α ∘ σ) (q ∘ σ) =
        (Equiv.Perm.sign σ : ℤ) *
          (rgOrderedKernelFourier W 1 α q - infraredQuadraticTaylor W α q) := by
    rw [infraredQuadraticTaylor_remainder_eq, infraredQuadraticTaylor_remainder_eq]
    rw [← (infraredAnchoredReindex σ).tsum_eq]
    simp_rw [infraredKernel_reanchor_permute, infraredPhase_permute σ q hq,
      infraredLinearTerm_permute σ q hq, mul_assoc]
    exact tsum_mul_left
  rw [infraredFourier_permute W 1 σ α q hq] at hr
  linear_combination -hr

/-- The same-flavor black/white class is independent of field ordering. -/
theorem infraredQuadraticLabels_permute (σ : Equiv.Perm (Fin 2))
    (α : Fin 2 → Fin 4) :
    InfraredQuadraticLabels (α ∘ σ) ↔ InfraredQuadraticLabels α := by
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  simp only [InfraredQuadraticLabels, Function.comp_apply]
  generalize h0 : σ 0 = a at *
  generalize h1 : σ 1 = b at *
  fin_cases a <;> fin_cases b
  all_goals first
    | exact False.elim (hne rfl)
    | rfl
    | exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩

/-- Localization commutes with every field permutation, including those
moving the anchored root. The multiplier carries the exterior sign.
Momentum conservation is the physical domain of an anchored Fourier kernel
(§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredOrderedLocalization_permute
    (W : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (σ : Equiv.Perm (Fin (k + 1))) (α : Fin (k + 1) → Fin 4)
    (q : Fin (k + 1) → ℝ × ℝ) (hq : ∑ i, q i = 0) :
    infraredOrderedLocalizationFourier W k (α ∘ σ) (q ∘ σ) =
      (Equiv.Perm.sign σ : ℤ) * infraredOrderedLocalizationFourier W k α q := by
  match k with
  | 0 => simp [infraredOrderedLocalizationFourier]
  | 1 =>
      have hp := infraredQuadraticLabels_permute σ α
      by_cases h : InfraredQuadraticLabels α
      · have hp' := hp.mpr h
        simp only [infraredOrderedLocalizationFourier, if_pos h, if_pos hp']
        exact infraredQuadraticTaylor_permute W σ α q hq
      · have hp' : ¬ InfraredQuadraticLabels (α ∘ σ) := fun hh => h (hp.mp hh)
        simp [infraredOrderedLocalizationFourier, h, hp']
  | 2 => simp [infraredOrderedLocalizationFourier]
  | 3 =>
      rw [infraredOrderedLocalization_quartic_eq, infraredOrderedLocalization_quartic_eq]
      simpa only [Function.comp_def] using infraredFourier_permute W 3 σ α (fun _ => (0, 0)) (by simp)
  | k + 4 => simp [infraredOrderedLocalizationFourier]

end TiltedIsing.Impl.RG
