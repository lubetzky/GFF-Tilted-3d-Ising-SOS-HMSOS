-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelExteriorMass
public import TiltedIsing.Impl.RG.JetKernelLowForm
import Mathlib.Tactic

/-!
# Exterior projection of covariant coefficient families

§5.4.1 [`sec:infrared-scales`].
Taylor interpolation first produces ordered coefficients. The normalized
signed permutation sum below turns them into full jet kernels. Its
normalization preserves an already alternating kernel exactly.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Ordered jet coefficients before the exterior projection. -/
abbrev JetCoefficients := (n : ℕ) → (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ

/-- The normalized exterior projection, acting on all field and
position occurrences together. -/
@[expose] noncomputable def jetAntisymmetrize (f : JetCoefficients) : JetCoefficients :=
  fun n a x => (n.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
    (Equiv.Perm.sign π : ℂ) * f n (a ∘ π) (x ∘ π)

/-- Exterior projection has the required permutation sign. -/
theorem jetAntisymmetrize_permute (f : JetCoefficients) (n : ℕ)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) (τ : Equiv.Perm (Fin n)) :
    jetAntisymmetrize f n (a ∘ τ) (x ∘ τ) =
      (Equiv.Perm.sign τ : ℂ) * jetAntisymmetrize f n a x := by
  unfold jetAntisymmetrize
  have hh (π : Equiv.Perm (Fin n)) :
      (Equiv.Perm.sign π : ℂ) * f n ((a ∘ τ) ∘ π) ((x ∘ τ) ∘ π) =
        (Equiv.Perm.sign τ : ℂ) *
          ((Equiv.Perm.sign (τ * π) : ℂ) * f n (a ∘ (τ * π : Equiv.Perm (Fin n))) (x ∘ (τ * π : Equiv.Perm (Fin n)))) := by
    have hs : (Equiv.Perm.sign τ : ℂ) * (Equiv.Perm.sign τ : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    simp only [map_mul, Units.val_mul, Int.cast_mul]
    change _ = (Equiv.Perm.sign τ : ℂ) *
      (((Equiv.Perm.sign τ : ℂ) * (Equiv.Perm.sign π : ℂ)) * _)
    rw [← mul_assoc, ← mul_assoc, hs, one_mul]
    rfl
  simp_rw [hh]
  rw [← Finset.mul_sum]
  have he := Equiv.sum_comp (Equiv.mulLeft τ)
    (fun π : Equiv.Perm (Fin n) =>
      (Equiv.Perm.sign π : ℂ) * f n (a ∘ π) (x ∘ π))
  change (∑ π : Equiv.Perm (Fin n),
    (Equiv.Perm.sign (τ * π) : ℂ) *
      f n (a ∘ (τ * π : Equiv.Perm (Fin n))) (x ∘ (τ * π : Equiv.Perm (Fin n)))) = _ at he
  rw [he]
  ring

/-- Antisymmetrizing an existing kernel changes no coefficient. -/
theorem JetKernel.antisymmetrize_value {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) : jetAntisymmetrize K.value = K.value := by
  funext n a x
  unfold jetAntisymmetrize
  have hh (π : Equiv.Perm (Fin n)) :
      (Equiv.Perm.sign π : ℂ) * K.value n (a ∘ π) (x ∘ π) = K.value n a x := by
    rw [K.antisymmetric]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  simp_rw [hh]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n), one_mul]

/-- A balanced, covariant ordered family gives a genuine jet kernel
after exterior projection. These are carrier laws, not analytic premises. -/
@[expose] noncomputable def JetKernel.ofOrdered (p : Fin 2 → ℝ × ℝ)
    (f : JetCoefficients)
    (hs : ∀ n a, ¬ (2 ≤ n ∧ Even n ∧ InfraredBalancedLabels (fun i => (a i).1)) →
      ∀ x, f n a x = 0)
    (ht : ∀ n a x z, f n a (fun i => x i + z) =
      f n a x * renormalizedLatticeCharacter (jetWordMomentum p a) z) : JetKernel p where
  value := jetAntisymmetrize f
  antisymmetric := jetAntisymmetrize_permute f
  support n a h x := by
    unfold jetAntisymmetrize
    have hh (π : Equiv.Perm (Fin n)) : f n (a ∘ π) (x ∘ π) = 0 := by
      apply hs
      intro hp
      exact h ⟨hp.1, hp.2.1, (jetBalanced_comp a π).mp hp.2.2⟩
    simp only [hh, mul_zero, Finset.sum_const_zero]
  translate n a x z := by
    unfold jetAntisymmetrize
    have hh (π : Equiv.Perm (Fin n)) :
        f n (a ∘ π) ((fun i => x i + z) ∘ π) =
          f n (a ∘ π) (x ∘ π) * renormalizedLatticeCharacter (jetWordMomentum p a) z := by
      rw [← jetWordMomentum_comp p a π]
      exact ht n (a ∘ π) (x ∘ π) z
    simp_rw [hh, ← mul_assoc]
    rw [← Finset.sum_mul, mul_assoc]

/-- Pauli cancellation for full jet kernels: identical leg labels at
identical positions give zero before any absolute sum. -/
theorem JetKernel.value_eq_zero_of_repeated {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (i j : Fin n) (hij : i ≠ j) (ha : a i = a j) (hx : x i = x j) :
    K.value n a x = 0 := by
  have hea : a ∘ Equiv.swap i j = a := funext (fun l => Equiv.apply_swap_eq_self ha l)
  have hex : x ∘ Equiv.swap i j = x := funext (fun l => Equiv.apply_swap_eq_self hx l)
  have hh := K.antisymmetric n a x (Equiv.swap i j)
  have hs : ((Equiv.Perm.sign (Equiv.swap i j) : ℤ) : ℂ) = -1 := by
    rw [Equiv.Perm.sign_swap hij]
    norm_num
  rw [hea, hex, hs, neg_one_mul] at hh
  linear_combination (1 / 2 : ℂ) * hh

end TiltedIsing.Impl.RG
