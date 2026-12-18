-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityFullBulk
import Mathlib.Tactic

/-! # Fourier parity of the actual connected reference kernels

Fourier coefficients are formed from the full shifted
Berezin cumulant before its anchored spatial sum, with the actual positions
of its external generators. No parity is inserted into their definition.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The Fourier character of the actual external marks of a cumulant.
Each color/flavor occurrence retains its own external momentum. -/
@[expose] noncomputable def diracExternalFourierCharacter
    {V : Type*} {n : ℕ} (E : (V × Fin 2) ≃ Fin n)
    (S : Finset (Fin (2 * n))) (p : Fin (2 * n) → ℝ × ℝ) (x : V → ℤ × ℤ) : ℂ :=
  Complex.exp (Complex.I * ((∑ j ∈ S,
    momentumPairing (p j) (((x (diracFullExternalOwner E j)).1 : ℝ),
      ((x (diracFullExternalOwner E j)).2 : ℝ))) : ℂ))

theorem diracExternalFourierCharacter_norm {V : Type*} {n : ℕ}
    (E : (V × Fin 2) ≃ Fin n) (S : Finset (Fin (2 * n)))
    (p : Fin (2 * n) → ℝ × ℝ) (x : V → ℤ × ℤ) :
    ‖diracExternalFourierCharacter E S p x‖ = 1 := by
  unfold diracExternalFourierCharacter
  have h := Complex.norm_exp_I_mul_ofReal (∑ j ∈ S,
    momentumPairing (p j) (((x (diracFullExternalOwner E j)).1 : ℝ),
      ((x (diracFullExternalOwner E j)).2 : ℝ)))
  push_cast at h
  exact h

theorem diracExternalFourierCharacter_reflection {V : Type*} {n : ℕ}
    (E : (V × Fin 2) ≃ Fin n) (S : Finset (Fin (2 * n)))
    (p : Fin (2 * n) → ℝ × ℝ) (x : V → ℤ × ℤ) :
    diracExternalFourierCharacter E S (-p) (-x) =
      diracExternalFourierCharacter E S p x := by
  unfold diracExternalFourierCharacter
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  simp [momentumPairing]

/-- The Fourier coefficient of the actual full connected bulk kernel,
including its Taylor normalization from `diracFullQuarticCoefficient`. -/
@[expose] noncomputable def diracBulkFourierCoefficient
    {V : Type*} [Fintype V] [LinearOrder V] {n : ℕ}
    (root : V) (E : (V × Fin 2) ≃ Fin n) (D : InfraredShellData) (J : Fin 2 → Finset ℕ)
    (S : Finset (Fin (2 * n))) (p : Fin (2 * n) → ℝ × ℝ) : ℂ :=
  ∑' x : DiracOccurrencePositions root,
    diracFullQuarticCoefficient E (diracReferencePropagator D J) S x.val *
      diracExternalFourierCharacter E S p x.val

theorem diracBulkFourierCoefficient_summable
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {n : ℕ}
    (root : V) (E : (V × Fin 2) ≃ Fin n) (D : InfraredShellData) (J : Fin 2 → Finset ℕ)
    (S : Finset (Fin (2 * n))) (p : Fin (2 * n) → ℝ × ℝ) :
    Summable (fun x : DiracOccurrencePositions root =>
      ‖diracFullQuarticCoefficient E (diracReferencePropagator D J) S x.val *
        diracExternalFourierCharacter E S p x.val‖) := by
  simp only [norm_mul, diracExternalFourierCharacter_norm, mul_one]
  exact diracFullQuarticCoefficient_summable root E (diracReferencePropagator D J)
    (fun flavor => diracParity_finiteShell_absolute_summability D J flavor) S

/-- The actual Fourier kernel has sign `(-1)^m` under simultaneous
reversal of all external momenta. Its sum is absolutely convergent. -/
theorem diracBulkFourierCoefficient_parity
    {V : Type*} [Fintype V] [LinearOrder V] {n : ℕ}
    (root : V) (E : (V × Fin 2) ≃ Fin n) (D : InfraredShellData) (J : Fin 2 → Finset ℕ)
    (m : ℕ) (S : Finset (Fin (2 * n))) (hS : S.card = 2 * m)
    (p : Fin (2 * n) → ℝ × ℝ) :
    diracBulkFourierCoefficient root E D J S (-p) =
      (-1 : ℂ) ^ m * diracBulkFourierCoefficient root E D J S p := by
  unfold diracBulkFourierCoefficient
  rw [← (diracOccurrenceReflection root).tsum_eq
    (fun x => diracFullQuarticCoefficient E (diracReferencePropagator D J) S x.val *
      diracExternalFourierCharacter E S (-p) x.val)]
  have he (x : DiracOccurrencePositions root) :
      diracFullQuarticCoefficient E (diracReferencePropagator D J) S
          (diracOccurrenceReflection root x).val *
        diracExternalFourierCharacter E S (-p) (diracOccurrenceReflection root x).val =
      (-1 : ℂ) ^ m * (diracFullQuarticCoefficient E (diracReferencePropagator D J) S x.val *
        diracExternalFourierCharacter E S p x.val) := by
    change diracFullQuarticCoefficient E (diracReferencePropagator D J) S (-x.val) *
      diracExternalFourierCharacter E S (-p) (-x.val) = _
    rw [diracFullQuarticCoefficient_reflection E _ (diracReferencePropagator_odd D J) m S hS,
      diracExternalFourierCharacter_reflection, mul_assoc]
  simp_rw [he]
  exact tsum_mul_left

/-- The quadratic Fourier constant vanishes at every formal order. -/
theorem diracBulkFourierCoefficient_quadratic_zero
    {V : Type*} [Fintype V] [LinearOrder V] {n : ℕ}
    (root : V) (E : (V × Fin 2) ≃ Fin n) (D : InfraredShellData) (J : Fin 2 → Finset ℕ)
    (S : Finset (Fin (2 * n))) (hS : S.card = 2) :
    diracBulkFourierCoefficient root E D J S 0 = 0 := by
  have h := diracBulkFourierCoefficient_parity root E D J 1 S hS 0
  simp only [neg_zero, pow_one, neg_one_mul] at h
  linear_combination h / 2

end TiltedIsing.Impl.RG
