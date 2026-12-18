-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeKernelCoordinates
public import TiltedIsing.Impl.Reference.GMT17NativeConjugateExterior
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import Mathlib.Tactic

/-! # Conjugate transport of the ordered Majorana kernels

The determinant transports one column for each external leg. Both the
external factorial and conjugation act before taking centered moments.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock

/-- A conjugate-linear change of generators acts on the signed kernel
with one field multiplier per ordered leg. -/
theorem liftedKernel_conjugateExterior_of_legEval (n : ℕ)
    (F : Gen (pairCount n) →ₛₗ[starRingEnd ℂ] Gen (pairCount n))
    (τ : Leg → Leg) (s : Leg → ℂ)
    (h : ∀ a u, liftedLegEval n (τ a) (F u) = s a * star (liftedLegEval n a u))
    (V : Alg (pairCount n)) {k : ℕ} (w : Fin k → Leg) :
    liftedKernel n (τ ∘ w) (conjugateExterior F V) =
      (∏ j, s (w j)) * star (liftedKernel n w V) := by
  have hword {d : ℕ} (u : Fin d → Gen (pairCount n)) :
      liftedKernel n (τ ∘ w) (conjugateExterior F (ExteriorAlgebra.ιMulti ℂ d u)) =
        (∏ j, s (w j)) * star (liftedKernel n w (ExteriorAlgebra.ιMulti ℂ d u)) := by
    rw [conjugateExterior_ιMulti]
    by_cases hd : d = k
    · subst d
      rw [liftedKernel_ιMulti_same, liftedKernel_ιMulti_same, star_mul, star_inv₀, star_natCast]
      let A : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => liftedLegEval n (w j) (u i)
      have hA : (Matrix.of fun i j => liftedLegEval n ((τ ∘ w) j) ((F ∘ u) i)) =
          Matrix.of (fun i j => s (w j) * ((starRingEnd ℂ).mapMatrix A) i j) := by
        ext i j
        exact h (w j) (u i)
      rw [hA, Matrix.det_mul_row, ← RingHom.map_det]
      change (k.factorial : ℂ)⁻¹ * ((∏ j, s (w j)) * star A.det) =
        (∏ j, s (w j)) * (star A.det * (k.factorial : ℂ)⁻¹)
      ring
    · simp only [liftedKernel_ιMulti_ne n _ _ hd, star_zero, mul_zero]
  rw [← (basis (pairCount n)).sum_repr V]
  simp only [map_sum, conjugateExterior_smul, map_smul, smul_eq_mul, star_sum, star_mul,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [basis_eq_ιMulti_self, hword]
  ring

/-- The linear form of determinant transport, for (B.2) and (B.3). -/
theorem liftedKernel_map_of_legEval (n : ℕ)
    (F : Gen (pairCount n) →ₗ[ℂ] Gen (pairCount n))
    (τ : Leg → Leg) (s : Leg → ℂ)
    (h : ∀ a u, liftedLegEval n (τ a) (F u) = s a * liftedLegEval n a u)
    (V : Alg (pairCount n)) {k : ℕ} (w : Fin k → Leg) :
    liftedKernel n (τ ∘ w) (ExteriorAlgebra.map F V) =
      (∏ j, s (w j)) * liftedKernel n w V := by
  have hword {d : ℕ} (u : Fin d → Gen (pairCount n)) :
      liftedKernel n (τ ∘ w) (ExteriorAlgebra.map F (ExteriorAlgebra.ιMulti ℂ d u)) =
        (∏ j, s (w j)) * liftedKernel n w (ExteriorAlgebra.ιMulti ℂ d u) := by
    rw [ExteriorAlgebra.map_apply_ιMulti]
    by_cases hd : d = k
    · subst d
      rw [liftedKernel_ιMulti_same, liftedKernel_ιMulti_same]
      let A : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => liftedLegEval n (w j) (u i)
      have hA : (Matrix.of fun i j => liftedLegEval n ((τ ∘ w) j) ((F ∘ u) i)) =
          Matrix.of (fun i j => s (w j) * A i j) := by
        ext i j
        exact h (w j) (u i)
      rw [hA, Matrix.det_mul_row]
      change (k.factorial : ℂ)⁻¹ * ((∏ j, s (w j)) * A.det) =
        (∏ j, s (w j)) * ((k.factorial : ℂ)⁻¹ * A.det)
      ring
    · simp only [liftedKernel_ιMulti_ne n _ _ hd, mul_zero]
  rw [← (basis (pairCount n)).sum_repr V]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [basis_eq_ιMulti_self, hword]
  ring

end TiltedIsing.Impl.Reference.GMT17Native
