-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepSeries
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# The marked multilinear series is the Fréchet differential

 The analytic argument is independent of the
kernel carrier. Its input is the continuous multilinear homogeneous
operators, including the datum sum and its normalization. This module
does not assume differentiability of their infinite sum.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Mark every input slot of a homogeneous multilinear operator once. -/
@[expose] noncomputable def jetKernelOneStepDiagonalDerivative {s : ℕ}
    (B : ContinuousMultilinearMap ℂ (fun _ : Fin s => E) F) (V : E) : E →L[ℂ] F :=
  ∑ i, B.toContinuousLinearMap (fun _ => V) i

/-- The marked operator is the literal sum over marked input slots. -/
theorem jetKernelOneStepDiagonalDerivative_apply {s : ℕ}
    (B : ContinuousMultilinearMap ℂ (fun _ : Fin s => E) F) (V M : E) :
    jetKernelOneStepDiagonalDerivative B V M =
      ∑ i, B (Function.update (fun _ => V) i M) := by
  simp [jetKernelOneStepDiagonalDerivative, ContinuousMultilinearMap.toContinuousLinearMap]

/-- Multilinearity identifies the derivative of each homogeneous term
with its marked sum, without any symmetry assumption on `B`. -/
theorem jetKernelOneStep_hasFDerivAt_diagonal {s : ℕ}
    (B : ContinuousMultilinearMap ℂ (fun _ : Fin s => E) F) (V : E) :
    HasFDerivAt (fun W => B (fun _ => W)) (jetKernelOneStepDiagonalDerivative B V) V := by
  let D : E →L[ℂ] (Fin s → E) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ E
  have h := (B.hasFDerivAt (fun _ => V)).comp V D.hasFDerivAt
  have heq : jetKernelOneStepDiagonalDerivative B V = (B.linearDeriv (fun _ => V)).comp D := by
    ext M
    simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply,
      jetKernelOneStepDiagonalDerivative_apply]
    rfl
  rw [heq]
  exact h

/-- The norm of a marked homogeneous operator pays exactly its number
of slots. The exponent `s + 1` is the number of unmarked inputs. -/
theorem jetKernelOneStepDiagonalDerivative_norm_le {s : ℕ}
    (B : ContinuousMultilinearMap ℂ (fun _ : Fin (s + 2) => E) F) (V : E) :
    ‖jetKernelOneStepDiagonalDerivative B V‖ ≤
      (s + 2 : ℕ) * ‖B‖ * ‖V‖ ^ (s + 1) := by
  refine (jetKernelOneStepDiagonalDerivative B V).opNorm_le_bound
    (by positivity : 0 ≤ ((s + 2 : ℕ) : ℝ) * ‖B‖ * ‖V‖ ^ (s + 1)) ?_
  intro M
  rw [jetKernelOneStepDiagonalDerivative_apply]
  calc
    _ ≤ ∑ i : Fin (s + 2), ‖B (Function.update (fun _ => V) i M)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (s + 2), ‖B‖ * (‖M‖ * ‖V‖ ^ (s + 1)) := by
      apply Finset.sum_le_sum
      intro i _
      convert B.le_opNorm (Function.update (fun _ => V) i M) using 1
      congr 1
      have heq : (fun x => ‖Function.update (fun _ : Fin (s + 2) => V) i M x‖) =
          Function.update (fun _ => ‖V‖) i ‖M‖ := by
        funext x
        by_cases hx : x = i <;> simp [hx]
      rw [heq, Finset.prod_update_of_mem (Finset.mem_univ i)]
      simp [Finset.sdiff_singleton_eq_erase]
    _ = _ := by simp; ring

/-- The homogeneous coefficient gives its marked coefficient. -/
theorem jetKernelOneStepDiagonalDerivative_bound {k : ℕ}
    (B : ContinuousMultilinearMap ℂ (fun _ : Fin (k + 2) => E) F)
    (lam : ℝ) (V : E) (hB : ‖B‖ ≤ jetKernelOneStepMajorant k lam 1) :
    ‖jetKernelOneStepDiagonalDerivative B V‖ ≤
      jetKernelOneStepMarkedMajorant k lam ‖V‖ 1 := by
  calc
    _ ≤ (k + 2 : ℕ) * ‖B‖ * ‖V‖ ^ (k + 1) :=
      jetKernelOneStepDiagonalDerivative_norm_le B V
    _ ≤ (k + 2 : ℕ) * jetKernelOneStepMajorant k lam 1 * ‖V‖ ^ (k + 1) := by
      gcongr
    _ = _ := by
      simp only [jetKernelOneStepMajorant, jetKernelOneStepMarkedMajorant,
        Nat.cast_add, Nat.cast_ofNat, mul_one, one_pow, mul_pow, pow_succ]
      field_simp

/-- The marked coefficient is uniformly geometrically bounded on a
slightly larger ball than the small-activity ball. -/
theorem jetKernelOneStep_marked_uniform_bound (k : ℕ) (lam N : ℝ)
    (hlam : 0 ≤ lam) (hN : 0 ≤ N) (hsmall : lam * N ≤ 3 / 2) :
    jetKernelOneStepMarkedMajorant k lam N 1 ≤
      (3 / 2 : ℝ) * (3 / 4 : ℝ) ^ k := by
  calc
    _ ≤ lam * N * (lam * N) ^ k * (1 / 2 : ℝ) ^ k := by
      simp only [jetKernelOneStepMarkedMajorant, mul_one]
      exact div_le_self (by positivity) (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
    _ ≤ (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by
      gcongr
    _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num

/-- The normally convergent marked series is the Fréchet derivative of
the homogeneous series, and satisfies the differential bound.

`B k` is a continuous `(k+2)`-linear operator on the
kernel norm space, already including its normalized datum sum; `hB`
is exactly its homogeneous operator bound. `hlam` and `hsmall` describe
the positive coupling constant and the closed small-activity ball.
The first conclusion proves differentiability with the literal marked
sum; the second bounds the operator norm, uniformly over directions.
This is an analytic helper and does not assert `hB` for the contractions.
-/
theorem jetKernelOneStep_hasFDerivAt_series_of_operatorBounds [CompleteSpace F]
    (B : (k : ℕ) → ContinuousMultilinearMap ℂ (fun _ : Fin (k + 2) => E) F)
    (lam : ℝ) (hlam : 0 < lam)
    (hB : ∀ k, ‖B k‖ ≤ jetKernelOneStepMajorant k lam 1)
    (V : E) (hsmall : lam * ‖V‖ ≤ 1) :
    HasFDerivAt (fun W => ∑' k, B k (fun _ => W))
      (∑' k, jetKernelOneStepDiagonalDerivative (B k) V) V ∧
      ‖∑' k, jetKernelOneStepDiagonalDerivative (B k) V‖ ≤ 4 * lam * ‖V‖ := by
  have hbound (k : ℕ) (W : E) :
      ‖jetKernelOneStepDiagonalDerivative (B k) W‖ ≤
        jetKernelOneStepMarkedMajorant k lam ‖W‖ 1 :=
    jetKernelOneStepDiagonalDerivative_bound (B k) lam W (hB k)
  have hnorm := jetKernelOneStep_marked_sum_bound_of_homogeneous_bounds
    (fun k => jetKernelOneStepDiagonalDerivative (B k) V) lam ‖V‖ 1
    hlam.le (norm_nonneg _) (by norm_num) hsmall (fun k => hbound k V)
  refine ⟨?_, by simpa only [mul_one] using hnorm.2.2⟩
  let R : ℝ := 3 / (2 * lam)
  have hR : 0 < R := by dsimp [R]; positivity
  have hVR : ‖V‖ < R := by
    dsimp [R]
    apply (lt_div_iff₀ (by positivity : 0 < 2 * lam)).mpr
    nlinarith
  have hzero : Summable (fun k => B k (fun _ => (0 : E))) := by
    have hz (k : ℕ) : B k (fun _ => (0 : E)) = 0 :=
      (B k).map_coord_zero (0 : Fin (k + 2)) rfl
    simp only [hz]
    exact summable_zero
  apply hasFDerivAt_tsum_of_isPreconnected
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)).mul_left (3 / 2 : ℝ))
    Metric.isOpen_ball (convex_ball (0 : E) R).isPreconnected
    (fun k W _ => jetKernelOneStep_hasFDerivAt_diagonal (B k) W)
    (fun k W hW => (hbound k W).trans ?_)
    (Metric.mem_ball_self hR) hzero (by simpa using hVR)
  apply jetKernelOneStep_marked_uniform_bound k lam ‖W‖ hlam.le (norm_nonneg _)
  have hW' : ‖W‖ < R := by simpa using hW
  have h := mul_le_mul_of_nonneg_left hW'.le hlam.le
  have heq : lam * R = 3 / 2 := by dsimp [R]; field_simp
  linarith

end TiltedIsing.Impl.RG
