-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Norm convergence from the labelled entries of the joint UV series -/

public section

open Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Finite basis words control both convergence in multilinear operator
norm and the growth in degree, with a single exponential reserve. -/
theorem packet9UV_jointSeries_of_basisWords {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι] (b : Module.Basis ι ℂ E) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ),
      (∀ p : E [×n]→L[ℂ] ℂ, ∀ K : ℝ, 0 ≤ K →
        (∀ i : Fin n → ι, ‖p (b ∘ i)‖ ≤ K) → ‖p‖ ≤ K * A^n) ∧
      ∀ {Z : Type*} {l : Filter Z} (p : Z → (E [×n]→L[ℂ] ℂ))
        (v : (Fin n → ι) → ℂ),
        (∀ i, Tendsto (fun z => p z (b ∘ i)) l (𝓝 (v i))) →
        ∃ q : E [×n]→L[ℂ] ℂ, Tendsto p l (𝓝 q) := by
  classical
  let : FiniteDimensional ℂ E := b.finiteDimensional_of_finite
  let c (i : ι) : E →L[ℂ] ℂ := (b.coord i).toContinuousLinearMap
  let R : ℝ := 1 + ∑ i, ‖c i‖
  have hR : 0 < R :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hc (i : ι) : ‖c i‖ ≤ R := by
    have h := Finset.single_le_sum (f := fun j => ‖c j‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    dsimp [R]
    linarith
  let A := max 1 (Fintype.card ι : ℝ) * R
  have hA : 0 < A := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hR
  refine ⟨A, hA, fun n => ?_⟩
  let F (i : Fin n → ι) : E [×n]→L[ℂ] ℂ :=
    (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
      (fun j => c (i j))
  have hF (i : Fin n → ι) (x : Fin n → E) : F i x = ∏ j, c (i j) (x j) := by
    simp [F, ContinuousMultilinearMap.mkPiAlgebra_apply]
  have hNorm (i : Fin n → ι) : ‖F i‖ ≤ R^n := by
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro x
    rw [hF, norm_prod]
    calc
      _ ≤ ∏ j, R * ‖x j‖ := by
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ =>
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hc (i j)) (norm_nonneg _))
      _ = R^n * ∏ j, ‖x j‖ := by rw [Finset.prod_mul_distrib]; simp
  have hExpand (p : E [×n]→L[ℂ] ℂ) : p = ∑ i : Fin n → ι, p (b ∘ i) • F i := by
    ext x
    have hx : x = fun j => ∑ i, c i (x j) • b i := by
      funext j
      exact (b.sum_repr (x j)).symm
    calc
      p x = p.toMultilinearMap (fun j => ∑ i, c i (x j) • b i) := congrArg p hx
      _ = ∑ i : Fin n → ι, (∏ j, c (i j) (x j)) * p (b ∘ i) := by
        rw [p.toMultilinearMap.map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [p.toMultilinearMap.map_smul_univ] <;> rfl
      _ = (∑ i : Fin n → ι, p (b ∘ i) • F i) x := by
        simp only [sum_apply, smul_apply, hF, smul_eq_mul, mul_comm]
  refine ⟨fun p K hK hp => ?_, fun p v hv => ?_⟩
  · calc
      ‖p‖ = ‖∑ i : Fin n → ι, p (b ∘ i) • F i‖ := congrArg norm (hExpand p)
      _ ≤ ∑ i : Fin n → ι, ‖p (b ∘ i) • F i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n → ι, K * R^n :=
        Finset.sum_le_sum fun i _ => by
          rw [norm_smul]
          exact mul_le_mul (hp i) (hNorm i) (norm_nonneg _) hK
      _ = K * ((Fintype.card ι : ℝ) * R)^n := by
        simp [Fintype.card_fun, mul_pow, mul_assoc, mul_comm, mul_left_comm]
      _ ≤ K * A^n := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le) _) hK
  · refine ⟨∑ i : Fin n → ι, v i • F i, ?_⟩
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin n → ι))
      (fun i _ => (hv i).smul_const (F i))
    exact h.congr fun z => (hExpand (p z)).symm

end TiltedIsing.Impl.RG.Weak51
