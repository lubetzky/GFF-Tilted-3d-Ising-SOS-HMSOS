-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTotalOrder
import Mathlib.Tactic

/-! # Absolute endpoint-order mass inside the spatial sum

For a fixed shell arity, summing the absolute endpoint orders first
inserts a single positive support activity at every vertex. The
finite BBF tuple bound can then be applied to these summed activities.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.Grassmann

private theorem tsum_prod_incomingOrders {r : ℕ} (F : Fin r → ℕ → ℝ≥0∞) :
    (∑' n : Fin r → ℕ, ∏ i, F i (n i)) = ∏ i, ∑' n, F i n := by
  induction r with
  | zero =>
    letI : Fintype (Fin 0 → ℕ) := Fintype.ofFinite _
    simp
  | succ r ih =>
    let e := Fin.consEquiv (fun _ : Fin (r+1) => ℕ)
    let g (n : Fin r → ℕ) := ∏ i : Fin r, F i.succ (n i)
    have he (p : ℕ × (Fin r → ℕ)) : (∏ i, F i (e p i)) = F 0 p.1 * g p.2 := by
      rw [Fin.prod_univ_succ]
      rfl
    rw [← e.tsum_eq]
    simp only [he, ENNReal.tsum_prod', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, Fin.prod_univ_succ]
    exact congrArg ((∑' n, F 0 n) * ·) (ih _)

/-- Passing the absolute order sum inside a fixed-arity cumulant
costs the pointwise sum of the incoming absolute support coefficients.
This estimate holds for any linear coordinate test. -/
theorem tsum_norm_siteMixedLogCoefficient_le_supportMass {d r : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ)
    (W : Fin (r+1) → ℕ → Algebra d) (p : Algebra d →ₗ[ℂ] ℂ) :
    (∑' n : Fin (r+1) → ℕ, ENNReal.ofReal ‖p (siteMixedLogCoefficient C
      (fun i => W i (n i)))‖) ≤
      ∑ τ : Fin (r+1) → Finset (Fin (2*d)),
        (∏ i, ∑' q, ENNReal.ofReal ‖(monomialBasis d).repr (W i q) (τ i)‖) *
          ENNReal.ofReal ‖p (siteMixedLogCoefficient C (fun i => monomialBasis d (τ i)))‖ := by
  let c (i : Fin (r+1)) (n : ℕ) (S : Finset (Fin (2*d))) :=
    ENNReal.ofReal ‖(monomialBasis d).repr (W i n) S‖
  let D (τ : Fin (r+1) → Finset (Fin (2*d))) :=
    ENNReal.ofReal ‖p (siteMixedLogCoefficient C (fun i => monomialBasis d (τ i)))‖
  have hstep (n : Fin (r+1) → ℕ) : ENNReal.ofReal ‖p (siteMixedLogCoefficient C (fun i => W i (n i)))‖ ≤
      ∑ τ, (∏ i, c i (n i) (τ i)) * D τ := by
    rw [siteMixedLogCoefficient_eq_sum, map_sum]
    refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    refine Finset.sum_le_sum fun τ _ => ?_
    simp only [map_smul, smul_eq_mul, norm_mul, norm_prod]
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => norm_nonneg _),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
  refine (ENNReal.tsum_le_tsum hstep).trans_eq ?_
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [ENNReal.tsum_mul_right, tsum_prod_incomingOrders (fun i n => c i n (τ i))]

end TiltedIsing.Impl.Reference.SiteCluster
