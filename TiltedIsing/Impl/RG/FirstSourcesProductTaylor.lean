-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesProductExpansion
import Mathlib.Tactic

/-! # Joint homogeneous Taylor maps of mixed source factors

The maps retain every source occurrence. A pure source must supply at
least one Taylor mark, which is the analytic smallness used at Step 6 of the proof of Proposition 5.12 [`st:first-sources`].
-/

@[expose] public section
open Classical
open scoped BigOperators Topology
namespace TiltedIsing.Impl.RG

/-- The positive coefficient of a product of exponential Taylor factors. -/
noncomputable def firstSourceProductTaylorScalar {m : ℕ}
    (pure : Fin m → Bool) (n : Fin m → ℕ) : ℝ :=
  ∏ v, firstSource_expMajorant (pure v) 1 (n v)

/-- Concatenate the source slots of every vertex into one homogeneous
multilinear map. Each retained slot is its original source linear form. -/
noncomputable def firstSourceProductTaylorMap {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}
    (l : Fin m → E →L[ℂ] ℂ) (pure : Fin m → Bool) (X : ℂ) (n : Fin m → ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin (∑ v, n v) => E) ℂ :=
  (X * (firstSourceProductTaylorScalar pure n : ℂ)) •
    (ContinuousMultilinearMap.mkPiAlgebraFin ℂ (∑ v, n v) ℂ).compContinuousLinearMap
      (fun j => l ((finSigmaFinEquiv (n := n)).symm j).1)

theorem firstSourceProductTaylorMap_diagonal {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}
    (l : Fin m → E →L[ℂ] ℂ) (pure : Fin m → Bool) (X : ℂ) (n : Fin m → ℕ) (y : E) :
    firstSourceProductTaylorMap l pure X n (fun _ => y) =
      X * ∏ v, firstSource_expCoefficient (pure v) (l v y) (n v) := by
  have he : (∏ j : Fin (∑ v, n v), l ((finSigmaFinEquiv (n := n)).symm j).1 y) =
      ∏ v, (l v y)^(n v) := by
    rw [← (finSigmaFinEquiv (n := n)).prod_comp]
    simp only [Equiv.symm_apply_apply,Fintype.prod_sigma,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin]
  simp only [firstSourceProductTaylorMap,ContinuousMultilinearMap.smul_apply,smul_eq_mul,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply,List.prod_ofFn,he,mul_assoc]
  congr 1
  rw [firstSourceProductTaylorScalar,Complex.ofReal_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v hv
  unfold firstSource_expMajorant firstSource_expCoefficient
  split_ifs <;> simp [div_eq_mul_inv,mul_comm]

/-- The operator norm of each joint coefficient is controlled by the
positive Taylor envelope. There is no source-space dimension constant.
-/
theorem firstSourceProductTaylorMap_norm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}
    (l : Fin m → E →L[ℂ] ℂ) (pure : Fin m → Bool) (X : ℂ) (n : Fin m → ℕ)
    (r : ℝ) (hr : 0 ≤ r) :
    ‖firstSourceProductTaylorMap l pure X n‖ * r^(∑ v, n v) ≤
      ‖X‖ * ∏ v, firstSource_expMajorant (pure v) (r*‖l v‖) (n v) := by
  have hc : 0 ≤ firstSourceProductTaylorScalar pure n :=
    Finset.prod_nonneg (fun v _ => firstSource_expMajorant_nonneg _ zero_le_one _)
  have hn := (ContinuousMultilinearMap.mkPiAlgebraFin ℂ (∑ v, n v) ℂ).norm_compContinuousLinearMap_le
    (fun j => l ((finSigmaFinEquiv (n := n)).symm j).1)
  have he : (∏ j : Fin (∑ v, n v), ‖l ((finSigmaFinEquiv (n := n)).symm j).1‖) =
      ∏ v, ‖l v‖^(n v) := by
    rw [← (finSigmaFinEquiv (n := n)).prod_comp]
    simp only [Equiv.symm_apply_apply,Fintype.prod_sigma,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin]
  rw [ContinuousMultilinearMap.norm_mkPiAlgebraFin,one_mul,he] at hn
  calc
    _ ≤ (‖X‖ * firstSourceProductTaylorScalar pure n * (∏ v, ‖l v‖^(n v))) * r^(∑ v, n v) := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
      simp only [firstSourceProductTaylorMap,norm_smul,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by
      rw [← Finset.prod_pow_eq_pow_sum Finset.univ n r,firstSourceProductTaylorScalar]
      simp only [mul_assoc]
      congr 1
      rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro v hv
      unfold firstSource_expMajorant
      split_ifs <;> simp [mul_pow,div_eq_mul_inv]
      <;> ring

/-- Absolute expansion of each complete tuple in its original mixed
source factors, before summing input tuples. -/
theorem firstSourceProductTaylorMap_hasSum {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ}
    (l : Fin m → E →L[ℂ] ℂ) (pure : Fin m → Bool) (X : ℂ) (y : E) :
    HasSum (fun n : Fin m → ℕ => firstSourceProductTaylorMap l pure X n (fun _ => y))
      (X * ∏ v, if pure v then Complex.exp (l v y)-1 else Complex.exp (l v y)) := by
  simpa only [firstSourceProductTaylorMap_diagonal] using
    ((firstSource_fin_product_hasSum m (fun v => firstSource_expCoefficient (pure v) (l v y))
      (fun v => if pure v then Complex.exp (l v y)-1 else Complex.exp (l v y))
      (fun v => firstSource_expCoefficient_norm_summable _ _)
      (fun v => firstSource_expCoefficient_hasSum _ _)).2.mul_left X)

end TiltedIsing.Impl.RG
