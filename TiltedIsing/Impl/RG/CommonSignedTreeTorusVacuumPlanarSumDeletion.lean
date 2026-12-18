-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumForest
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! # Charge bordered Gram norms to the selected lines -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix
open scoped InnerProductSpace

private theorem vacuumPlanar_sqrt_le_cap_mul_exp
    {x c t : ℝ} (hx : 0 ≤ x) (hc : 1 ≤ c) (hxc : x ≤ c) (ht : 0 ≤ t) :
    Real.sqrt (x ^ 2 + t) ≤ c * Real.exp (t / 2) := by
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hc₀ (Real.exp_nonneg _), ?_⟩
  have hsq : x ^ 2 ≤ c ^ 2 := by nlinarith
  have hc₂ : 1 ≤ c ^ 2 := by nlinarith
  have he : 1 + t ≤ Real.exp t := by simpa [add_comm] using Real.add_one_le_exp t
  calc
    x ^ 2 + t ≤ c ^ 2 * (1 + t) := by nlinarith [mul_nonneg (sub_nonneg.mpr hc₂) ht]
    _ ≤ c ^ 2 * Real.exp t := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = (c * Real.exp (t / 2)) ^ 2 := by
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add, add_halves]

private theorem vacuumPlanar_prod_bordered_le
    {I : Type*} [Fintype I] (x c t : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : ∀ i, 1 ≤ c i) (hxc : ∀ i, x i ≤ c i)
    (ht : ∀ i, 0 ≤ t i) :
    (∏ i, Real.sqrt (x i ^ 2 + t i)) ≤ (∏ i, c i) * Real.exp ((∑ i, t i) / 2) := by
  calc
    _ ≤ ∏ i, c i * Real.exp (t i / 2) :=
      Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun i _ =>
        vacuumPlanar_sqrt_le_cap_mul_exp (hx i) (hc i) (hxc i) (ht i)
    _ = _ := by rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_div]

/-- The unit borders and the patch rows hit by deleted columns cost only
an exponential in the number of selected lines. Each intact occurrence
retains its original padded Gram cap, including a unit interior cap. -/
theorem vacuumPlanar_residualIntegral_mul_patch_le_of_selectedRowMass
    {V H : Type*} [Fintype V] [LinearOrder V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V) (C A : Matrix (Fin q) (Fin q) ℂ)
    (h : ContractionHistory q S.toList.length)
    (e f : Fin (q-S.toList.length) ⊕ Fin S.toList.length ≃ Fin q)
    (he : ∀ i, e (.inl i) = contractionResidualBlack h i)
    (hf : ∀ j, f (.inl j) = contractionResidualWhite h j)
    (hA : ∀ i j, w i ≠ w j → A i j = 0)
    (U W : Fin q → H) (hGram : ∀ i j, (C * A) i j = ⟪U i, W j⟫_ℂ)
    (u v : Fin q → ℝ) (hu : ∀ i, max 1 ‖U i‖ ≤ u i) (hv : ∀ j, max 1 ‖W j‖ ≤ v j)
    (K : ℝ) (hK : ∀ l, ∑ j, ‖A (f (.inr l)) j‖ ^ 2 ≤ K) :
    ‖outerResidualIntegral S b w h C‖ * ‖A.det‖ ≤
      ((∏ i, u i) * ∏ j, v j) * Real.exp ((1 + K) * (S.toList.length : ℝ) / 2) := by
  classical
  let d (i : Fin q) : EuclideanSpace ℂ (Fin S.toList.length) :=
    WithLp.toLp 2 fun l => if i = e (.inr l) then (1 : ℂ) else 0
  let a (j : Fin q) : EuclideanSpace ℂ (Fin S.toList.length) :=
    WithLp.toLp 2 fun l => A (f (.inr l)) j
  have hbase : ‖outerResidualIntegral S b w h C‖ * ‖A.det‖ ≤
      (∏ i, Real.sqrt (‖U i‖ ^ 2 + ‖d i‖ ^ 2)) *
        ∏ j, Real.sqrt (‖W j‖ ^ 2 + ‖a j‖ ^ 2) :=
    vacuumPlanar_residualIntegral_mul_patch_le_of_gram S b w C A h e f he hf hA U W hGram
  have hleft (i : Fin q) :
      ‖d i‖ ^ 2 = ∑ l : Fin S.toList.length, if i = e (.inr l) then (1 : ℝ) else 0 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro l _
    change ‖(if i = e (.inr l) then (1 : ℂ) else 0)‖ ^ 2 = _
    split_ifs <;> simp
  have hright (j : Fin q) : ‖a j‖ ^ 2 = ∑ l, ‖A (f (.inr l)) j‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  have hd : ∑ i, ‖d i‖ ^ 2 = (S.toList.length : ℝ) := by
    simp_rw [hleft]
    rw [Finset.sum_comm]
    simp
  have ha : ∑ j, ‖a j‖ ^ 2 ≤ (S.toList.length : ℝ) * K := by
    simp_rw [hright]
    rw [Finset.sum_comm]
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun l _ => hK l)
  have hu₁ (i : Fin q) : 1 ≤ u i := (le_max_left _ _).trans (hu i)
  have hv₁ (i : Fin q) : 1 ≤ v i := (le_max_left _ _).trans (hv i)
  have hl := vacuumPlanar_prod_bordered_le (fun i => ‖U i‖) u (fun i => ‖d i‖ ^ 2)
    (fun _ => norm_nonneg _) hu₁ (fun i => (le_max_right _ _).trans (hu i)) (fun _ => sq_nonneg _)
  have hr := vacuumPlanar_prod_bordered_le (fun j => ‖W j‖) v (fun j => ‖a j‖ ^ 2)
    (fun _ => norm_nonneg _) hv₁ (fun j => (le_max_right _ _).trans (hv j)) (fun _ => sq_nonneg _)
  apply hbase.trans
  calc
    _ ≤ ((∏ i, u i) * Real.exp ((∑ i, ‖d i‖ ^ 2) / 2)) *
        ((∏ j, v j) * Real.exp ((∑ j, ‖a j‖ ^ 2) / 2)) := by
      apply mul_le_mul hl hr (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
      exact mul_nonneg (Finset.prod_nonneg fun i _ => zero_le_one.trans (hu₁ i)) (Real.exp_nonneg _)
    _ = ((∏ i, u i) * ∏ j, v j) * Real.exp (((∑ i, ‖d i‖ ^ 2) + ∑ j, ‖a j‖ ^ 2) / 2) := by
      rw [add_div, Real.exp_add]
      ac_rfl
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (mul_nonneg
        (Finset.prod_nonneg fun i _ => zero_le_one.trans (hu₁ i))
        (Finset.prod_nonneg fun j _ => zero_le_one.trans (hv₁ j)))
      rw [hd]
      linarith

end TiltedIsing.Impl.RG.Packet3

