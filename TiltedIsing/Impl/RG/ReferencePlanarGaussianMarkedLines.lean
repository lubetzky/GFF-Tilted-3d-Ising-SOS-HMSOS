-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarGaussianCenteredLipschitz
public import TiltedIsing.Impl.RG.ReferencePlanarShellProductDifference

/-! # Centered Gaussian products with individual line costs

A graph displacement can affect different lines at different rates. The marked
line sum below retains each rate separately; identifying and summing the graph
integrands remains to be done.
-/

public section
open MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Product telescoping with a separate relative error on each line. -/
theorem referencePlanar_norm_prod_sub_le_sum_marked
    {ι : Type*} (S : Finset ι) (t p : ι → ℂ) (A e : ι → ℝ)
    (he : ∀ i ∈ S, 0 ≤ e i) (ht : ∀ i ∈ S, ‖t i‖ ≤ A i)
    (hp : ∀ i ∈ S, ‖p i‖ ≤ A i)
    (hd : ∀ i ∈ S, ‖t i - p i‖ ≤ e i * A i) :
    ‖(∏ i ∈ S, t i) - (∏ i ∈ S, p i)‖ ≤
      (∑ i ∈ S, e i) * ∏ i ∈ S, A i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hrest j (hj : j ∈ S) : j ∈ insert i S := Finset.mem_insert.mpr (Or.inr hj)
    have hAi : 0 ≤ A i := (norm_nonneg _).trans (ht i (Finset.mem_insert_self _ _))
    have hprod : ‖∏ j ∈ S, t j‖ ≤ ∏ j ∈ S, A j := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ht j (hrest j hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      Finset.sum_insert hi]
    have hsplit : t i * (∏ j ∈ S, t j) - p i * (∏ j ∈ S, p j) =
        (t i - p i) * (∏ j ∈ S, t j) +
          p i * ((∏ j ∈ S, t j) - (∏ j ∈ S, p j)) := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    calc
      _ ≤ (e i * A i) * (∏ j ∈ S, A j) +
          A i * ((∑ j ∈ S, e j) * (∏ j ∈ S, A j)) :=
        add_le_add
          (mul_le_mul (hd i (Finset.mem_insert_self _ _)) hprod (norm_nonneg _)
            (mul_nonneg (he i (Finset.mem_insert_self _ _)) hAi))
          (mul_le_mul (hp i (Finset.mem_insert_self _ _))
            (ih (fun j hj => he j (hrest j hj)) (fun j hj => ht j (hrest j hj))
              (fun j hj => hp j (hrest j hj)) (fun j hj => hd j (hrest j hj)))
            (norm_nonneg _) hAi)
      _ = _ := by ring

/-- A centered Gaussian insertion in a product is controlled by the sum of
individual line Lipschitz costs and the Gaussian first moment. -/
theorem referencePlanar_gaussian_centered_product_le_of_line_bounds
    {ι : Type*} (S : Finset ι) (f : ι → ℝ × ℝ → ℂ) (A L : ι → ℝ)
    (hL : ∀ i ∈ S, 0 ≤ L i)
    (hf : Integrable (fun y => referencePlanar_gaussianPotential y * ∏ i ∈ S, f i y))
    (hbound : ∀ y i, i ∈ S → ‖f i y‖ ≤ A i)
    (hdiff : ∀ y i, i ∈ S → ‖f i y - f i 0‖ ≤
      (L i * (|y.1| + |y.2|)) * A i) :
    ‖(∫ y, referencePlanar_gaussianPotential y * ∏ i ∈ S, f i y) -
      ∏ i ∈ S, f i 0‖ ≤
      ((∑ i ∈ S, L i) * ∏ i ∈ S, A i) *
        ∫ y : ℝ × ℝ, Real.pi⁻¹ * (|y.1| + |y.2|) *
          Real.exp (-y.1 ^ 2 - y.2 ^ 2) := by
  have hA : 0 ≤ ∏ i ∈ S, A i :=
    Finset.prod_nonneg fun i hi => (norm_nonneg _).trans (hbound 0 i hi)
  apply referencePlanar_gaussian_centered_le_coordinate_lipschitz _ _
    (mul_nonneg (Finset.sum_nonneg hL) hA) hf
  intro y
  have h := referencePlanar_norm_prod_sub_le_sum_marked S (fun i => f i y)
    (fun i => f i 0) A (fun i => L i * (|y.1| + |y.2|))
    (fun i hi => mul_nonneg (hL i hi) (by positivity))
    (fun i hi => hbound y i hi) (fun i hi => hbound 0 i hi)
    (fun i hi => hdiff y i hi)
  rw [← Finset.sum_mul] at h
  convert h using 1 <;> ring

/-- Every actual planar Gaussian potential line has the same global envelope. -/
theorem referencePlanar_gaussianPotential_norm_le (y : ℝ × ℝ) :
    ‖referencePlanar_gaussianPotential y‖ ≤ Real.pi⁻¹ := by
  unfold referencePlanar_gaussianPotential
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    Real.pi⁻¹ * Real.exp (-(y.1 ^ 2 + y.2 ^ 2)) ≤ Real.pi⁻¹ * 1 := by
      gcongr
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y.1, sq_nonneg y.2])
    _ = _ := mul_one _

end TiltedIsing.Impl.RG
