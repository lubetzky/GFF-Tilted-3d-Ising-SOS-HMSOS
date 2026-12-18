-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVShellGram
public import TiltedIsing.Impl.RG.ReferenceUVTorusBBFPushforward
import TiltedIsing.Impl.RG.FirstTreesCumulant
import Mathlib.Tactic

/-! # Gram bound of the actual torus shell residual minor -/

public section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG

open Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- Opposite chiralities occupy orthogonal copies of the same
finite-mode Gram space. The black–white sign is included in the
white vector. -/
theorem referenceUV_torusShellOccurrence_gram
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ) (j : ℤ) (hj : 0 ≤ j)
    {m : ℕ} (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ) :
    let ρ := infraredDiscreteMomentumMeasure (referenceUV_shellActive L hL M j)
      (fun k => referenceDensityShellMomentum L k.1) (L^2)⁻¹
    let H := PiLp 2 (fun _ : Bool => Lp ℂ 2 ρ)
    let R := Real.sqrt (1000 * (2 : ℝ)^j)
    ∃ U V : Fin m → H,
      referenceUV_torusOccurrenceCovariance L hL M (j-1) 1 χ ψ x y =
        Matrix.of (fun i k => ⟪U i, V k⟫_ℂ) ∧
      (∀ i, ‖U i‖ ≤ R) ∧ (∀ i, ‖V i‖ ≤ R) := by
  classical
  intro ρ H R
  choose A B hpair hA hB using referenceUV_finiteShell_gram L hL hL₁ M j hj
  let U : Fin m → H := fun i => PiLp.single 2 (χ i) (A (χ i) (x i))
  let V : Fin m → H := fun i => PiLp.single 2 (ψ i) (-B (ψ i) (y i))
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hsq : R^2 = 1000 * (2 : ℝ)^j := Real.sq_sqrt (by positivity)
  refine ⟨U, V, ?_, ?_, ?_⟩
  · ext i k
    have hij : referenceUV_spatialBand L hL M (j-1) 1 (χ i) (x i-y k) =
        referenceDensityFiniteTorusShellKernel L hL M j (χ i) (x i-y k) := by
      simp [referenceUV_spatialBand]
    have hp (ω) : referenceDensityFiniteTorusShellKernel L hL M j ω (x i-y k) =
        ⟪A ω (x i), B ω (y k)⟫_ℂ := hpair ω _ _
    simp only [referenceUV_torusOccurrenceCovariance, Matrix.of_apply, hij, hp]
    rw [PiLp.inner_apply (f := fun _ : Bool => Lp ℂ 2 ρ) (U i) (V k)]
    cases hc : χ i <;> cases hd : ψ k <;>
      simp [U, V, hc, hd, PiLp.single_apply, Fintype.sum_bool]
  · intro i
    have hu : ‖U i‖ = ‖A (χ i) (x i)‖ :=
      PiLp.norm_single 2 (fun _ : Bool => Lp ℂ 2 ρ) (χ i) _
    rw [hu]
    apply (sq_le_sq₀ (norm_nonneg _) hR).mp
    rw [hsq]
    exact hA (χ i) (x i)
  · intro i
    have hv : ‖V i‖ = ‖-B (ψ i) (y i)‖ :=
      PiLp.norm_single 2 (fun _ : Bool => Lp ℂ 2 ρ) (ψ i) _
    rw [hv, norm_neg]
    apply (sq_le_sq₀ (norm_nonneg _) hR).mp
    rw [hsq]
    exact hB (ψ i) (y i)

/-- The integrated residual determinant of an actual spatial shell
history pays one shell Gram factor for each uncontracted pair.
The bound is uniform on the full position carrier, including collisions. -/
theorem referenceUV_torusShellResidualIntegral_le
    {V : Type*} [Fintype V] [LinearOrder V]
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ) (j : ℤ) (hj : 0 ≤ j)
    {m : ℕ} (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ)
    (S : Finset (ForestPair V)) (b w : Fin m → V)
    (H : ContractionHistory m S.toList.length) :
    let C := referenceUV_torusOccurrenceCovariance L hL M (j-1) 1 χ ψ x y
    ‖∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S b w C t H).det‖ ≤
      (1000 * (2 : ℝ)^j)^(m-S.toList.length) := by
  intro C
  obtain ⟨u, v, hC, hu, hv⟩ := referenceUV_torusShellOccurrence_gram L hL hL₁ M j hj χ ψ x y
  change C = _ at hC
  rw [hC]
  let R := Real.sqrt (1000 * (2 : ℝ)^j)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hsq : R*R = 1000 * (2 : ℝ)^j := Real.mul_self_sqrt (by positivity)
  have h1 := firstTreeResidualIntegral_le S b w u v H
  refine h1.trans ?_
  unfold firstTreeResidualGramWeight
  calc
    _ ≤ (∏ _ : Fin (m - S.toList.length), R) *
        (∏ _ : Fin (m - S.toList.length), R) :=
      mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hu _))
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hv _))
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
    _ = _ := by simp [← mul_pow, hsq]

/-- The signed BBF coefficient is bounded by its exact tree-line
covariances and a Gram factor for each pair in the residual determinant.
The surviving wedge coefficient is kept in the bound. -/
theorem referenceUV_torusShellMarkedCoefficient_le
    {V : Type*} [Fintype V] [LinearOrder V] {m d t : ℕ}
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ) (j : ℤ) (hj : 0 ≤ j)
    (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ)
    (a : GaussianOccurrenceFamily V (m+m+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d))) :
    let C := referenceUV_torusOccurrenceCovariance L hL M (j-1) 1 χ ψ x y
    ‖gaussianMarkedTreeCoefficient a id id e C u‖ ≤
      ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        a.blackVertex a.whiteVertex,
        (‖contractionCovarianceProduct C H‖ * (1000 * (2 : ℝ)^j)^(m-S.toList.length)) *
          ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ t e)‖ := by
  classical
  intro C
  have hwick : ‖a.wickSign‖ = 1 := by
    obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm ε
  unfold gaussianMarkedTreeCoefficient
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun H _ => ?_)
  have hH : ‖(contractionHistorySign H : ℂ)‖ = 1 :=
    firstTree_unitSign_norm (contractionHistorySign H)
  simp only [Matrix.submatrix_id_id, map_smul, norm_smul, norm_mul, hwick, hH, mul_one, one_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (referenceUV_torusShellResidualIntegral_le L hL hL₁ M j hj χ ψ x y S a.blackVertex a.whiteVertex H)
    (norm_nonneg _)

end TiltedIsing.Impl.RG
