-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceAbsorbedShellGram
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellResidualGram
import Mathlib.Tactic

/-! # The absorbed covariance in the signed spatial BBF coefficient -/

public section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG

open Grassmann
open TiltedIsing.Impl.Reference GMT20Parameters

/-- The actual spatial covariance on the black and white occurrences.
Different chiralities are orthogonal. -/
@[expose] noncomputable def o4SpatialAbsorbedOccurrenceCovariance {m : ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (j : ℤ) (z : ℂ)
    (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i k => if χ i = ψ k then
    -o4SpatialWeightedShellKernel L hL M j (χ i) (o4SpatialAbsorptionFactor j z) (x i-y k)
    else 0

/-- The occurrence matrix used in the BBF estimate is the position
contraction of the actual S5 Wick matrix at the same period, scale
and scalar. -/
theorem o4SpatialAbsorbedOccurrenceCovariance_eq_positionProbe
    {m : ℕ} (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (N j : ℕ) (L : ℝ) (hL : 0 < L) (z : ℂ) (χ ψ : Fin m → Bool)
    (x y : Fin m → ℝ × ℝ) :
    let S := D.shell.dStar.val * L
    let hS := mul_pos D.shell.dStar.property hL
    let P := gmt20MatchingParameters D
    let C := o4SpatialModeCovariance D N L hL
      (P.shellCovariance (o4UVRadius D N) L (N+j) z)
    o4SpatialAbsorbedOccurrenceCovariance S hS N (-(j : ℤ)) z χ ψ x y =
      Matrix.of (fun i k => ∑ b, ∑ w,
        referenceUV_positionProbe S hS N (χ i) (x i) b * C b w *
          referenceUV_positionProbe S hS N (ψ k) (-(y k)) w) := by
  intro S hS P C
  ext i k
  exact (o4SpatialAbsorbed_positionProbe_contract D hχ N j L hL z
    (χ i) (ψ k) (x i) (y k)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Opposite chiralities occupy orthogonal copies of the same
finite-mode Gram space. The black–white sign is included in the
white vector. -/
theorem o4SpatialAbsorbedOccurrence_gram
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ) (j : ℤ) (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    {m : ℕ} (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ) :
    let ρ := infraredDiscreteMomentumMeasure (referenceUV_shellActive L hL M j)
      (fun k => referenceDensityShellMomentum L k.1) (L^2)⁻¹
    let H := PiLp 2 (fun _ : Bool => Lp ℂ 2 ρ)
    let R := Real.sqrt (3*(1000 * (2 : ℝ)^j))
    ∃ U V : Fin m → H,
      o4SpatialAbsorbedOccurrenceCovariance L hL M j z χ ψ x y =
        Matrix.of (fun i k => ⟪U i, V k⟫_ℂ) ∧
      (∀ i, ‖U i‖ ≤ R) ∧ (∀ i, ‖V i‖ ≤ R) := by
  classical
  intro ρ H R
  choose A B hpair hA hB using fun ω => o4SpatialAbsorbedShell_gram L hL hL₁ M j ω z hz
  let U : Fin m → H := fun i => PiLp.single 2 (χ i) (A (χ i) (x i))
  let V : Fin m → H := fun i => PiLp.single 2 (ψ i) (-B (ψ i) (y i))
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hsq : R^2 = 3*(1000 * (2 : ℝ)^j) := Real.sq_sqrt (by positivity)
  refine ⟨U, V, ?_, ?_, ?_⟩
  · ext i k
    simp only [o4SpatialAbsorbedOccurrenceCovariance, Matrix.of_apply, hpair]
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

/-- The whole position determinant costs one Gram factor for each
contracted pair, with exponential dependence on the degree. -/
theorem o4SpatialAbsorbedOccurrence_det_norm_le
    {m : ℕ} (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ) (h : ℤ)
    (z : ℂ) (hz : ‖z‖ ≤ 1/2) (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ) :
    ‖(o4SpatialAbsorbedOccurrenceCovariance L hL M h z χ ψ x y).det‖ ≤
      (3*(1000*(2 : ℝ)^h))^m := by
  obtain ⟨A,B,hAB,hA,hB⟩ := o4SpatialAbsorbedOccurrence_gram L hL hL₁ M h z hz χ ψ x y
  rw [hAB]
  let R := Real.sqrt (3*(1000*(2 : ℝ)^h))
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hsq : R*R = 3*(1000*(2 : ℝ)^h) := Real.mul_self_sqrt (by positivity)
  refine (gramHadamardNode m A B).trans ?_
  calc
    (∏ i, ‖A i‖) * (∏ i, ‖B i‖) ≤ (∏ _ : Fin m, R) * (∏ _ : Fin m, R) :=
      mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hA i))
        (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hB i))
        (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
    _ = _ := by simp [← mul_pow, hsq]

/-- The integrated residual determinant of an actual spatial shell
history pays one shell Gram factor for each uncontracted pair.
The bound is uniform on the full position carrier, including collisions. -/
theorem o4SpatialAbsorbedResidualIntegral_le
    {V : Type*} [Fintype V] [LinearOrder V]
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ) (j : ℤ) (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    {m : ℕ} (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ)
    (S : Finset (ForestPair V)) (b w : Fin m → V)
    (H : ContractionHistory m S.toList.length) :
    let C := o4SpatialAbsorbedOccurrenceCovariance L hL M j z χ ψ x y
    ‖∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S b w C t H).det‖ ≤
      (3*(1000 * (2 : ℝ)^j))^(m-S.toList.length) := by
  intro C
  obtain ⟨u, v, hC, hu, hv⟩ := o4SpatialAbsorbedOccurrence_gram L hL hL₁ M j z hz χ ψ x y
  change C = _ at hC
  rw [hC]
  let R := Real.sqrt (3*(1000 * (2 : ℝ)^j))
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hsq : R*R = 3*(1000 * (2 : ℝ)^j) := Real.mul_self_sqrt (by positivity)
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
theorem o4SpatialAbsorbedMarkedCoefficient_le
    {V : Type*} [Fintype V] [LinearOrder V] {m d t : ℕ}
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ) (j : ℤ) (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ)
    (a : GaussianOccurrenceFamily V (m+m+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d))) :
    let C := o4SpatialAbsorbedOccurrenceCovariance L hL M j z χ ψ x y
    ‖gaussianMarkedTreeCoefficient a id id e C u‖ ≤
      ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        a.blackVertex a.whiteVertex,
        (‖contractionCovarianceProduct C H‖ * (3*(1000 * (2 : ℝ)^j))^(m-S.toList.length)) *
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
    (o4SpatialAbsorbedResidualIntegral_le L hL hL₁ M j z hz χ ψ x y S a.blackVertex a.whiteVertex H)
    (norm_nonneg _)

end TiltedIsing.Impl.RG
