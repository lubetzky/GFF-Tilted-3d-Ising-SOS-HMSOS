-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedDilation
import all TiltedIsing.Impl.Reference.PlaneRatioLineMass
import all TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledResidual
import Mathlib.Tactic

/-! # Variation of a signed plane residual determinant in the incoming ratio -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter Metric TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters
open scoped Topology InnerProductSpace BigOperators

/-- The difference at two prescribed ratios retains the Gram bound for the
whole residual determinant, with the scale factor of each remaining leg.
The ratio is varied inside the half-disc before passing to infinite period. -/
theorem norm_nativeSquarePlanarResidualDet_sub_le
    {V : Type*} [Fintype V] [LinearOrder V]
    (D : AdaptedInfraredCutoffData) (j : ℕ) {z z' : ℂ}
    (hz : ‖z‖ ≤ 1 / 4) (hz' : ‖z'‖ ≤ 1 / 4)
    {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2))
    (S : Finset (ForestPair V)) (b w : Fin q → V) (t : S → ℝ)
    (H : ContractionHistory q S.toList.length) :
    let C (a : ℂ) := nativeSquarePlanarPlacementCovarianceAtRatio D a j χ ψ u v d e
    let R (a : ℂ) := (wickResidualMatrix S b w (C a) t H).det
    let r := ((2 : ℝ)^j)⁻¹
    let k := (∑ i, (d (contractionResidualBlack H i)).length) +
      (∑ i, (e (contractionResidualWhite H i)).length)
    ‖R z - R z'‖ ≤ 8 * (((384/Real.pi^2)*r)^(q-S.toList.length) * (2*r)^k) * ‖z-z'‖ := by
  classical
  intro C R r k
  let c := packet7InitialRadius D
  let P := packet7C3Parameters D
  let s := c / 2
  have hc : 0 < c := packet7InitialRadius_pos D
  have hs : 0 < s := half_pos hc
  have hr : 0 < r := by dsimp [r]; positivity
  let a : ℂ := -(P.sqrtDisc : ℂ) / (s : ℂ)
  let N := q - S.toList.length
  let B := contractionResidualBlack H
  let W := contractionResidualWhite H
  let U (i : Fin N) : ℤˣ × (ℝ × ℝ) := (if χ (B i) then 1 else -1, -(s⁻¹ • u (B i)))
  let Z (l : Fin N) : ℤˣ × (ℝ × ℝ) := (if ψ (W l) then 1 else -1, -(s⁻¹ • v (W l)))
  let du (i : Fin N) := ((d (B i)).count 0, (d (B i)).count 1)
  let dv (l : Fin N) := ((e (W l)).count 0, (e (W l)).count 1)
  obtain ⟨F, hF, hF₁⟩ := forestInterpolation_exists_complex_unit_gram
    (forestEdgeSetGraph (fun p : ForestPair V => p.1.1) (fun p : ForestPair V => p.1.2) S)
    (forestEdgeParameters (fun p : ForestPair V => p.1.1) (fun p : ForestPair V => p.1.2) S t)
  let X (i : Fin N) : ℂ := a * (-(s : ℂ)⁻¹)^(d (B i)).length
  let Y (l : Fin N) : ℂ := (-(s : ℂ)⁻¹)^(e (W l)).length
  let M (line : ℂ → ℤˣ → ℕ → ℕ → (ℝ × ℝ) → ℂ) (z : ℂ) :
      Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i l =>
    ⟪F (b (B i)), F (w (W l))⟫_ℂ *
      (if (U i).1 = (Z l).1 then (-1 : ℂ)^((dv l).1+(dv l).2) *
        line z (U i).1 ((du i).1+(dv l).1) ((du i).2+(dv l).2) ((U i).2-(Z l).2) else 0)
  let torus (L : ℝ) (z : ℂ) (w : ℤˣ) (a b : ℕ) (x : ℝ × ℝ) :=
    absorbedTorusShellCoordinate P c L j z w a b x
  let plane (z : ℂ) (w : ℤˣ) (a b : ℕ) (x : ℝ × ℝ) :=
    shellMultiPartial (shellInverseFourierInterpolation (P.shellMultiplier c j z w)) (a,b) x
  let G (L : ℝ) (z : ℂ) := (M (torus L) z).det
  let Γ := (192*c/(Real.pi^2*P.sqrtDisc))*r
  let P₀ := (∏ i : Fin N, Real.sqrt Γ * (c*r)^((du i).1+(du i).2)) *
    (∏ l : Fin N, Real.sqrt Γ * (c*r)^((dv l).1+(dv l).2))
  have hG (L : ℝ) (hL : 0 < L) (z : ℂ) (hz : ‖z‖ ≤ 1/2) : ‖G L z‖ ≤ P₀ :=
    norm_det_absorbedTorusShell_coordinateInterpolated_le P hc hL j hz U Z du dv
      (F ∘ b ∘ B) (F ∘ w ∘ W) (fun _ => hF₁ _) (fun _ => hF₁ _)
  have hDiff (L : ℝ) : DifferentiableOn ℂ (G L) (ball 0 (1 / 2)) := by
    unfold G
    simp only [Matrix.det_apply']
    refine DifferentiableOn.fun_sum fun p _ => DifferentiableOn.const_mul ?_ _
    refine DifferentiableOn.fun_finsetProd fun l _ => ?_
    simp only [M, Matrix.of_apply]
    split_ifs
    · exact ((absorbedTorusShellCoordinate_differentiableOn_ratio P c L j _ _ _ _).const_mul
        _).const_mul _
    · exact (differentiableOn_const (c := (0 : ℂ))).const_mul _
  have hlim (z : ℂ) (hz : ‖z‖ ≤ 1/4) :
      Tendsto (fun L => G L z) atTop (𝓝 (M plane z).det) := by
    have hdet := (continuous_id : Continuous (id : Matrix (Fin N) (Fin N) ℂ → _)).matrix_det
    apply (hdet.tendsto (M plane z)).comp
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun l => ?_
    by_cases h : (U i).1 = (Z l).1
    · simpa only [M, Matrix.of_apply, if_pos h, torus, plane] using
        ((absorbedTorusShellCoordinate_tendsto_plane_ratio P hc
          ((du i).1+(dv l).1) ((du i).2+(dv l).2) j z
          (hz.trans (by norm_num)) (U i).1 ((U i).2-(Z l).2)).const_mul
          ((-1 : ℂ)^((dv l).1+(dv l).2))).const_mul ⟪F (b (B i)), F (w (W l))⟫_ℂ
    · simp only [M, Matrix.of_apply, if_neg h, mul_zero]
      exact tendsto_const_nhds
  have hsub : ‖(M plane z).det - (M plane z').det‖ ≤ 8 * P₀ * ‖z-z'‖ := by
    apply le_of_tendsto (((hlim z hz).sub (hlim z' hz')).norm)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hderiv (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) (1/4)) :
        ‖deriv (G L) x‖ ≤ 8 * P₀ := by
      have hsub : closedBall x (1/8) ⊆ ball (0 : ℂ) (1/2) := by
        intro y hy
        exact mem_ball.mpr ((dist_triangle y x 0).trans_lt
          (by linarith only [mem_closedBall.mp hy, mem_closedBall.mp hx]))
      have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        (by norm_num : (0 : ℝ) < 1/8) ((hDiff L).diffContOnCl_ball hsub)
        (fun y hy => hG L hL y (mem_ball_zero_iff.mp (hsub (sphere_subset_closedBall hy))).le)
      convert h using 1 <;> ring
    have hAt (x : ℂ) (hx : x ∈ closedBall (0 : ℂ) (1/4)) :=
      (hDiff L).differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp hx).trans_lt (by norm_num))))
    exact (convex_closedBall (0 : ℂ) (1/4)).norm_image_sub_le_of_norm_deriv_le hAt hderiv
      (mem_closedBall_zero_iff.mpr hz') (mem_closedBall_zero_iff.mpr hz)
  have hM (z : ℂ) : wickResidualMatrix S b w (C z) t H =
      Matrix.diagonal X * M plane z * Matrix.diagonal Y := by
    ext i l
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, M, Matrix.of_apply]
    change (_ : ℂ) * C z (B i) (W l) = _
    rw [← hF (b (B i)) (w (W l))]
    have hpos : (U i).2 - (Z l).2 = s⁻¹ • (v (W l) - u (B i)) := by
      simp only [U, Z, smul_sub]
      abel
    have hχ : (U i).1 = (Z l).1 ↔ χ (B i) = ψ (W l) := by
      change ((if χ (B i) then 1 else -1 : ℤˣ) = (if ψ (W l) then 1 else -1)) ↔ _
      cases χ (B i) <;> cases ψ (W l) <;> decide
    rw [hpos, if_congr hχ rfl rfl]
    by_cases hh : χ (B i) = ψ (W l)
    · simp only [C, nativeSquarePlanarPlacementCovarianceAtRatio, Matrix.of_apply,
        hh, ite_true, X, Y, du, dv, count_coordinates, U, plane]
      have hf (x : ℂ) (m n : ℕ) :
          x^(m+n) * (-1 : ℂ)^m = (-x)^m * (-1 : ℂ)^n * (-x)^n := by
        have hneg (p : ℕ) : (-x)^p = (-1 : ℂ)^p * x^p := by
          rw [← neg_one_mul x, mul_pow]
        rw [pow_add, hneg m, hneg n]
        have hn : (-1 : ℂ)^n * (-1 : ℂ)^n = 1 := by rw [← mul_pow]; simp
        calc
          _ = (x^m * x^n * (-1 : ℂ)^m) * ((-1 : ℂ)^n * (-1 : ℂ)^n) := by rw [hn, mul_one]
          _ = _ := by ac_rfl
      rw [hf]
      change _ * (a * _ * _) = _
      ac_rfl
    · simp only [C, nativeSquarePlanarPlacementCovarianceAtRatio, Matrix.of_apply,
        ite_eq_right hh, mul_zero, zero_mul]
  have hR (z : ℂ) : R z = ((∏ i, X i) * ∏ l, Y l) * (M plane z).det := by
    dsimp only [R]
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    ac_rfl
  rw [hR z, hR z', ← mul_sub, norm_mul]
  refine (mul_le_mul_of_nonneg_left hsub (norm_nonneg _)).trans_eq ?_
  have hΓ : 0 ≤ Γ := by dsimp [Γ]; positivity [P.sqrtDisc_pos]
  have hscale : s⁻¹ * (c*r) = 2*r := by dsimp [s]; field_simp
  have hconst : ‖a‖ * Γ = (384/Real.pi^2)*r := by
    dsimp [a, Γ]
    rw [norm_div, norm_neg, Complex.norm_of_nonneg P.sqrtDisc_pos.le, Complex.norm_of_nonneg hs.le]
    dsimp [s]
    field_simp [hc.ne', P.sqrtDisc_pos.ne', Real.pi_ne_zero]
    <;> ring
  have hx (i : Fin N) : ‖X i‖ = ‖a‖ * s⁻¹^(d (B i)).length := by
    simp [X, norm_pow, abs_of_pos hs]
  have hy (l : Fin N) : ‖Y l‖ = s⁻¹^(e (W l)).length := by
    simp [Y, norm_pow, abs_of_pos hs]
  have hP : ‖(∏ i, X i) * ∏ l, Y l‖ * P₀ =
      ((384/Real.pi^2)*r)^N * (2*r)^k := by
    simp only [norm_mul, norm_prod, hx, hy, P₀, du, dv, count_coordinates]
    calc
      _ = (∏ i : Fin N, (‖a‖ * Real.sqrt Γ) *
                    (s⁻¹ * (c*r))^(d (B i)).length) *
          (∏ l : Fin N, Real.sqrt Γ * (s⁻¹ * (c*r))^(e (W l)).length) := by
        simp only [mul_pow, Finset.prod_mul_distrib]
        ring
      _ = _ := by
        simp only [hscale, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        dsimp only [k, B, W]
        rw [pow_add, ← hconst, mul_pow ‖a‖ Γ]
        rw [show Γ^N = Real.sqrt Γ ^ N * Real.sqrt Γ ^ N by
          rw [← mul_pow, ← pow_two, Real.sq_sqrt hΓ]]
        ring
  calc
    _ = 8 * (‖(∏ i, X i) * ∏ l, Y l‖ * P₀) * ‖z-z'‖ := by ring
    _ = _ := by rw [hP]

end TiltedIsing.Impl.Reference.Packet7R1
