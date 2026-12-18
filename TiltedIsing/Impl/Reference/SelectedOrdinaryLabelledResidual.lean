-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledContraction
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledHistories
public import TiltedIsing.Impl.Reference.SelectedOrdinaryGramJets
import Mathlib.Tactic

/-! # Residual Gram estimate in C.3 occurrence units -/

public section

open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The actual contracted matrix of a native placement with unit coordinate
labels on the black and white occurrences. -/
@[expose] noncomputable def nativeOrdinaryLabelledPlacementCovariance
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) {q : ℕ}
    (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2)) :
    Matrix (Fin q) (Fin q) ℂ :=
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let s := c/2
  let T := s*L
  let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
  let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
  Matrix.of fun i k => ∑ l,
    nativeOrdinaryOccurrenceJet c L T a (χ i,true) ((d i).map E) (u i) (phiIdx l false) *
      nativeReceivingCovariance D g L j l *
      nativeOrdinaryOccurrenceJet c L T a (ψ k,false) ((e k).map E) (v k) (phiIdx l true)

private theorem count_coordinates (d : List (Fin 2)) : d.count 0 + d.count 1 = d.length := by
  induction d with
  | nil => rfl
  | cons i d ih => fin_cases i <;> simp [List.count_cons] <;> omega

/-- Each unmatched endpoint in the actual residual determinant contributes
its own derivative order. No absolute value is taken inside the determinant. -/
theorem norm_nativeOrdinaryLabelled_residualDet_le
    {V : Type*} [Fintype V] [LinearOrder V]
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2))
    (S : Finset (ForestPair V)) (b w : Fin q → V) (t : S → ℝ)
    (H : ContractionHistory q S.toList.length) :
    let C := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e
    let r := ((2 : ℝ)^j)⁻¹
    let N := q - S.toList.length
    let k := (∑ i, (d (contractionResidualBlack H i)).length) +
      (∑ i, (e (contractionResidualWhite H i)).length)
    ‖(wickResidualMatrix S b w C t H).det‖ ≤ ((384/Real.pi^2)*r)^N * (2*r)^k := by
  classical
  intro C r N k
  let c := packet7InitialRadius D
  let P := packet7C3Parameters D
  let s := c/2
  have hc : 0 < c := div_pos (mul_pos (by norm_num) D.shell.dStar.property)
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hs : 0 < s := half_pos hc
  have hr : 0 < r := by dsimp [r]; positivity
  let a : ℂ := -(P.sqrtDisc : ℂ)/(s : ℂ)
  let Γ := (192*c/(Real.pi^2*P.sqrtDisc))*r
  obtain ⟨F, hF, hF₁⟩ := forestInterpolation_exists_complex_unit_gram
    (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e : ForestPair V => e.1.2) S)
    (forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e : ForestPair V => e.1.2) S t)
  let B := contractionResidualBlack H
  let W := contractionResidualWhite H
  let U (i : Fin N) : ℤˣ × (ℝ × ℝ) := (if χ (B i) then 1 else -1, -(s⁻¹ • u (B i)))
  let Z (l : Fin N) : ℤˣ × (ℝ × ℝ) := (if ψ (W l) then 1 else -1, -(s⁻¹ • v (W l)))
  let du (i : Fin N) := ((d (B i)).count 0, (d (B i)).count 1)
  let dv (l : Fin N) := ((e (W l)).count 0, (e (W l)).count 1)
  let x (i : Fin N) : ℂ := a * (-(s : ℂ)⁻¹)^(d (B i)).length
  let y (l : Fin N) : ℂ := (-(s : ℂ)⁻¹)^(e (W l)).length
  let M : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i l =>
    ⟪F (b (B i)), F (w (W l))⟫_ℂ *
      (if (U i).1 = (Z l).1 then (-1 : ℂ)^((dv l).1+(dv l).2) *
        absorbedTorusShellCoordinate P c L j (nativeStepRatio D g j) (U i).1
          ((du i).1+(dv l).1) ((du i).2+(dv l).2) ((U i).2-(Z l).2) else 0)
  have hM : wickResidualMatrix S b w C t H = Matrix.diagonal x * M * Matrix.diagonal y := by
    ext i l
    simp only [wickResidualMatrix, hF, Matrix.mul_diagonal, Matrix.diagonal_mul, M, Matrix.of_apply]
    change _ * C (B i) (W l) = x i * _ * y l
    have hC := nativeOrdinaryOccurrenceJet_contract_units D g hL j
      (χ (B i)) (ψ (W l)) (u (B i)) (v (W l)) (d (B i)) (e (W l))
    change C (B i) (W l) = _ at hC
    rw [hC]
    have hpos : (U i).2 - (Z l).2 = s⁻¹ • (v (W l) - u (B i)) := by
      simp only [U, Z, smul_sub]
      abel
    have hχ : (U i).1 = (Z l).1 ↔ χ (B i) = ψ (W l) := by
      change ((if χ (B i) then 1 else -1 : ℤˣ) = (if ψ (W l) then 1 else -1)) ↔ _
      cases χ (B i) <;> cases ψ (W l) <;> decide
    rw [hpos, if_congr hχ rfl rfl]
    by_cases hh : χ (B i) = ψ (W l)
    · simp only [hh, ite_true, x, y, du, dv, count_coordinates]
      have hf (z : ℂ) (m n : ℕ) :
          z^(m+n) * (-1 : ℂ)^m = (-z)^m * (-1 : ℂ)^n * (-z)^n := by
        rw [pow_add, neg_pow, neg_pow]
        have hn : (-1 : ℂ)^n * (-1 : ℂ)^n = 1 := by
          rw [← mul_pow]; simp
        calc
          _ = (z^m * z^n * (-1 : ℂ)^m) * ((-1 : ℂ)^n * (-1 : ℂ)^n) := by
            simp only [hn, mul_one, one_pow]
          _ = _ := by ring
      change _ * (a * (((s : ℂ)⁻¹)^(_+_) * (-1 : ℂ)^_) * _) = _
      rw [hf]
      simp only [U, hh]
      ac_rfl
    · simp [hh]
  have hGram := norm_det_absorbedTorusShell_coordinateInterpolated_le P hc hL j hz U Z du dv
      (F ∘ b ∘ B) (F ∘ w ∘ W) (fun i => hF₁ _) (fun l => hF₁ _)
  change ‖M.det‖ ≤ (∏ i : Fin N, Real.sqrt Γ * (c*r)^((du i).1+(du i).2)) *
    (∏ l : Fin N, Real.sqrt Γ * (c*r)^((dv l).1+(dv l).2)) at hGram
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    norm_mul, norm_mul, norm_prod, norm_prod]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hGram (by positivity)) (by positivity)).trans_eq ?_
  have hΓ : 0 ≤ Γ := by dsimp [Γ]; positivity [P.sqrtDisc_pos]
  have hscale : s⁻¹ * (c*r) = 2*r := by dsimp [s]; field_simp
  have hconst : ‖a‖ * Γ = (384/Real.pi^2)*r := by
    dsimp [a, Γ]
    rw [norm_div, norm_neg, Complex.norm_of_nonneg P.sqrtDisc_pos.le, Complex.norm_of_nonneg hs.le]
    dsimp [s]
    field_simp [hc.ne', P.sqrtDisc_pos.ne', Real.pi_ne_zero]
    <;> ring
  have hx (i : Fin N) : ‖x i‖ = ‖a‖ * s⁻¹^(d (B i)).length := by
    simp [x, norm_pow, abs_of_pos hs]
  have hy (l : Fin N) : ‖y l‖ = s⁻¹^(e (W l)).length := by
    simp [y, norm_pow, abs_of_pos hs]
  simp only [hx, hy, du, dv, count_coordinates]
  have hB :
      (∏ i : Fin N, ‖a‖ * s⁻¹^(d (B i)).length) *
        (∏ i : Fin N, Real.sqrt Γ * (c*r)^(d (B i)).length) =
      (‖a‖ * Real.sqrt Γ)^N * (2*r)^(∑ i : Fin N, (d (B i)).length) := by
    rw [← Finset.prod_mul_distrib]
    simp_rw [show ∀ n : ℕ, (‖a‖ * s⁻¹^n) * (Real.sqrt Γ * (c*r)^n) =
        (‖a‖ * Real.sqrt Γ) * (2*r)^n from fun n => by rw [← hscale, mul_pow]; ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  have hW :
      (∏ i : Fin N, Real.sqrt Γ * (c*r)^(e (W i)).length) *
        (∏ i : Fin N, s⁻¹^(e (W i)).length) =
      (Real.sqrt Γ)^N * (2*r)^(∑ i : Fin N, (e (W i)).length) := by
    rw [← Finset.prod_mul_distrib]
    simp_rw [show ∀ n : ℕ, (Real.sqrt Γ * (c*r)^n) * s⁻¹^n =
        Real.sqrt Γ * (2*r)^n from fun n => by rw [← hscale, mul_pow]; ring]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
  conv_lhs =>
    congr
    · rw [← mul_assoc, hB]
    · skip
  rw [mul_assoc, hW]
  dsimp only [k]
  rw [pow_add, ← hconst]
  have hG : ‖a‖ * Real.sqrt Γ * Real.sqrt Γ = ‖a‖ * Γ := by
    rw [mul_assoc, ← sq, Real.sq_sqrt hΓ]
  rw [← hG, mul_pow]
  ring

end TiltedIsing.Impl.Reference.Packet7R1
