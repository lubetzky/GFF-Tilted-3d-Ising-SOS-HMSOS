-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLiftDeterminant
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorWeightedResidual
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFWindingEnvelope
import Mathlib.Tactic

/-! # A short-lift bound for the complete Taylor BBF product

On a common half-box lift the positive spatial majorant bounds both
versions of every line and the normalized line difference. The
interpolated determinant stays intact when comparing the products.
This is the short-lift part of the finite-size argument in GMT20
Appendix B, Eq. (B.9).
-/

public section

open scoped InnerProductSpace TensorProduct

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

/-- The interpolated torus determinant has unit mass after Gram
normalization, for arbitrary positions of its lifted rows and columns. -/
theorem norm_taylorLiftMatrix_torus_det_le_one (P : GMT20Parameters) (c0 : ℝ)
    (hc : 0 < c0) {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : ‖z‖ ≤ 1/2)
    {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a b : Fin n → E) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (x y : Fin n → TaylorLiftSite) :
    ‖(taylorLiftMatrix P c0 z (Matrix.of fun i j => ⟪a i, b j⟫_ℂ)
      x y (torusProbeKernel c0 L)).det‖ ≤ 1 := by
  let G := taylorLiftGramBound P c0
  have hG : 0 < G := zero_lt_one.trans_le (le_max_left _ _)
  let g (p : Bool) (s : TaylorLiftSite) : CorrectGramSpace :=
    ((G⁻¹ : ℝ) : ℂ) • P.liftedTaylorShellGram c0 L z p s.chirality s.order s.position
  have hg (p : Bool) (s : TaylorLiftSite) : ‖g p s‖ ≤ 1 := by
    rw [show g p s = _ from rfl, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hG.le), ← div_eq_inv_mul, div_le_iff₀ hG, one_mul]
    exact (P.norm_liftedTaylorShellGram_le c0 hc hL hz p _ _ _).trans (le_max_right _ _)
  have he : taylorLiftMatrix P c0 z (Matrix.of fun i j => ⟪a i, b j⟫_ℂ)
      x y (torusProbeKernel c0 L) =
      Matrix.of fun i j => ⟪g false (x i) ⊗ₜ[ℂ] a i, g true (y j) ⊗ₜ[ℂ] b j⟫_ℂ := by
    ext i j
    simp only [taylorLiftMatrix, Matrix.of_apply, TensorProduct.inner_tmul, g,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      P.inner_liftedTaylorShellGram c0 L hL.ne', Complex.ofReal_inv, Complex.ofReal_pow,
      map_inv₀, ← inv_pow, G]
    ring
  rw [he]
  refine shortMemory_normalized_gram_det_le_one _ _ (fun i => ?_) (fun j => ?_)
  · rw [TensorProduct.norm_tmul]
    exact mul_le_one₀ (hg false (x i)) (norm_nonneg _) (ha i)
  · rw [TensorProduct.norm_tmul]
    exact mul_le_one₀ (hg true (y j)) (norm_nonneg _) (hb j)

/-- On a common short lift one stretched-exponential envelope controls
both the tree line and its image defect, with a relative inverse-square
factor for the latter. -/
theorem taylorShortLine_common_bound (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ {L : ℝ}, 1 ≤ L → ∀ {z : ℂ}, ‖z‖ ≤ 1/2 →
      ∀ w a d (x : ℝ × ℝ), ‖x‖ ≤ L/2 →
      let m := P.taylorShellSymbol c0 z w a d
      let A := C * Real.exp (-b * Real.sqrt ‖x‖)
      ‖torusProbeKernel c0 L m x‖ ≤ A ∧
        ‖shellInverseFourierInterpolation m x‖ ≤ A ∧
        ‖torusProbeKernel c0 L m x - shellInverseFourierInterpolation m x‖ ≤ (L^2)⁻¹ * A := by
  obtain ⟨C, a, hC, ha, hp⟩ := P.taylorShellSymbol_uniform_decay c0 hc
  obtain ⟨D, b, hD, hb, hd⟩ := P.norm_taylorShellSymbol_sub_planar_weighted_le c0 hc
  refine ⟨C+544*D, min a b, by positivity, lt_min ha hb, ?_⟩
  intro L hL z hz w i j x hx
  dsimp only
  let m := P.taylorShellSymbol c0 z w i j
  let r := Real.sqrt ‖x‖
  let W := Real.exp (-(min a b) * r)
  have hpos : 0 < L := zero_lt_one.trans_le hL
  have hnorm₁ : |x.1| ≤ L/2 := (norm_fst_le x).trans hx
  have hnorm₂ : |x.2| ≤ L/2 := (norm_snd_le x).trans hx
  have hR : quotientRadius L x = ‖x‖ := by
    simp only [quotientRadius, circDist_eq_abs hpos.le hnorm₁, circDist_eq_abs hpos.le hnorm₂,
      Prod.norm_def, Real.norm_eq_abs]
  have hW (b' : ℝ) (h : min a b ≤ b') : Real.exp (-b' * r) ≤ W := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Real.sqrt_nonneg _))
  have hplan : ‖shellInverseFourierInterpolation m x‖ ≤ C*W :=
    (hp z hz w i j x).trans (mul_le_mul_of_nonneg_left (hW a (min_le_left _ _)) hC.le)
  have hL2 : 1 ≤ L^2 := one_le_pow₀ hL
  have he : 1 + 16 / L^2 ≤ 17 := by
    linarith [div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 16 by norm_num) zero_lt_one hL2]
  have hdiff : ‖torusProbeKernel c0 L m x - shellInverseFourierInterpolation m x‖ ≤
      (L^2)⁻¹ * (544*D*W) := by
    have h := hd z hz w i j hpos x hnorm₁ hnorm₂
    rw [hR] at h
    rw [← le_div_iff₀ (Real.exp_pos (b*r))] at h
    refine h.trans ?_
    rw [div_eq_mul_inv, ← Real.exp_neg, ← neg_mul]
    calc
      _ ≤ (D * (32 / L^2 * 17)) * W := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left he (by positivity)) hD.le) (hW b (min_le_right _ _))
          (Real.exp_nonneg _) (by positivity)
      _ = _ := by ring
  have hdiff' : ‖torusProbeKernel c0 L m x - shellInverseFourierInterpolation m x‖ ≤
      544*D*W := hdiff.trans
    (mul_le_of_le_one_left (by positivity [show 0 < W from Real.exp_pos _])
      (inv_le_one_of_one_le₀ hL2))
  have hW0 : 0 ≤ W := Real.exp_nonneg _
  have ht : ‖torusProbeKernel c0 L m x‖ ≤ (C+544*D)*W := by
    have h := norm_add_le (torusProbeKernel c0 L m x - shellInverseFourierInterpolation m x)
      (shellInverseFourierInterpolation m x)
    rw [sub_add_cancel] at h
    linarith
  refine ⟨ht, hplan.trans (by rw [add_mul]; linarith [mul_nonneg (by positivity : 0 ≤ 544*D) hW0]), ?_⟩
  exact hdiff.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) hW0)
    (inv_nonneg.mpr (sq_nonneg L)))

/-- Short-lift error of the product of the actual shell lines and the
full interpolated block. The same positive envelope is used by every
marked term. -/
theorem norm_taylorShortLift_treeDet_sub_le (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ C b K : ℝ, 0 < C ∧ 0 < b ∧ 0 < K ∧
      ∀ {ι : Type} [Fintype ι] {n : ℕ} {E : Type}
        [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        (u v : Fin n → E), (∀ i, ‖u i‖ ≤ 1) → (∀ i, ‖v i‖ ≤ 1) →
        ∀ (x y : Fin n → TaylorLiftSite) {L : ℝ}, 1 ≤ L →
        (∀ i j, ‖(y j).position - (x i).position‖ ≤ L/2) →
        ∀ {z : ℂ}, ‖z‖ ≤ 1/2 → ∀ (w : ι → ℤˣ) (o o' : ι → TaylorJetOrder)
          (d : ι → ℝ × ℝ), (∀ i, ‖d i‖ ≤ L/2) →
      let B := Matrix.of fun i j => ⟪u i, v j⟫_ℂ
      let T := taylorLiftMatrix P c0 z B x y (torusProbeKernel c0 L)
      let S := taylorLiftMatrix P c0 z B x y shellInverseFourierInterpolation
      let m i := P.taylorShellSymbol c0 z (w i) (o i) (o' i)
      ‖T.det * (∏ i, torusProbeKernel c0 L (m i) (d i)) -
        S.det * (∏ i, shellInverseFourierInterpolation (m i) (d i))‖ ≤
        ((Fintype.card ι : ℝ) + (n : ℝ)^2) * (K / L^2) *
          ∏ i, C * Real.exp (-b * Real.sqrt ‖d i‖) := by
  obtain ⟨C, b, hC, hb, hline⟩ := taylorShortLine_common_bound P c0 hc
  obtain ⟨D, hD, hdet⟩ := norm_taylorLift_det_sub_planar_le P c0 hc
  let K := max 1 D
  refine ⟨C, b, K, hC, hb, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro ι _ n E _ _ u v hu hv x y L hL hxy z hz w o o' d hd
  dsimp only
  let B := Matrix.of fun i j => ⟪u i, v j⟫_ℂ
  let T := taylorLiftMatrix P c0 z B x y (torusProbeKernel c0 L)
  let S := taylorLiftMatrix P c0 z B x y shellInverseFourierInterpolation
  let m i := P.taylorShellSymbol c0 z (w i) (o i) (o' i)
  let p i := shellInverseFourierInterpolation (m i) (d i)
  let t i := torusProbeKernel c0 L (m i) (d i)
  let A i := C * Real.exp (-b * Real.sqrt ‖d i‖)
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hK : 1 ≤ K := le_max_left _ _
  have he : 0 ≤ K / L^2 := div_nonneg (zero_le_one.trans hK) (sq_nonneg _)
  have hl i := hline hL hz (w i) (o i) (o' i) (d i) (hd i)
  rw [norm_sub_rev]
  apply finiteVolumeBBF_treeDet_sub_le p t A T S (K / L^2) he
  · exact fun i => (hl i).2.1
  · exact fun i => (hl i).1
  · intro i
    rw [norm_sub_rev]
    refine (hl i).2.2.trans (mul_le_mul_of_nonneg_right ?_
      (mul_nonneg hC.le (Real.exp_nonneg _)))
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right hK (sq_nonneg L)
  · exact norm_taylorLiftMatrix_torus_det_le_one P c0 hc hL' hz u v hu hv x y
  · rw [norm_sub_rev]
    refine (hdet u v hu hv x y z hz L hL (fun i j =>
      ⟨(norm_fst_le _).trans (hxy i j), (norm_snd_le _).trans (hxy i j)⟩)).trans ?_
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg L)) (sq_nonneg _)

end TiltedIsing.Impl.Reference.GMT20Parameters
