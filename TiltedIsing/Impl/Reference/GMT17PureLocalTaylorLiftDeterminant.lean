-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLiftGram
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDeterminantLimit
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFWindingEnvelope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # The residual determinant on a common short lift -/

public section

open scoped InnerProductSpace TensorProduct
open Filter Topology

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

/-- The chirality, derivative and position of one lifted residual row. -/
structure TaylorLiftSite where
  chirality : ℤˣ
  order : TaylorJetOrder
  position : ℝ × ℝ

/-- Common positive upper bound on the scale-one Gram-vector norms. -/
@[expose] noncomputable def taylorLiftGramBound (P : GMT20Parameters) (c0 : ℝ) : ℝ :=
  max 1 (Real.sqrt (192 * c0 / (Real.pi^2 * P.sqrtDisc)) * (max 1 c0)^4)

private theorem taylorLiftGramBound_pos (P : GMT20Parameters) (c0 : ℝ) :
    0 < taylorLiftGramBound P c0 := zero_lt_one.trans_le (le_max_left _ _)

/-- The scale-one residual matrix with its fixed interpolation factors.
A single lift position is supplied for every row and every column. -/
@[expose] noncomputable def taylorLiftMatrix (P : GMT20Parameters) (c0 : ℝ) (z : ℂ)
    {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (x y : Fin n → TaylorLiftSite) (kernel : (ℝ × ℝ → ℂ) → (ℝ × ℝ) → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    ((((taylorLiftGramBound P c0)^2)⁻¹ : ℝ) : ℂ) * B i j *
      if (x i).chirality = (y j).chirality then
        kernel (P.taylorShellSymbol c0 z (x i).chirality (x i).order (y j).order)
          ((y j).position - (x i).position)
      else 0

private noncomputable def gramVec (P : GMT20Parameters) (c0 L : ℝ) (z : ℂ)
    (plus : Bool) (x : TaylorLiftSite) : CorrectGramSpace :=
  (((taylorLiftGramBound P c0)⁻¹ : ℝ) : ℂ) •
    P.liftedTaylorShellGram c0 L z plus x.chirality x.order x.position

private theorem norm_gramVec_le (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0)
    {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : ‖z‖ ≤ 1/2) (p : Bool) (x : TaylorLiftSite) :
    ‖gramVec P c0 L z p x‖ ≤ 1 := by
  have hG := taylorLiftGramBound_pos P c0
  rw [gramVec, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hG.le),
    ← div_eq_inv_mul, div_le_iff₀ hG, one_mul]
  exact (P.norm_liftedTaylorShellGram_le c0 hc hL hz p _ _ _).trans (le_max_right _ _)

private theorem taylorLiftMatrix_eq_inner (P : GMT20Parameters) (c0 L : ℝ) (hL : 0 < L)
    (z : ℂ) {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a b : Fin n → E) (x y : Fin n → TaylorLiftSite) (i j : Fin n) :
    taylorLiftMatrix P c0 z (Matrix.of fun i j => ⟪a i, b j⟫_ℂ) x y (torusProbeKernel c0 L) i j =
      ⟪gramVec P c0 L z false (x i) ⊗ₜ[ℂ] a i, gramVec P c0 L z true (y j) ⊗ₜ[ℂ] b j⟫_ℂ := by
  rw [TensorProduct.inner_tmul]
  simp only [taylorLiftMatrix, Matrix.of_apply, gramVec, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, P.inner_liftedTaylorShellGram c0 L hL.ne', Complex.ofReal_inv,
    Complex.ofReal_pow, map_inv₀, Complex.conj_ofReal, ← inv_pow]
  ring

private theorem tendsto_taylorLiftMatrix_det (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0)
    {z : ℂ} (hz : ‖z‖ ≤ 1/2) {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (x y : Fin n → TaylorLiftSite) :
    Tendsto (fun L => (taylorLiftMatrix P c0 z B x y (torusProbeKernel c0 L)).det) atTop
      (𝓝 (taylorLiftMatrix P c0 z B x y shellInverseFourierInterpolation).det) := by
  apply tendsto_taylorDet_of_entries
  intro i j
  let d := (y j).position - (x i).position
  let m := P.taylorShellSymbol c0 z (x i).chirality (x i).order (y j).order
  let C : ℂ := ((((taylorLiftGramBound P c0)^2)⁻¹ : ℝ) : ℂ) * B i j
  have ht : Tendsto (fun L : ℝ => torusProbeKernel c0 L m d) atTop
      (𝓝 (shellInverseFourierInterpolation m d)) :=
    P.tendsto_taylorShellSymbol_atTop c0 hc hz (x i).chirality (x i).order (y j).order
      (x := fun _ : ℝ => d) tendsto_const_nhds
  by_cases h : (x i).chirality = (y j).chirality
  · have hT (K : (ℝ × ℝ → ℂ) → (ℝ × ℝ) → ℂ) :
        taylorLiftMatrix P c0 z B x y K i j = C * K m d := by
      rw [taylorLiftMatrix, Matrix.of_apply, ite_eq_left h]
    simp_rw [hT]
    exact ht.const_mul C
  · simp only [taylorLiftMatrix, Matrix.of_apply, h, ite_false, mul_zero]
    exact tendsto_const_nhds

private theorem norm_taylorLiftMatrix_sub_planar_le (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ D : ℝ, 0 < D ∧ ∀ {z : ℂ}, ‖z‖ ≤ 1/2 → ∀ {n : ℕ}
      (B : Matrix (Fin n) (Fin n) ℂ) (hB : ∀ i j, ‖B i j‖ ≤ 1)
      (x y : Fin n → TaylorLiftSite) (L ℓ : ℝ), 1 ≤ L → L ≤ ℓ →
      ∀ i j, |((y j).position - (x i).position).1| ≤ L/2 →
        |((y j).position - (x i).position).2| ≤ L/2 →
      ‖(taylorLiftMatrix P c0 z B x y (torusProbeKernel c0 ℓ) -
        taylorLiftMatrix P c0 z B x y shellInverseFourierInterpolation) i j‖ ≤ D / L^2 := by
  obtain ⟨D, hD, hline⟩ := P.norm_taylorShellSymbol_sub_planar_le c0 hc
  refine ⟨544 * D, by positivity, ?_⟩
  intro z hz n B hB x y L ℓ hL hℓ i j hboxx hboxy
  let G := taylorLiftGramBound P c0
  have hpos : 0 < ℓ := zero_lt_one.trans_le (hL.trans hℓ)
  simp only [taylorLiftMatrix, Matrix.sub_apply, Matrix.of_apply, ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  by_cases hw : (x i).chirality = (y j).chirality
  · simp only [hw, ite_true]
    have hh := hline z hz (y j).chirality (x i).order (y j).order ℓ hpos
      ((y j).position - (x i).position) (hboxx.trans (by linarith)) (hboxy.trans (by linarith))
    have hG : (G^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (le_max_left _ _))
    have hfactor : (G^2)⁻¹ * ‖B i j‖ ≤ 1 :=
      (mul_le_mul hG (hB i j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    refine (mul_le_of_le_one_left (norm_nonneg _) hfactor).trans (hh.trans ?_)
    have hL2 : (1 : ℝ) ≤ L^2 := one_le_pow₀ hL
    have hℓ2 : L^2 ≤ ℓ^2 := pow_le_pow_left₀ (by linarith) hℓ _
    have h32 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 32) (by positivity : 0 < L^2) hℓ2
    have h16 : 16 / ℓ^2 ≤ 16 := (div_le_iff₀ (by positivity)).mpr (by linarith [hL2.trans hℓ2])
    calc
      _ ≤ D * (32 / L^2 * (1 + 16)) := by gcongr
      _ = _ := by ring
  · simp [hw]
    positivity

/-- On a common half-box lift the full scale-one residual determinant
has an inverse-square volume error after the common Gram normalization.
The loss in the determinant size is quadratic. -/
theorem norm_taylorLift_det_sub_planar_le (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ D : ℝ, 0 < D ∧
      ∀ {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
        (a b : Fin n → E) (_ : ∀ i, ‖a i‖ ≤ 1) (_ : ∀ j, ‖b j‖ ≤ 1)
        (x y : Fin n → TaylorLiftSite) (z : ℂ), ‖z‖ ≤ 1/2 →
        ∀ L : ℝ, 1 ≤ L →
          (∀ i j, |((y j).position - (x i).position).1| ≤ L/2 ∧
            |((y j).position - (x i).position).2| ≤ L/2) →
          let B := Matrix.of fun i j => ⟪a i, b j⟫_ℂ
          let T := taylorLiftMatrix P c0 z B x y (torusProbeKernel c0 L)
          let A := taylorLiftMatrix P c0 z B x y shellInverseFourierInterpolation
          ‖T.det - A.det‖ ≤ (n : ℝ)^2 * (D / L^2) := by
  obtain ⟨D, hD, hentry⟩ := norm_taylorLiftMatrix_sub_planar_le P c0 hc
  refine ⟨2 * D, by positivity, ?_⟩
  intro n E _ _ a b ha hb x y z hz L hL hbox
  dsimp only
  let B := Matrix.of fun i j => ⟪a i, b j⟫_ℂ
  let T (R : ℝ) := taylorLiftMatrix P c0 z B x y (torusProbeKernel c0 R)
  let A := taylorLiftMatrix P c0 z B x y shellInverseFourierInterpolation
  change ‖(T L).det - A.det‖ ≤ _
  have hB (i j) : ‖B i j‖ ≤ 1 :=
    (norm_inner_le_norm (a i) (b j)).trans (by
      simpa only [one_mul] using mul_le_mul (ha i) (hb j) (norm_nonneg _) zero_le_one)
  let u (R : ℝ) (i : Fin n) := gramVec P c0 R z false (x i) ⊗ₜ[ℂ] a i
  let v (R : ℝ) (j : Fin n) := gramVec P c0 R z true (y j) ⊗ₜ[ℂ] b j
  have hu (R : ℝ) (hR : 0 < R) (i) : ‖u R i‖ ≤ 1 := by
    change ‖gramVec P c0 R z false (x i) ⊗ₜ[ℂ] a i‖ ≤ 1
    rw [TensorProduct.norm_tmul]
    exact (mul_le_mul (norm_gramVec_le P c0 hc hR hz false _) (ha i)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hv (R : ℝ) (hR : 0 < R) (j) : ‖v R j‖ ≤ 1 := by
    change ‖gramVec P c0 R z true (y j) ⊗ₜ[ℂ] b j‖ ≤ 1
    rw [TensorProduct.norm_tmul]
    exact (mul_le_mul (norm_gramVec_le P c0 hc hR hz true _) (hb j)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hg (R : ℝ) (hR : 0 < R) (i j) : T R i j = ⟪u R i, v R j⟫_ℂ :=
    taylorLiftMatrix_eq_inner P c0 R hR z a b x y i j
  have ht : Tendsto (fun R => (T R).det) atTop (𝓝 A.det) :=
    tendsto_taylorLiftMatrix_det P c0 hc hz B x y
  apply le_of_tendsto (ht.const_sub (T L).det |>.norm)
  filter_upwards [eventually_ge_atTop L] with R hR
  have hL' := zero_lt_one.trans_le hL
  have hR' := hL'.trans_le hR
  apply finiteVolumeGram_det_sub_le (T R) (T L) (u R) (v R) (u L) (v L)
    (hg R hR') (hg L hL') (hu R hR') (hv R hR') (hu L hL') (hv L hL') (2 * D / L^2)
  intro i j
  have hp : ‖(T L - A) i j‖ ≤ D / L^2 :=
    hentry hz B hB x y L L hL le_rfl i j (hbox i j).1 (hbox i j).2
  have hq : ‖(T R - A) i j‖ ≤ D / L^2 :=
    hentry hz B hB x y L R hL hR i j (hbox i j).1 (hbox i j).2
  simp only [Matrix.sub_apply] at hp hq ⊢
  have hnorm := norm_sub_le_norm_sub_add_norm_sub (T L i j) (A i j) (T R i j)
  rw [norm_sub_rev (A i j) (T R i j)] at hnorm
  rw [mul_div_assoc, two_mul]
  exact hnorm.trans (add_le_add hp hq)

/-- Moving all lifted endpoints within spatial cells changes the
planar residual determinant by a quadratic size factor times the
cell radius. The finite-period Gram bounds pass to the limit, so the
estimate keeps the determinant together under the spatial move. -/
theorem norm_taylorLift_planar_det_sub_le_of_positionChange
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (a b : Fin n → E), (∀ i, ‖a i‖ ≤ 1) → (∀ j, ‖b j‖ ≤ 1) →
      ∀ (x y : Fin n → TaylorLiftSite) (u v : Fin n → ℝ × ℝ) {δ : ℝ},
      0 ≤ δ → (∀ i, ‖u i - (x i).position‖ ≤ δ) →
      (∀ j, ‖v j - (y j).position‖ ≤ δ) →
      ∀ (z : ℂ), ‖z‖ ≤ 1/2 →
      let B := Matrix.of fun i j => ⟪a i, b j⟫_ℂ
      let x' i := {x i with position := u i}
      let y' i := {y i with position := v i}
      ‖(taylorLiftMatrix P c0 z B x' y' shellInverseFourierInterpolation).det -
        (taylorLiftMatrix P c0 z B x y shellInverseFourierInterpolation).det‖ ≤
        (n : ℝ)^2 * (K * δ) := by
  obtain ⟨C,d,hC,hd,hderiv⟩ := P.taylorShellSymbol_uniform_spatialDerivative_decay c0 hc
  obtain ⟨D,hD,hentry⟩ := norm_taylorLiftMatrix_sub_planar_le P c0 hc
  refine ⟨2*C,by positivity,?_⟩
  intro n E _ _ a b ha hb x y u v δ hδ hu hv z hz B x' y'
  let A (x y : Fin n → TaylorLiftSite) :=
    taylorLiftMatrix P c0 z B x y shellInverseFourierInterpolation
  let T (x y : Fin n → TaylorLiftSite) (R : ℝ) :=
    taylorLiftMatrix P c0 z B x y (torusProbeKernel c0 R)
  change ‖(A x' y').det - (A x y).det‖ ≤ _
  have hB (i j) : ‖B i j‖ ≤ 1 :=
    (norm_inner_le_norm (a i) (b j)).trans (by
      simpa only [one_mul] using mul_le_mul (ha i) (hb j) (norm_nonneg _) zero_le_one)
  have hmove (i j) : ‖(A x' y' - A x y) i j‖ ≤ 2*C*δ := by
    simp only [A, taylorLiftMatrix, Matrix.sub_apply, Matrix.of_apply, x', y', ← mul_sub]
    split_ifs with hχ
    · let m := P.taylorShellSymbol c0 z (x i).chirality (x i).order (y j).order
      let f := shellInverseFourierInterpolation m
      have hf : Differentiable ℝ f := (hderiv z hz _ _ _).1
      have hdf (p : ℝ × ℝ) : ‖fderiv ℝ f p‖ ≤ C := by
        refine ((hderiv z hz _ _ _).2 p).trans (mul_le_of_le_one_right hC.le ?_)
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (Real.sqrt_nonneg _)
      have hp : ‖(v j - u i) - ((y j).position - (x i).position)‖ ≤ 2*δ := by
        rw [sub_sub_sub_comm]
        exact (norm_sub_le _ _).trans (by linarith [hv j, hu i])
      have hconv : Convex ℝ (Set.univ : Set (ℝ × ℝ)) := convex_univ
      have hmean := hconv.norm_image_sub_le_of_norm_fderiv_le
        (fun p _ => hf p) (fun p _ => hdf p)
        (Set.mem_univ ((y j).position - (x i).position)) (Set.mem_univ (v j-u i))
      have hG : ((taylorLiftGramBound P c0)^2)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (le_max_left _ _))
      have hfactor : ‖((((taylorLiftGramBound P c0)^2)⁻¹ : ℝ) : ℂ) * B i j‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
        exact (mul_le_mul hG (hB i j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hfactor).trans (hmean.trans ?_)
      calc
        _ ≤ C * (2*δ) := mul_le_mul_of_nonneg_left hp hC.le
        _ = _ := by ring
    · simpa using (mul_nonneg (show 0 ≤ 2*C by positivity) hδ)
  have hbox (x y : Fin n → TaylorLiftSite) :
      ∀ᶠ (R : ℝ) in atTop, ∀ i j,
        |((y j).position - (x i).position).1| ≤ R/2 ∧
        |((y j).position - (x i).position).2| ≤ R/2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    let d₁ := |((y j).position - (x i).position).1|
    let d₂ := |((y j).position - (x i).position).2|
    filter_upwards [eventually_ge_atTop (2 * max d₁ d₂)] with R hR
    change d₁ ≤ R/2 ∧ d₂ ≤ R/2
    exact ⟨by linarith [le_max_left d₁ d₂], by linarith [le_max_right d₁ d₂]⟩
  let av (x : Fin n → TaylorLiftSite) (R : ℝ) (i : Fin n) :=
    gramVec P c0 R z false (x i) ⊗ₜ[ℂ] a i
  let bv (y : Fin n → TaylorLiftSite) (R : ℝ) (j : Fin n) :=
    gramVec P c0 R z true (y j) ⊗ₜ[ℂ] b j
  have hav (x : Fin n → TaylorLiftSite) (R : ℝ) (hR : 0 < R) (i) : ‖av x R i‖ ≤ 1 := by
    change ‖gramVec P c0 R z false (x i) ⊗ₜ[ℂ] a i‖ ≤ 1
    rw [TensorProduct.norm_tmul]
    exact (mul_le_mul (norm_gramVec_le P c0 hc hR hz false _) (ha i)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hbv (y : Fin n → TaylorLiftSite) (R : ℝ) (hR : 0 < R) (j) : ‖bv y R j‖ ≤ 1 := by
    change ‖gramVec P c0 R z true (y j) ⊗ₜ[ℂ] b j‖ ≤ 1
    rw [TensorProduct.norm_tmul]
    exact (mul_le_mul (norm_gramVec_le P c0 hc hR hz true _) (hb j)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have ht (x y : Fin n → TaylorLiftSite) :
      Tendsto (fun R => (T x y R).det) atTop (𝓝 (A x y).det) :=
    tendsto_taylorLiftMatrix_det P c0 hc hz B x y
  have hr : Tendsto (fun R : ℝ => (n : ℝ)^2 * (D / R^2 + (2*C*δ + D / R^2)))
      atTop (𝓝 ((n : ℝ)^2 * (2*C*δ))) := by
    have hi : Tendsto (fun R : ℝ => D / R^2) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, inv_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
        using (tendsto_inv_atTop_zero.pow 2).const_mul D
    simpa only [add_zero, zero_add] using (hi.add (hi.const_add (2*C*δ))).const_mul ((n : ℝ)^2)
  apply le_of_tendsto_of_tendsto ((ht x' y').sub (ht x y)).norm hr
  filter_upwards [eventually_ge_atTop (1 : ℝ), hbox x y, hbox x' y'] with R hR hp hq
  have hRp := zero_lt_one.trans_le hR
  apply finiteVolumeGram_det_sub_le (T x y R) (T x' y' R) (av x R) (bv y R) (av x' R) (bv y' R)
    (taylorLiftMatrix_eq_inner P c0 R hRp z a b x y)
    (taylorLiftMatrix_eq_inner P c0 R hRp z a b x' y')
    (hav x R hRp) (hbv y R hRp) (hav x' R hRp) (hbv y' R hRp)
  intro i j
  have hl : ‖(T x' y' R - A x' y') i j‖ ≤ D / R^2 :=
    hentry hz B hB x' y' R R hR le_rfl i j (hq i j).1 (hq i j).2
  have hr' : ‖(T x y R - A x y) i j‖ ≤ D / R^2 :=
    hentry hz B hB x y R R hR le_rfl i j (hp i j).1 (hp i j).2
  simp only [Matrix.sub_apply] at hl hr' ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _ (A x' y' i j) _).trans
    (add_le_add hl ((norm_sub_le_norm_sub_add_norm_sub _ (A x y i j) _).trans
      (add_le_add (hmove i j) (by rw [norm_sub_rev]; exact hr'))))

end TiltedIsing.Impl.Reference.GMT20Parameters
