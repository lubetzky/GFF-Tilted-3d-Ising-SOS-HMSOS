-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorHomology
import TiltedIsing.Impl.Transfer.FreeWeightUniform
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # Uniform ellipticity of the free winding precision -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Matrix
open scoped Matrix

noncomputable section

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
private abbrev Vec := Fin 2 → ℝ

/-- The quadratic node matrix is positive definite at every interior density.
The determinant factors into the two strict triangle gaps from KSW Eq. (58). -/
theorem freeSectorNodeHessian_posDef (ρ : OpenDensitySimplex) :
    (freeSectorNodeHessian ρ).PosDef := by
  let b := freeWeights ρ 1
  let c := freeWeights ρ 2
  let d := (b ^ 2 + c ^ 2 - 1) / 2
  have hb : 0 < b := Transfer.freeWeights_positive ρ 1
  have hc : 0 < c := Transfer.freeWeights_positive ρ 2
  have ha := Transfer.densitySineWeight_pos ρ 0
  have htriangle := Transfer.densitySineWeight_triangle ρ
  have hb' : b * Transfer.densitySineWeight ρ 0 = Transfer.densitySineWeight ρ 1 :=
    div_mul_cancel₀ _ ha.ne'
  have hc' : c * Transfer.densitySineWeight ρ 0 = Transfer.densitySineWeight ρ 2 :=
    div_mul_cancel₀ _ ha.ne'
  have hsum : 1 < b + c := by
    apply lt_of_mul_lt_mul_right _ ha.le
    rw [one_mul, add_mul, hb', hc']
    exact htriangle.1
  have hleft : b < 1 + c := by
    apply lt_of_mul_lt_mul_right _ ha.le
    rw [add_mul, one_mul, hb', hc']
    exact htriangle.2.1
  have hright : c < 1 + b := by
    apply lt_of_mul_lt_mul_right _ ha.le
    rw [add_mul, one_mul, hb', hc']
    exact htriangle.2.2
  have hdet : 0 < b ^ 2 * c ^ 2 - d ^ 2 := by
    rw [show b ^ 2 * c ^ 2 - d ^ 2 =
      ((b + c - 1) * (b + c + 1) * ((1 - (b - c)) * (1 + (b - c)))) / 4 by
      dsimp [d]
      ring]
    exact div_pos (mul_pos (mul_pos (by linarith) (by linarith))
      (mul_pos (by linarith) (by linarith))) (by norm_num)
  change (!![b ^ 2, d; d, c ^ 2] : Mat).PosDef
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro x hx
    have hq : b ^ 2 * (star x ⬝ᵥ (!![b ^ 2, d; d, c ^ 2] : Mat) *ᵥ x) =
        (b ^ 2 * x 0 + d * x 1) ^ 2 + (b ^ 2 * c ^ 2 - d ^ 2) * (x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    apply pos_of_mul_pos_right _ (sq_nonneg b)
    rw [hq]
    by_cases h : x 1 = 0
    · have h₀ : x 0 ≠ 0 := by
        intro h₀
        apply hx
        funext i
        fin_cases i
        · exact h₀
        · exact h
      simpa [h] using sq_pos_of_ne_zero (mul_ne_zero (pow_ne_zero _ hb.ne') h₀)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero h))

private theorem continuous_freeSectorNodeHessian : Continuous freeSectorNodeHessian := by
  have hb := (Transfer.continuous_freeWeights 1).pow 2
  have hc := (Transfer.continuous_freeWeights 2).pow 2
  have hd := ((hb.add hc).sub (continuous_const (y := (1 : ℝ)))).div_const 2
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j
  · exact hb
  · exact hd
  · exact hd
  · exact hc

private def normalizedBasis (T : RGTorusShape) : Mat :=
  let B := T.basis
  let n : ℝ := (T.scale : ℕ)
  n⁻¹ • !![(B.a : ℝ), (B.b : ℝ); (B.c : ℝ), (B.d : ℝ)]

private def normalizedInverse (T : RGTorusShape) : Mat :=
  let B := T.basis
  let n : ℝ := (T.scale : ℕ)
  n • !![B.i₁₁, B.i₁₂; B.i₂₁, B.i₂₂]

private def shapePairs (R : ℝ) : Set (Mat × Mat) :=
  ((Set.Icc (-R) R).matrix ×ˢ (Set.Icc (-R) R).matrix) ∩
    {p | p.1 * p.2 = 1}

private theorem isCompact_shapePairs (R : ℝ) : IsCompact (shapePairs R) := by
  have hclosed : IsClosed {p : Mat × Mat | p.1 * p.2 = 1} :=
    isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
  exact (isCompact_Icc.matrix.prod isCompact_Icc.matrix).inter_right hclosed

private theorem entry_mem_Icc {a u R : ℝ} (h : a ^ 2 ≤ u) (hr : Real.sqrt u ≤ R) : a ∈ Set.Icc (-R) R := by
  have ha : |a| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt h).trans hr
  exact abs_le.mp ha

private theorem normalizedPair_mem (T : RGTorusShape) {R : ℝ}
    (h : rgTorusShapeNorm T ≤ R) : (normalizedBasis T, normalizedInverse T) ∈ shapePairs R := by
  let B := T.basis
  let n : ℝ := (T.scale : ℕ)
  have hn : 0 < n := Nat.cast_pos.mpr T.scale.pos
  let u := ((B.a : ℝ) / n) ^ 2 + ((B.b : ℝ) / n) ^ 2 +
    ((B.c : ℝ) / n) ^ 2 + ((B.d : ℝ) / n) ^ 2
  let v := (n * B.i₁₁) ^ 2 + (n * B.i₁₂) ^ 2 + (n * B.i₂₁) ^ 2 + (n * B.i₂₂) ^ 2
  change Real.sqrt u + Real.sqrt v ≤ R at h
  have hu : Real.sqrt u ≤ R := by linarith [Real.sqrt_nonneg v]
  have hv : Real.sqrt v ≤ R := by linarith [Real.sqrt_nonneg u]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j
    apply entry_mem_Icc _ hu
    have ha : ((B.a : ℝ) / n) ^ 2 ≤ u := by
      dsimp [u]
      nlinarith only [sq_nonneg ((B.b : ℝ) / n), sq_nonneg ((B.c : ℝ) / n),
        sq_nonneg ((B.d : ℝ) / n)]
    have hb : ((B.b : ℝ) / n) ^ 2 ≤ u := by
      dsimp [u]
      nlinarith only [sq_nonneg ((B.a : ℝ) / n), sq_nonneg ((B.c : ℝ) / n),
        sq_nonneg ((B.d : ℝ) / n)]
    have hc : ((B.c : ℝ) / n) ^ 2 ≤ u := by
      dsimp [u]
      nlinarith only [sq_nonneg ((B.a : ℝ) / n), sq_nonneg ((B.b : ℝ) / n),
        sq_nonneg ((B.d : ℝ) / n)]
    have hd : ((B.d : ℝ) / n) ^ 2 ≤ u := by
      dsimp [u]
      nlinarith only [sq_nonneg ((B.a : ℝ) / n), sq_nonneg ((B.b : ℝ) / n),
        sq_nonneg ((B.c : ℝ) / n)]
    fin_cases i <;> fin_cases j
    · change (n⁻¹ * (B.a : ℝ)) ^ 2 ≤ u
      simpa only [div_eq_mul_inv, mul_comm n⁻¹] using ha
    · change (n⁻¹ * (B.b : ℝ)) ^ 2 ≤ u
      simpa only [div_eq_mul_inv, mul_comm n⁻¹] using hb
    · change (n⁻¹ * (B.c : ℝ)) ^ 2 ≤ u
      simpa only [div_eq_mul_inv, mul_comm n⁻¹] using hc
    · change (n⁻¹ * (B.d : ℝ)) ^ 2 ≤ u
      simpa only [div_eq_mul_inv, mul_comm n⁻¹] using hd
  · intro i j
    apply entry_mem_Icc _ hv
    fin_cases i <;> fin_cases j
    · change (n * B.i₁₁) ^ 2 ≤ v
      dsimp [v]
      nlinarith only [sq_nonneg (n * B.i₁₂), sq_nonneg (n * B.i₂₁), sq_nonneg (n * B.i₂₂)]
    · change (n * B.i₁₂) ^ 2 ≤ v
      dsimp [v]
      nlinarith only [sq_nonneg (n * B.i₁₁), sq_nonneg (n * B.i₂₁), sq_nonneg (n * B.i₂₂)]
    · change (n * B.i₂₁) ^ 2 ≤ v
      dsimp [v]
      nlinarith only [sq_nonneg (n * B.i₁₁), sq_nonneg (n * B.i₁₂), sq_nonneg (n * B.i₂₂)]
    · change (n * B.i₂₂) ^ 2 ≤ v
      dsimp [v]
      nlinarith only [sq_nonneg (n * B.i₁₁), sq_nonneg (n * B.i₁₂), sq_nonneg (n * B.i₂₁)]
  · have hmat : (!![(B.a : ℝ), (B.b : ℝ); (B.c : ℝ), (B.d : ℝ)] : Mat) *
        !![B.i₁₁, B.i₁₂; B.i₂₁, B.i₂₂] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, B,
          T.basis.left₁₁, T.basis.left₁₂, T.basis.left₂₁, T.basis.left₂₂]
    change (n⁻¹ • _) * (n • _) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmat,
      inv_mul_cancel₀ hn.ne', one_smul]

private def normalizedScale (ρ : OpenDensitySimplex) (p : Mat × Mat) : Mat :=
  (|p.1.det| / Real.sqrt (freeSectorNodeHessian ρ).det) •
    (p.2 * freeSectorNodeHessian ρ * p.2.transpose)

private theorem normalizedScale_eq (T : RGTorusShape) (ρ : OpenDensitySimplex) :
    normalizedScale ρ (normalizedBasis T, normalizedInverse T) = freeSectorGaussianScale T ρ := by
  let B := T.basis
  let n : ℝ := (T.scale : ℕ)
  have hn : 0 < n := Nat.cast_pos.mpr T.scale.pos
  let C : Mat := !![B.i₁₁, B.i₁₂; B.i₂₁, B.i₂₂]
  change (|(n⁻¹ • (!![(B.a : ℝ), (B.b : ℝ); (B.c : ℝ), (B.d : ℝ)] : Mat)).det| /
      Real.sqrt (freeSectorNodeHessian ρ).det) •
      ((n • C) * freeSectorNodeHessian ρ * (n • C).transpose) = _
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two_of, abs_mul,
    abs_of_nonneg (sq_nonneg _), ← freeSectorVolume_eq_abs_det T,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, smul_smul]
  unfold freeSectorGaussianScale
  congr 1
  field_simp [hn.ne', (Real.sqrt_pos.2 (freeSectorNodeHessian_posDef ρ).det_pos).ne']

private theorem posDef_smul {M : Mat} (hM : M.PosDef) {a : ℝ} (ha : 0 < a) :
    (a • M).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hM.isHermitian.smul (star_trivial a)) ?_
  intro x hx
  rw [Matrix.smul_mulVec, dotProduct_smul]
  exact mul_pos ha (hM.dotProduct_mulVec_pos hx)

private theorem normalizedScale_posDef (ρ : OpenDensitySimplex) {p : Mat × Mat}
    (hp : p.1 * p.2 = 1) : (normalizedScale ρ p).PosDef := by
  have hdet : p.1.det * p.2.det = 1 := by
    rw [← Matrix.det_mul, hp, Matrix.det_one]
  have h₁ : p.1.det ≠ 0 := by intro h; simp [h] at hdet
  have h₂ : p.2.det ≠ 0 := by intro h; simp [h] at hdet
  have hH := freeSectorNodeHessian_posDef ρ
  have hcongr := hH.conjTranspose_mul_mul_same (B := p.2.transpose)
    (Matrix.mulVec_injective_of_det_ne_zero (by simpa using h₂))
  have hprod : (p.2 * freeSectorNodeHessian ρ * p.2.transpose).PosDef := by
    have he : p.2.transposeᴴ = p.2 := by ext i j; simp
    rw [he] at hcongr
    exact hcongr
  exact posDef_smul hprod (div_pos (abs_pos.mpr h₁) (Real.sqrt_pos.2 hH.det_pos))

/-- KSW's conformal parameter for a real two-dimensional node matrix. -/
def freeSectorScaleConformalShape (M : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  (-(M 0 1 : ℂ) + Complex.I * (Real.sqrt M.det : ℂ)) / (M 1 1 : ℂ)

/-- The conformal shape of the positive winding scale in KSW (8) and
the partition factor in the proof of Lemma 5.41 [`lem:free-central-sector`]. -/
def freeSectorConformalShape (T : RGTorusShape) (ρ : OpenDensitySimplex) : ℂ :=
  freeSectorScaleConformalShape (freeSectorGaussianScale T ρ)

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. The images of all the allowed
liquid densities and normalized period pairs lie in a single compact
set of the upper half-plane, chosen before the torus and the density. -/
theorem freeSectorConformalShape_mem_compact (K : Set OpenDensitySimplex) (hK : IsCompact K)
    (R : ℝ) :
    ∃ S : Set ℂ, IsCompact S ∧ (∀ τ ∈ S, 0 < τ.im) ∧
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ R → ∀ ρ ∈ K, freeSectorConformalShape T ρ ∈ S := by
  let s := K ×ˢ shapePairs R
  let A (q : OpenDensitySimplex × (Mat × Mat)) := normalizedScale q.1 q.2
  have hs : IsCompact s := hK.prod (isCompact_shapePairs R)
  have hpos {q : OpenDensitySimplex × (Mat × Mat)} (hq : q ∈ s) :
      (A q).PosDef := normalizedScale_posDef q.1 hq.2.2
  have hA : Continuous A := by
    have h := continuous_freeSectorNodeHessian.comp
      (continuous_fst : Continuous fun q : OpenDensitySimplex × (Mat × Mat) => q.1)
    have hB : Continuous fun q : OpenDensitySimplex × (Mat × Mat) => q.2.1 := continuous_snd.fst
    have hBi : Continuous fun q : OpenDensitySimplex × (Mat × Mat) => q.2.2 := continuous_snd.snd
    exact (hB.matrix_det.abs.div (Real.continuous_sqrt.comp h.matrix_det)
      (fun q => (Real.sqrt_pos.2 (freeSectorNodeHessian_posDef q.1).det_pos).ne')).smul
      ((hBi.mul h).mul hBi.matrix_transpose)
  have hupper (q : OpenDensitySimplex × (Mat × Mat)) (hq : q ∈ s) :
      0 < (freeSectorScaleConformalShape (A q)).im := by
    have hp : 0 < A q 1 1 := (hpos hq).diag_pos
    have hd := Real.sqrt_pos.2 (hpos hq).det_pos
    have he : (freeSectorScaleConformalShape (A q)).im = Real.sqrt (A q).det / (A q 1 1) := by
      simp [freeSectorScaleConformalShape, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im,
        Complex.add_im]
    rw [he]
    exact div_pos hd hp
  have hτ : ContinuousOn (freeSectorScaleConformalShape ∘ A) s := by
    have hc (i j : Fin 2) : Continuous fun q => ((A q i j : ℝ) : ℂ) := by
      have hi : Continuous fun M : Mat => M i := continuous_apply i
      have hj : Continuous fun row : Fin 2 → ℝ => row j := continuous_apply j
      exact Complex.continuous_ofReal.comp (hj.comp (hi.comp hA))
    have hd : Continuous fun q => ((Real.sqrt (A q).det : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hA.matrix_det)
    exact ((hc 0 1).neg.add (continuous_const.mul hd)).continuousOn.div (hc 1 1).continuousOn
      (fun q hq => Complex.ofReal_ne_zero.mpr (hpos hq).diag_pos.ne')
  refine ⟨(freeSectorScaleConformalShape ∘ A) '' s, hs.image_of_continuousOn hτ, ?_, ?_⟩
  · rintro τ ⟨q, hq, rfl⟩
    exact hupper q hq
  · intro T hT ρ hρ
    refine ⟨(ρ, (normalizedBasis T, normalizedInverse T)), ⟨hρ, normalizedPair_mem T hT⟩, ?_⟩
    change freeSectorScaleConformalShape (normalizedScale ρ (normalizedBasis T, normalizedInverse T)) = _
    rw [normalizedScale_eq]
    rfl

private def unitVectors : Set Vec := {x | x ⬝ᵥ x = 1}

private theorem isCompact_unitVectors : IsCompact unitVectors := by
  apply isCompact_Icc.of_isClosed_subset (s := Set.Icc (fun _ => (-1 : ℝ)) (fun _ => 1))
  · exact isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const
  · intro x hx
    have hsum : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      simpa [unitVectors, dotProduct, Fin.sum_univ_two, pow_two] using hx
    have hcoord (i : Fin 2) : x i ∈ Set.Icc (-1 : ℝ) 1 := by
      have hs : x i ^ 2 ≤ 1 := by
        fin_cases i
        · change x 0 ^ 2 ≤ 1
          linarith [sq_nonneg (x 1)]
        · change x 1 ^ 2 ≤ 1
          linarith [sq_nonneg (x 0)]
      exact entry_mem_Icc hs (by simp)
    exact ⟨fun i => (hcoord i).1, fun i => (hcoord i).2⟩

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. Uniform upper and lower quadratic
bounds on the winding precision follow from compactness of the interior
densities, normalized period matrices and unit vectors. -/
theorem freeSectorPrecisionStatement : FreeSectorPrecisionStatement := by
  intro K hK R
  let s := K ×ˢ shapePairs R ×ˢ unitVectors
  let A (q : OpenDensitySimplex × (Mat × Mat) × Vec) := normalizedScale q.1 q.2.1
  let f (q : OpenDensitySimplex × (Mat × Mat) × Vec) :=
    q.2.2 ⬝ᵥ ((Real.pi • (A q)⁻¹) *ᵥ q.2.2)
  have hs : IsCompact s := hK.prod ((isCompact_shapePairs R).prod isCompact_unitVectors)
  have hApos {q : OpenDensitySimplex × (Mat × Mat) × Vec} (hq : q ∈ s) :
      (A q).PosDef := normalizedScale_posDef q.1 hq.2.1.2
  have hA : Continuous A := by
    have hh := continuous_freeSectorNodeHessian.comp
      (continuous_fst : Continuous fun q : OpenDensitySimplex × (Mat × Mat) × Vec => q.1)
    have hB : Continuous fun q : OpenDensitySimplex × (Mat × Mat) × Vec => q.2.1.1 :=
      continuous_snd.fst.fst
    have hBi : Continuous fun q : OpenDensitySimplex × (Mat × Mat) × Vec => q.2.1.2 :=
      continuous_snd.fst.snd
    exact (hB.matrix_det.abs.div (Real.continuous_sqrt.comp hh.matrix_det)
      (fun q => (Real.sqrt_pos.2 (freeSectorNodeHessian_posDef q.1).det_pos).ne')).smul
      ((hBi.mul hh).mul hBi.matrix_transpose)
  have hinv : ContinuousOn (fun q => (A q)⁻¹) s := by
    intro q hq
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_matrix_inv (A q) _).comp hA.continuousAt
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hApos hq).det_pos.ne'
  have hx : ContinuousOn (fun q : OpenDensitySimplex × (Mat × Mat) × Vec => q.2.2) s :=
    continuous_snd.snd.continuousOn
  have hf : ContinuousOn f s := by
    have hxi (i : Fin 2) := (continuous_apply i).comp_continuousOn hx
    have hm : ContinuousOn (fun q => Real.pi • (A q)⁻¹) s := hinv.const_smul Real.pi
    unfold f dotProduct Matrix.mulVec
    exact continuousOn_finsetSum _ fun i _ => (hxi i).mul
      (continuousOn_finsetSum _ fun j _ =>
        ((continuous_apply j).comp_continuousOn
          ((continuous_apply i).comp_continuousOn hm)).mul (hxi j))
  have hfpos (q) (hq : q ∈ s) : 0 < f q := by
    have hx₁ : q.2.2 ⬝ᵥ q.2.2 = 1 := hq.2.2
    have hx₀ : q.2.2 ≠ 0 := by
      intro h
      simp [h] at hx₁
    simpa [f] using (posDef_smul (hApos hq).inv Real.pi_pos).dotProduct_mulVec_pos hx₀
  obtain ⟨c, hc, hlow⟩ := hs.exists_forall_le' hf hfpos
  by_cases hne : s.Nonempty
  · obtain ⟨q, hq, hhigh⟩ := hs.exists_isMaxOn hne hf
    refine ⟨c, f q, hc, hfpos q hq, ?_⟩
    intro T hT ρ hρ x
    by_cases hx₀ : x = 0
    · simp [hx₀]
    have hxx : 0 < x ⬝ᵥ x :=
      lt_of_le_of_ne (by simpa using dotProduct_star_self_nonneg x) (Ne.symm (dotProduct_self_eq_zero.not.mpr hx₀))
    let r := Real.sqrt (x ⬝ᵥ x)
    have hr : 0 < r := Real.sqrt_pos.2 hxx
    have hrr : r * r = x ⬝ᵥ x := by simpa only [r, pow_two] using Real.sq_sqrt hxx.le
    let y := r⁻¹ • x
    have hy : y ∈ unitVectors := by
      change (r⁻¹ • x) ⬝ᵥ (r⁻¹ • x) = 1
      rw [smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul]
      rw [← hrr]
      field_simp
    let p := (ρ, (normalizedBasis T, normalizedInverse T), y)
    have hp : p ∈ s := ⟨hρ, normalizedPair_mem T hT, hy⟩
    have he : f p * (x ⬝ᵥ x) = x ⬝ᵥ (freeSectorPrecision T ρ *ᵥ x) := by
      change ((r⁻¹ • x) ⬝ᵥ
        ((Real.pi • (normalizedScale ρ (normalizedBasis T, normalizedInverse T))⁻¹) *ᵥ
          (r⁻¹ • x))) * (x ⬝ᵥ x) = _
      rw [normalizedScale_eq, ← freeSectorPrecision, Matrix.mulVec_smul, smul_dotProduct,
        dotProduct_smul, ← hrr]
      simp only [smul_eq_mul]
      field_simp
    exact ⟨(mul_le_mul_of_nonneg_right (hlow p hp) hxx.le).trans_eq he,
      he.symm.trans_le (mul_le_mul_of_nonneg_right (hhigh hp) hxx.le)⟩
  · refine ⟨c, 1, hc, zero_lt_one, ?_⟩
    intro T hT ρ hρ x
    exfalso
    apply hne
    refine ⟨(ρ, (normalizedBasis T, normalizedInverse T), ![1, 0]), hρ,
      normalizedPair_mem T hT, ?_⟩
    norm_num [unitVectors, dotProduct, Fin.sum_univ_two]

end

end TiltedIsing.Impl.RG

end
