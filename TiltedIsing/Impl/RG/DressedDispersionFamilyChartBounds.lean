-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsAnalytic
public import TiltedIsing.Impl.RG.DressedDispersionChartBounds
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Complex.Norm

import Mathlib.Tactic

/-!
# Chart bounds for a paired dressed-dispersion family

The paired source chart and the quantitative estimates at §5.4.3 [`sec:physical-matching`].
The carrier records both simple zeros and their separation on the momentum torus; the local
inverse estimate is then obtained from the chart-estimate lemma at the plus zero.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- The source's bare dispersion with its two paired simple zeros (§5.4.3 [`sec:physical-matching`]). The separated-zero data is on the momentum torus, as in `InfraredShellData`.
The positive lower bound is stated using all period translates, so it directly certifies a
pair of disjoint fixed torus charts. -/
structure DressedDispersionFamilyChartData where
  D : BareDispersion
  p : Fin 2 → ℂ
  simpleZero : ∀ ω, IsSimpleDispersionZero D (p ω)
  minus_eq_neg_plus : p 1 = -p 0
  separation : ∃ δ : ℝ, 0 < δ ∧
    ∀ m n : ℤ,
      δ ≤ momentumNorm (Complex.equivRealProd (p 0 - p 1) -
        (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)))
  chi : ℝ × ℝ → ℝ
  chi_radial : ∀ q r, momentumNorm q = momentumNorm r → chi q = chi r
  chi_one : ∀ q, momentumNorm q ≤ 1 → chi q = 1
  chi_zero : ∀ q, 2 ≤ momentumNorm q → chi q = 0

/-- The plus momentum of the moving chart `p(y)=π(s₀y₀)` (eq. (5.20) [`eq:physical-parameter-chart`]). -/
noncomputable def dressedDispersionFamilyChartPoint
    (B : DressedDispersionFamilyChartData) (s₀ : {x : ℝ // 0 < x})
    (y : PhysicalChartParameter) : ℂ :=
  physicalChartPosition
    (physicalParameterLocalInverseData B.D (B.p 0) (B.simpleZero 0)).π s₀ y

/-- The moving linear coefficient `ell(y)=∇μ(p(y))-y₁` (eq. (5.20) [`eq:physical-parameter-chart`]). -/
noncomputable def dressedDispersionFamilyChartCoefficient
    (B : DressedDispersionFamilyChartData) (s₀ : {x : ℝ // 0 < x})
    (y : PhysicalChartParameter) : ℂ × ℂ :=
  physicalChartLinearCoefficient B.D
    (physicalParameterLocalInverseData B.D (B.p 0) (B.simpleZero 0)).π s₀ y

/-- The two chart estimates hold on a genuinely paired two-zero carrier, uniformly over the
small parameter region. The carrier includes the second simple zero and its separated torus
chart, so this estimate cannot specialize to a one-zero carrier (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem dressedDispersionFamily_chartEstimate_twoZero
    (B : DressedDispersionFamilyChartData) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
      ∀ s₀ : ℝ, ∀ hs₀ : 0 < s₀, ∀ bStar : ℝ,
        s₀ ≤ 1 → 0 < bStar → bStar * s₀ ^ 2 < η →
        ∀ y : PhysicalChartParameter,
          physicalChartParameterNorm y ≤ bStar * s₀ →
          y ∈ physicalParameterChartDomain B.D (B.p 0) (B.simpleZero 0)
              ⟨s₀, hs₀⟩ ∧
          ‖dressedDispersionFamilyChartPoint B ⟨s₀, hs₀⟩ y - B.p 0‖ ≤
            C * s₀ * physicalChartParameterNorm y ∧
          ‖dressedDispersionFamilyChartCoefficient B ⟨s₀, hs₀⟩ y -
              bareGradientCoordinates B.D (B.p 0)‖ ≤
            C * physicalChartParameterNorm y := by
  rcases dressedDispersionFamily_chartEstimate B.D (B.p 0) (B.simpleZero 0) with
    ⟨C, η, hC, hη, hEstimate⟩
  refine ⟨C, η, hC, hη, ?_⟩
  intro s₀ hs₀ bStar hs₀le hb hsmall y hy
  obtain ⟨hDomain, hPoint, hCoefficient⟩ :=
    hEstimate s₀ hs₀ bStar hs₀le hb hsmall y hy
  exact ⟨hDomain, hPoint, hCoefficient⟩

/-! ### Uniform control of the moving coordinate matrix -/

/-- The real matrix of `q ↦ Re/Im (ℓ₁ q₁ + ℓ₂ q₂)` in the standard coordinates
(§5.4.3 [`sec:physical-matching`]). -/
def dressedChartCoordinateMatrix (ell : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ell.1.re, ell.2.re; ell.1.im, ell.2.im]

/-- The moving matrix `A_y` from the physical chart (§5.4.3 [`sec:physical-matching`]). -/
noncomputable def dressedDispersionFamilyCoordinateMatrix
    (B : DressedDispersionFamilyChartData) (s₀ : {x : ℝ // 0 < x})
    (y : PhysicalChartParameter) : Matrix (Fin 2) (Fin 2) ℝ :=
  dressedChartCoordinateMatrix (dressedDispersionFamilyChartCoefficient B s₀ y)

/-- The coordinate action of a real two-by-two matrix on a momentum vector. -/
def dressedChartMatrixApply (M : Matrix (Fin 2) (Fin 2) ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  let v : Fin 2 → ℝ := ![q.1, q.2]
  ((Matrix.mulVec M v) 0, (Matrix.mulVec M v) 1)

/-- The plus adapted cutoff `χ(A_y q/s₀)` from §5.4.3 [`sec:physical-matching`]. -/
noncomputable def dressedDispersionFamilyAdaptedCutoff
    (B : DressedDispersionFamilyChartData) (s₀ : {x : ℝ // 0 < x})
    (y : PhysicalChartParameter) (q : ℝ × ℝ) : ℝ :=
  let Aq := dressedChartMatrixApply
    (dressedDispersionFamilyCoordinateMatrix B s₀ y) q
  B.chi (Aq.1 / s₀.1, Aq.2 / s₀.1)

/-- The minus adapted cutoff uses the conjugate reflected differential from the source. -/
noncomputable def dressedDispersionFamilyMinusAdaptedCutoff
    (B : DressedDispersionFamilyChartData) (s₀ : {x : ℝ // 0 < x})
    (y : PhysicalChartParameter) (q : ℝ × ℝ) : ℝ :=
  let ell := dressedDispersionFamilyChartCoefficient B s₀ y
  let ellMinus := (-star ell.1, -star ell.2)
  let Aq := dressedChartMatrixApply (dressedChartCoordinateMatrix ellMinus) q
  B.chi (Aq.1 / s₀.1, Aq.2 / s₀.1)

/-- The Euclidean momentum norm agrees with the complex norm under the real-coordinate
identification. -/
private theorem momentumNorm_equivRealProd (z : ℂ) :
    momentumNorm (Complex.equivRealProd z) = ‖z‖ := by
  simp [momentumNorm, Complex.equivRealProd, Complex.norm_def, Complex.normSq]
  congr 1 <;> ring

/-- The two reflected linearized charts differ by a reflection of the first real coordinate, so
their radial adapted cutoffs agree. -/
private theorem dressedDispersionFamily_minusCutoff_eq_plus
    (B : DressedDispersionFamilyChartData) (s₀ : {x : ℝ // 0 < x})
    (y : PhysicalChartParameter) (q : ℝ × ℝ) :
    dressedDispersionFamilyMinusAdaptedCutoff B s₀ y q =
      dressedDispersionFamilyAdaptedCutoff B s₀ y q := by
  let ell := dressedDispersionFamilyChartCoefficient B s₀ y
  let plus := dressedChartMatrixApply (dressedChartCoordinateMatrix ell) q
  let minus := dressedChartMatrixApply
    (dressedChartCoordinateMatrix (-star ell.1, -star ell.2)) q
  have hminus : minus = (-plus.1, plus.2) := by
    ext <;> simp [minus, plus, dressedChartMatrixApply, dressedChartCoordinateMatrix,
      Matrix.mulVec, Matrix.vecHead, Matrix.vecTail] <;> ring
  have hnorm : momentumNorm (minus.1 / s₀.1, minus.2 / s₀.1) =
      momentumNorm (plus.1 / s₀.1, plus.2 / s₀.1) := by
    rw [hminus]
    unfold momentumNorm
    congr 1 <;> ring
  unfold dressedDispersionFamilyMinusAdaptedCutoff dressedDispersionFamilyAdaptedCutoff
  simpa [ell, plus, minus, dressedDispersionFamilyCoordinateMatrix,
    dressedDispersionFamilyChartCoefficient, dressedChartCoordinateMatrix] using B.chi_radial
    (minus.1 / s₀.1, minus.2 / s₀.1)
    (plus.1 / s₀.1, plus.2 / s₀.1) hnorm

/-- The plus adapted cutoff is even in its local momentum, by radiality of the source profile. -/
private theorem dressedDispersionFamily_plusCutoff_neg_eq
    (B : DressedDispersionFamilyChartData) (s₀ : {x : ℝ // 0 < x})
    (y : PhysicalChartParameter) (q : ℝ × ℝ) :
    dressedDispersionFamilyAdaptedCutoff B s₀ y (-q.1, -q.2) =
      dressedDispersionFamilyAdaptedCutoff B s₀ y q := by
  let M := dressedDispersionFamilyCoordinateMatrix B s₀ y
  let Aq := dressedChartMatrixApply M q
  have hneg : dressedChartMatrixApply M (-q.1, -q.2) = (-Aq.1, -Aq.2) := by
    ext <;> simp [Aq, M, dressedChartMatrixApply, dressedDispersionFamilyCoordinateMatrix,
      dressedDispersionFamilyChartCoefficient, dressedChartCoordinateMatrix, Matrix.mulVec,
      Matrix.vecHead, Matrix.vecTail] <;> ring
  have hnorm : momentumNorm ((-Aq.1) / s₀.1, (-Aq.2) / s₀.1) =
      momentumNorm (Aq.1 / s₀.1, Aq.2 / s₀.1) := by
    unfold momentumNorm
    congr 1 <;> ring
  unfold dressedDispersionFamilyAdaptedCutoff
  change B.chi
      ((dressedChartMatrixApply M (-q.1, -q.2)).1 / s₀.1,
        (dressedChartMatrixApply M (-q.1, -q.2)).2 / s₀.1) =
    B.chi (Aq.1 / s₀.1, Aq.2 / s₀.1)
  rw [hneg]
  exact B.chi_radial ((-Aq.1) / s₀.1, (-Aq.2) / s₀.1)
    (Aq.1 / s₀.1, Aq.2 / s₀.1) hnorm

/-- The two-by-two inverse formula for a nonsingular chart matrix. -/
noncomputable def dressedChartInverseMatrix (ell : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let a := ell.1.re
  let b := ell.2.re
  let c := ell.1.im
  let d := ell.2.im
  let det := a * d - b * c
  !![d / det, -b / det; -c / det, a / det]

/-- The explicit inverse matrix is a two-sided inverse whenever the simple-zero determinant is
nonzero. -/
private theorem dressedChartInverseMatrix_mul (ell : ℂ × ℂ)
    (hdet : (dressedChartCoordinateMatrix ell).det ≠ 0) :
    dressedChartInverseMatrix ell * dressedChartCoordinateMatrix ell = 1 ∧
      dressedChartCoordinateMatrix ell * dressedChartInverseMatrix ell = 1 := by
  have hdet' : ell.1.re * ell.2.im - ell.2.re * ell.1.im ≠ 0 := by
    simpa [dressedChartCoordinateMatrix, Matrix.det_fin_two_of] using hdet
  have hdet'' : ell.2.im * ell.1.re - ell.2.re * ell.1.im ≠ 0 := by
    intro hzero
    apply hdet'
    nlinarith [hzero]
  have hdet''' : ell.1.re * ell.2.im - ell.1.im * ell.2.re ≠ 0 := by
    convert hdet' using 1 <;> ring
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dressedChartInverseMatrix, dressedChartCoordinateMatrix, Matrix.mul_apply,
        Fin.sum_univ_succ, Matrix.det_fin_two_of] <;>
      field_simp [hdet', hdet'', hdet'''] <;> ring_nf
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dressedChartInverseMatrix, dressedChartCoordinateMatrix, Matrix.mul_apply,
        Fin.sum_univ_succ, Matrix.det_fin_two_of] <;>
      field_simp [hdet', hdet'', hdet'''] <;> ring_nf

/-- A simple zero has a nonsingular real coordinate matrix for its differential. -/
private theorem dressedChartCoordinateMatrix_base_det_ne_zero
    (D : BareDispersion) (p₀ : ℂ) (hp₀ : IsSimpleDispersionZero D p₀) :
    (dressedChartCoordinateMatrix (bareGradientCoordinates D p₀)).det ≠ 0 := by
  rcases hp₀.differential with ⟨E, hE⟩
  have hF : fderiv ℝ D.μ p₀ = (E : ℂ →L[ℝ] ℂ) := hE.fderiv
  let ell := bareGradientCoordinates D p₀
  let M := dressedChartCoordinateMatrix ell
  intro hdet
  obtain ⟨v, hv, hvker⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := M)).2 hdet
  let x : ℝ := Matrix.vecHead v
  let y : ℝ := Matrix.vecHead (Matrix.vecTail v)
  have hrow0 : ell.1.re * x + ell.2.re * y = 0 := by
    simpa [M, x, y, dressedChartCoordinateMatrix, Matrix.mulVec] using
      congrFun hvker 0
  have hrow1 : ell.1.im * x + ell.2.im * y = 0 := by
    simpa [M, x, y, dressedChartCoordinateMatrix, Matrix.mulVec] using
      congrFun hvker 1
  have hcomplex : ell.1 * (x : ℂ) + ell.2 * (y : ℂ) = 0 := by
    apply Complex.ext
    · simpa [Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im] using hrow0
    · simpa [Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im] using hrow1
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hformula : fderiv ℝ D.μ p₀ z = ell.1 * (x : ℂ) + ell.2 * (y : ℂ) := by
    have hz : z = x • (1 : ℂ) + y • Complex.I := by
      simp [z]
    rw [hz, map_add, map_smul, map_smul]
    simp [ell, bareGradientCoordinates, smul_eq_mul]
    ring
  have hEz : E z = 0 := by
    change (E : ℂ →L[ℝ] ℂ) z = 0
    rw [← hF, hformula]
    exact hcomplex
  have hz0 : z = 0 := E.injective (by simpa using hEz)
  have hx : x = 0 := by
    have h := congrArg Complex.re hz0
    simpa [z] using h
  have hy : y = 0 := by
    have h := congrArg Complex.im hz0
    simpa [z] using h
  apply hv
  funext i
  fin_cases i
  · simpa [x, Matrix.vecHead] using hx
  · simpa [y, Matrix.vecHead, Matrix.vecTail] using hy

/-- The two chart estimates of `dressedDispersionFamily_chartEstimate_twoZero` with given
constants `C₀, η₀` (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
def DressedChartEstimateAt (B : DressedDispersionFamilyChartData) (C₀ η₀ : ℝ) : Prop :=
  ∀ s₀ : ℝ, ∀ hs₀ : 0 < s₀, ∀ bStar : ℝ,
    s₀ ≤ 1 → 0 < bStar → bStar * s₀ ^ 2 < η₀ →
    ∀ y : PhysicalChartParameter,
      physicalChartParameterNorm y ≤ bStar * s₀ →
      y ∈ physicalParameterChartDomain B.D (B.p 0) (B.simpleZero 0) ⟨s₀, hs₀⟩ ∧
      ‖dressedDispersionFamilyChartPoint B ⟨s₀, hs₀⟩ y - B.p 0‖ ≤
        C₀ * s₀ * physicalChartParameterNorm y ∧
      ‖dressedDispersionFamilyChartCoefficient B ⟨s₀, hs₀⟩ y -
          bareGradientCoordinates B.D (B.p 0)‖ ≤
        C₀ * physicalChartParameterNorm y

/-- The conclusion of `dressedDispersionFamily_movingMatrix_bounds` at a given scale threshold
`ε` and entry bound `K` (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
def DressedChartMatrixBoundsAt (B : DressedDispersionFamilyChartData) (ε K : ℝ) : Prop :=
  ∀ s₀ : ℝ, ∀ hs₀ : 0 < s₀, s₀ ≤ ε →
    ∀ bStar : ℝ, 0 < bStar → bStar ≤ ε →
      ∀ y : PhysicalChartParameter,
        physicalChartParameterNorm y ≤ bStar * s₀ →
          let ell := dressedDispersionFamilyChartCoefficient B ⟨s₀, hs₀⟩ y
          let M := dressedChartCoordinateMatrix ell
          M.det ≠ 0 ∧
            dressedChartInverseMatrix ell * M = 1 ∧
            M * dressedChartInverseMatrix ell = 1 ∧
            ∀ i j, |M i j| ≤ K ∧
              |dressedChartInverseMatrix ell i j| ≤ K

/-- The explicit radius around the base differential on which the chart determinant stays
within half of its base value: `min 1 (d/(8(G+1)))` for `‖ℓ₀‖ ≤ G` and `d ≤ |det A₀|`. -/
noncomputable def dressedChartMatrixRadius (G d : ℝ) : ℝ :=
  min 1 (d / (8 * (G + 1)))

/-- The explicit scale threshold of the moving-matrix bounds. -/
noncomputable def dressedChartMatrixScale (C₀ η₀ G d : ℝ) : ℝ :=
  min (min 1 (min (η₀ / 2) (dressedChartMatrixRadius G d / (2 * C₀)))) (1 / (C₀ + 1))

/-- The explicit entry bound of the moving matrices and their inverses. -/
noncomputable def dressedChartMatrixBound (C₀ G d : ℝ) : ℝ :=
  (G + C₀ + 1) + 2 * (G + C₀ + 1) / d + 1

theorem dressedChartMatrixRadius_pos {G d : ℝ} (hG : 0 ≤ G) (hd : 0 < d) :
    0 < dressedChartMatrixRadius G d := by
  unfold dressedChartMatrixRadius
  exact lt_min one_pos (div_pos hd (by positivity))

theorem dressedChartMatrixScale_pos {C₀ η₀ G d : ℝ} (hC₀ : 0 < C₀) (hη₀ : 0 < η₀)
    (hG : 0 ≤ G) (hd : 0 < d) : 0 < dressedChartMatrixScale C₀ η₀ G d := by
  have hr := dressedChartMatrixRadius_pos hG hd
  unfold dressedChartMatrixScale
  positivity

theorem dressedChartMatrixBound_pos {C₀ G d : ℝ} (hC₀ : 0 < C₀) (hG : 0 ≤ G) (hd : 0 < d) :
    0 < dressedChartMatrixBound C₀ G d := by
  unfold dressedChartMatrixBound
  have h1 : 0 < G + C₀ + 1 := by linarith
  have h2 : 0 < 2 * (G + C₀ + 1) / d := div_pos (by linarith) hd
  linarith

/-- **Explicit determinant perturbation.** If `‖ℓ₀‖ ≤ G` and `d ≤ |det A(ℓ₀)|`, then on the ball of
radius `dressedChartMatrixRadius G d` around `ℓ₀` the determinant moves by less than
`|det A(ℓ₀)|/2`. -/
theorem dressedChartCoordinateMatrix_det_mem_ball (ell₀ ell : ℂ × ℂ) {G d : ℝ}
    (hG : ‖ell₀‖ ≤ G) (hd : 0 < d) (hdle : d ≤ |(dressedChartCoordinateMatrix ell₀).det|)
    (hell : ell ∈ Metric.ball ell₀ (dressedChartMatrixRadius G d)) :
    (dressedChartCoordinateMatrix ell).det ∈
      Metric.ball (dressedChartCoordinateMatrix ell₀).det
        (|(dressedChartCoordinateMatrix ell₀).det| / 2) := by
  have hG0 : 0 ≤ G := (norm_nonneg _).trans hG
  have ht : ‖ell - ell₀‖ < dressedChartMatrixRadius G d := by
    simpa [Metric.mem_ball, dist_eq_norm] using hell
  set t := ‖ell - ell₀‖ with ht_def
  have ht1 : t < 1 := ht.trans_le (min_le_left _ _)
  have htd : t < d / (8 * (G + 1)) := ht.trans_le (min_le_right _ _)
  have hfst : ‖ell.1 - ell₀.1‖ ≤ t := by
    simpa using norm_fst_le (ell - ell₀)
  have hsnd : ‖ell.2 - ell₀.2‖ ≤ t := by
    simpa using norm_snd_le (ell - ell₀)
  have h0fst : ‖ell₀.1‖ ≤ G := (norm_fst_le ell₀).trans hG
  have h0snd : ‖ell₀.2‖ ≤ G := (norm_snd_le ell₀).trans hG
  have ha : |ell.1.re - ell₀.1.re| ≤ t := by
    simpa using (Complex.abs_re_le_norm (ell.1 - ell₀.1)).trans hfst
  have hc : |ell.1.im - ell₀.1.im| ≤ t := by
    simpa using (Complex.abs_im_le_norm (ell.1 - ell₀.1)).trans hfst
  have hb : |ell.2.re - ell₀.2.re| ≤ t := by
    simpa using (Complex.abs_re_le_norm (ell.2 - ell₀.2)).trans hsnd
  have hdd : |ell.2.im - ell₀.2.im| ≤ t := by
    simpa using (Complex.abs_im_le_norm (ell.2 - ell₀.2)).trans hsnd
  have ha0 : |ell₀.1.re| ≤ G := (Complex.abs_re_le_norm _).trans h0fst
  have hb0 : |ell₀.2.re| ≤ G := (Complex.abs_re_le_norm _).trans h0snd
  have hc1 : |ell.1.im| ≤ G + 1 := by
    have := abs_sub_abs_le_abs_sub ell.1.im ell₀.1.im
    have h0 : |ell₀.1.im| ≤ G := (Complex.abs_im_le_norm _).trans h0fst
    linarith
  have hd1 : |ell.2.im| ≤ G + 1 := by
    have := abs_sub_abs_le_abs_sub ell.2.im ell₀.2.im
    have h0 : |ell₀.2.im| ≤ G := (Complex.abs_im_le_norm _).trans h0snd
    linarith
  have hdet : (dressedChartCoordinateMatrix ell).det - (dressedChartCoordinateMatrix ell₀).det =
      (ell.1.re - ell₀.1.re) * ell.2.im + ell₀.1.re * (ell.2.im - ell₀.2.im) -
        (ell.2.re - ell₀.2.re) * ell.1.im - ell₀.2.re * (ell.1.im - ell₀.1.im) := by
    simp only [dressedChartCoordinateMatrix, Matrix.det_fin_two_of]
    ring
  have hbound : |(dressedChartCoordinateMatrix ell).det -
      (dressedChartCoordinateMatrix ell₀).det| ≤ 4 * (G + 1) * t := by
    rw [hdet]
    have e1 : |(ell.1.re - ell₀.1.re) * ell.2.im| ≤ t * (G + 1) := by
      rw [abs_mul]; exact mul_le_mul ha hd1 (abs_nonneg _) (by linarith [abs_nonneg (ell.1.re - ell₀.1.re)])
    have e2 : |ell₀.1.re * (ell.2.im - ell₀.2.im)| ≤ G * t := by
      rw [abs_mul]; exact mul_le_mul ha0 hdd (abs_nonneg _) hG0
    have e3 : |(ell.2.re - ell₀.2.re) * ell.1.im| ≤ t * (G + 1) := by
      rw [abs_mul]; exact mul_le_mul hb hc1 (abs_nonneg _) (by linarith [abs_nonneg (ell.2.re - ell₀.2.re)])
    have e4 : |ell₀.2.re * (ell.1.im - ell₀.1.im)| ≤ G * t := by
      rw [abs_mul]; exact mul_le_mul hb0 hc (abs_nonneg _) hG0
    calc
      |(ell.1.re - ell₀.1.re) * ell.2.im + ell₀.1.re * (ell.2.im - ell₀.2.im) -
          (ell.2.re - ell₀.2.re) * ell.1.im - ell₀.2.re * (ell.1.im - ell₀.1.im)|
          ≤ |(ell.1.re - ell₀.1.re) * ell.2.im| + |ell₀.1.re * (ell.2.im - ell₀.2.im)| +
            |(ell.2.re - ell₀.2.re) * ell.1.im| + |ell₀.2.re * (ell.1.im - ell₀.1.im)| := by
        set A := (ell.1.re - ell₀.1.re) * ell.2.im
        set B := ell₀.1.re * (ell.2.im - ell₀.2.im)
        set C := (ell.2.re - ell₀.2.re) * ell.1.im
        set D := ell₀.2.re * (ell.1.im - ell₀.1.im)
        rw [abs_le]
        constructor <;>
          linarith [le_abs_self A, neg_abs_le A, le_abs_self B, neg_abs_le B, le_abs_self C,
            neg_abs_le C, le_abs_self D, neg_abs_le D]
      _ ≤ t * (G + 1) + G * t + t * (G + 1) + G * t := by linarith
      _ ≤ 4 * (G + 1) * t := by nlinarith [norm_nonneg (ell - ell₀)]
  have hsmall : 4 * (G + 1) * t < |(dressedChartCoordinateMatrix ell₀).det| / 2 := by
    have hpos : 0 < 8 * (G + 1) := by positivity
    have : t * (8 * (G + 1)) < d := (lt_div_iff₀ hpos).mp htd
    nlinarith
  rw [Metric.mem_ball, Real.dist_eq]
  exact lt_of_le_of_lt hbound hsmall

/-- **Moving-matrix bounds with explicit constants.** The moving coordinate matrices and their
inverses have the common entry bound `dressedChartMatrixBound C₀ G d` on the explicit parameter
region `s₀, b⋆ ≤ dressedChartMatrixScale C₀ η₀ G d`, given the chart estimates with constants
`C₀, η₀`, a bound `G` for the base differential and a lower bound `d` for its determinant (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). The inverse is the
explicit two-sided inverse matrix from `dressedChartInverseMatrix`. -/
theorem dressedDispersionFamily_movingMatrix_bounds_of_constants
    (B : DressedDispersionFamilyChartData) {C₀ η₀ G d : ℝ} (hC₀ : 0 < C₀) (hη₀ : 0 < η₀)
    (hEstimate : DressedChartEstimateAt B C₀ η₀)
    (hG : ‖bareGradientCoordinates B.D (B.p 0)‖ ≤ G) (hd : 0 < d)
    (hdle : d ≤ |(dressedChartCoordinateMatrix (bareGradientCoordinates B.D (B.p 0))).det|) :
    DressedChartMatrixBoundsAt B (dressedChartMatrixScale C₀ η₀ G d)
      (dressedChartMatrixBound C₀ G d) := by
  let ell₀ := bareGradientCoordinates B.D (B.p 0)
  let d₀ := (dressedChartCoordinateMatrix ell₀).det
  have hd₀ : d₀ ≠ 0 := dressedChartCoordinateMatrix_base_det_ne_zero B.D (B.p 0)
    (B.simpleZero 0)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans hG
  have hG' : ‖ell₀‖ ≤ G := hG
  have hdle' : d ≤ |d₀| := hdle
  let r := dressedChartMatrixRadius G d
  have hr : 0 < r := dressedChartMatrixRadius_pos hG0 hd
  have hrball : ∀ ell : ℂ × ℂ, ell ∈ Metric.ball ell₀ r →
      ell ∈ {ell : ℂ × ℂ |
        (dressedChartCoordinateMatrix ell).det ∈ Metric.ball d₀ (|d₀| / 2)} :=
    fun ell hell => dressedChartCoordinateMatrix_det_mem_ball ell₀ ell hG' hd hdle' hell
  let ε := min (min 1 (min (η₀ / 2) (r / (2 * C₀))))
    (1 / (C₀ + 1))
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  have hεone : ε ≤ 1 := by
    dsimp [ε]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hεη : ε ≤ η₀ / 2 := by
    dsimp [ε]
    exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεr : ε ≤ r / (2 * C₀) := by
    dsimp [ε]
    exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεC : ε ≤ 1 / (C₀ + 1) := by
    dsimp [ε]
    exact min_le_right _ _
  let K₀ := G + C₀ + 1
  let K₁ := 2 * K₀ / d
  let K := K₀ + K₁ + 1
  have hK₀ : 0 < K₀ := by dsimp [K₀]; linarith
  have hK₁ : 0 < K₁ := by
    dsimp [K₁]
    exact div_pos (by linarith) hd
  have hK : 0 < K := by dsimp [K]; positivity
  show DressedChartMatrixBoundsAt B ε K
  intro s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy
  have hsmall : bStar * s₀ ^ 2 < η₀ := by
    have hprod : bStar * s₀ ^ 2 ≤ ε ^ 3 := by
      calc
        bStar * s₀ ^ 2 ≤ ε * ε ^ 2 := by gcongr
        _ = ε ^ 3 := by ring
    have hcube : ε ^ 3 ≤ ε := by
      nlinarith [mul_nonneg (sq_nonneg ε) (by linarith : 0 ≤ 1 - ε)]
    have : ε < η₀ := by linarith [hεη]
    exact lt_of_le_of_lt (hprod.trans hcube) this
  obtain ⟨hDomain, hPoint, hCoefficient⟩ :=
    hEstimate s₀ hs₀ bStar (le_trans hs₀ε hεone) hbStar hsmall y hy
  let ell := dressedDispersionFamilyChartCoefficient B ⟨s₀, hs₀⟩ y
  let M := dressedChartCoordinateMatrix ell
  have hnormY : physicalChartParameterNorm y ≤ ε ^ 2 := by
    calc
      physicalChartParameterNorm y ≤ bStar * s₀ := hy
      _ ≤ ε * ε := mul_le_mul hbStarε hs₀ε (le_of_lt hs₀) (le_of_lt hε)
      _ = ε ^ 2 := by ring
  have hnormY_le : physicalChartParameterNorm y ≤ 1 := by
    have hεsq : ε ^ 2 ≤ 1 := by nlinarith [sq_nonneg ε]
    exact hnormY.trans hεsq
  have hclose : ‖ell - ell₀‖ < r := by
    have hbound : ‖ell - ell₀‖ ≤ C₀ * physicalChartParameterNorm y := by
      simpa [ell, dressedDispersionFamilyChartCoefficient, dressedDispersionFamilyChartPoint,
        ell₀] using hCoefficient
    have hεbound : C₀ * ε ≤ r / 2 := by
      calc
        C₀ * ε ≤ C₀ * (r / (2 * C₀)) :=
          mul_le_mul_of_nonneg_left hεr (le_of_lt hC₀)
        _ = r / 2 := by field_simp
    have hnormStep : C₀ * physicalChartParameterNorm y ≤ C₀ * ε := by
      have hεsq : ε ^ 2 ≤ ε := by nlinarith [sq_nonneg ε]
      exact mul_le_mul_of_nonneg_left (hnormY.trans hεsq) (le_of_lt hC₀)
    linarith
  have hballEll : ell ∈ Metric.ball ell₀ r :=
    Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hclose)
  have hdetBall : M.det ∈ Metric.ball d₀ (|d₀| / 2) := by
    apply hrball
    simpa [M, ell, ell₀, dressedDispersionFamilyCoordinateMatrix] using hballEll
  have hdetDistance : |M.det - d₀| < |d₀| / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hdetBall
  have hdetLower : |d₀| / 2 ≤ |M.det| := by
    have htriangle : |d₀| ≤ |d₀ - M.det| + |M.det| := by
      calc
        |d₀| = |(d₀ - M.det) + M.det| := by congr 1; ring
        _ ≤ |d₀ - M.det| + |M.det| := abs_add_le _ _
    have hsymm : |d₀ - M.det| = |M.det - d₀| := by rw [abs_sub_comm]
    rw [hsymm] at htriangle
    linarith
  have hdet : M.det ≠ 0 := by
    intro hzero
    have habs : |M.det| = 0 := by simp [hzero]
    have hd₀pos : 0 < |d₀| := abs_pos.mpr hd₀
    rw [habs] at hdetLower
    linarith
  have hinverse := dressedChartInverseMatrix_mul ell hdet
  have hnormEll : ‖ell‖ ≤ K₀ := by
    have hsum : ell = (ell - ell₀) + ell₀ := by abel
    rw [hsum]
    have hdiff : ‖ell - ell₀‖ ≤ C₀ * physicalChartParameterNorm y := by
      simpa [ell, dressedDispersionFamilyChartCoefficient, dressedDispersionFamilyChartPoint,
        ell₀] using hCoefficient
    have hCbound : C₀ * physicalChartParameterNorm y ≤ C₀ := by
      calc
        C₀ * physicalChartParameterNorm y ≤ C₀ * 1 :=
          mul_le_mul_of_nonneg_left hnormY_le (le_of_lt hC₀)
        _ = C₀ := by ring
    dsimp [K₀]
    calc
      ‖(ell - ell₀) + ell₀‖ ≤ ‖ell - ell₀‖ + ‖ell₀‖ := norm_add_le _ _
      _ ≤ C₀ + ‖ell₀‖ := by linarith
      _ ≤ G + C₀ + 1 := by linarith
  have hentry : ∀ i j, |M i j| ≤ K₀ := by
    intro i j
    have h1 : ‖ell.1‖ ≤ ‖ell‖ := by
      rw [Prod.norm_def]
      exact le_max_left _ _
    have h2 : ‖ell.2‖ ≤ ‖ell‖ := by
      rw [Prod.norm_def]
      exact le_max_right _ _
    fin_cases i <;> fin_cases j
    · simpa [M, dressedChartCoordinateMatrix] using
        (Complex.abs_re_le_norm ell.1).trans (h1.trans hnormEll)
    · simpa [M, dressedChartCoordinateMatrix] using
        (Complex.abs_re_le_norm ell.2).trans (h2.trans hnormEll)
    · simpa [M, dressedChartCoordinateMatrix] using
        (Complex.abs_im_le_norm ell.1).trans (h1.trans hnormEll)
    · simpa [M, dressedChartCoordinateMatrix] using
        (Complex.abs_im_le_norm ell.2).trans (h2.trans hnormEll)
  have hinvEntry : ∀ i j, |dressedChartInverseMatrix ell i j| ≤ K₁ := by
    intro i j
    have hd₀pos : 0 < |d₀| := abs_pos.mpr hd₀
    have hdetpos : 0 < |M.det| := lt_of_lt_of_le (by positivity) hdetLower
    have hdetVal : M.det = ell.1.re * ell.2.im - ell.2.re * ell.1.im := by
      simp [M, dressedChartCoordinateMatrix, Matrix.det_fin_two_of]
    have hquot (a : ℝ) (ha : |a| ≤ K₀) : |a / M.det| ≤ K₁ := by
      have hdiv : |a| / |M.det| ≤ K₀ / (d / 2) :=
        div_le_div₀ hK₀.le ha (by positivity) (by linarith [hdetLower, hdle'])
      have heq : K₀ / (d / 2) = K₁ := by
        dsimp [K₁]
        field_simp
      simpa [abs_div] using hdiv.trans_eq heq
    have hentryBounds := hentry
    fin_cases i <;> fin_cases j
    · simpa [dressedChartInverseMatrix, dressedChartCoordinateMatrix,
        Matrix.det_fin_two_of, abs_div, hdetVal] using
        hquot ell.2.im (hentryBounds 1 1)
    · simpa [dressedChartInverseMatrix, dressedChartCoordinateMatrix,
        Matrix.det_fin_two_of, abs_div, abs_neg, hdetVal] using
        hquot ell.2.re (hentryBounds 0 1)
    · simpa [dressedChartInverseMatrix, dressedChartCoordinateMatrix,
        Matrix.det_fin_two_of, abs_div, abs_neg, hdetVal] using
        hquot ell.1.im (hentryBounds 1 0)
    · simpa [dressedChartInverseMatrix, dressedChartCoordinateMatrix,
        Matrix.det_fin_two_of, abs_div, hdetVal] using
        hquot ell.1.re (hentryBounds 0 0)
  refine ⟨hdet, hinverse.1, hinverse.2, ?_⟩
  intro i j
  constructor
  · exact (hentry i j).trans (by dsimp [K]; linarith)
  · exact (hinvEntry i j).trans (by dsimp [K]; linarith)

/-- The moving coordinate matrices and their inverses have common entry bounds on a sufficiently
small physical parameter region (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). The inverse is the
explicit two-sided inverse matrix from `dressedChartInverseMatrix`. -/
theorem dressedDispersionFamily_movingMatrix_bounds
    (B : DressedDispersionFamilyChartData) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ s₀ : ℝ, ∀ hs₀ : 0 < s₀, s₀ ≤ ε →
        ∀ bStar : ℝ, 0 < bStar → bStar ≤ ε →
          ∀ y : PhysicalChartParameter,
            physicalChartParameterNorm y ≤ bStar * s₀ →
              let ell := dressedDispersionFamilyChartCoefficient B ⟨s₀, hs₀⟩ y
              let M := dressedChartCoordinateMatrix ell
              M.det ≠ 0 ∧
                dressedChartInverseMatrix ell * M = 1 ∧
                M * dressedChartInverseMatrix ell = 1 ∧
                ∀ i j, |M i j| ≤ K ∧
                  |dressedChartInverseMatrix ell i j| ≤ K := by
  obtain ⟨C₀, η₀, hC₀, hη₀, hEstimate⟩ :=
    dressedDispersionFamily_chartEstimate_twoZero B
  have hd₀ := dressedChartCoordinateMatrix_base_det_ne_zero B.D (B.p 0) (B.simpleZero 0)
  have hG0 : 0 ≤ ‖bareGradientCoordinates B.D (B.p 0)‖ := norm_nonneg _
  exact ⟨_, _, dressedChartMatrixScale_pos hC₀ hη₀ hG0 (abs_pos.mpr hd₀),
    dressedChartMatrixBound_pos hC₀ hG0 (abs_pos.mpr hd₀),
    dressedDispersionFamily_movingMatrix_bounds_of_constants B hC₀ hη₀ hEstimate le_rfl
      (abs_pos.mpr hd₀) le_rfl⟩

/-- A matrix whose entries are bounded by `K` expands Euclidean momentum norm by at most the
coarse factor `4K` in these two real coordinates. -/
private theorem dressedChartMatrixApply_norm_le
    (M : Matrix (Fin 2) (Fin 2) ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hM : ∀ i j, |M i j| ≤ K) (q : ℝ × ℝ) :
    momentumNorm (dressedChartMatrixApply M q) ≤ 4 * K * momentumNorm q := by
  have hq₁ : |q.1| ≤ momentumNorm q := by
    calc
      |q.1| = ‖q.1‖ := by simp
      _ ≤ ‖q‖ := by rw [Prod.norm_def]; exact le_max_left _ _
      _ ≤ momentumNorm q := momentumProductNorm_le q
  have hq₂ : |q.2| ≤ momentumNorm q := by
    calc
      |q.2| = ‖q.2‖ := by simp
      _ ≤ ‖q‖ := by rw [Prod.norm_def]; exact le_max_right _ _
      _ ≤ momentumNorm q := momentumProductNorm_le q
  have hcoord : ∀ i, |(Matrix.mulVec M ![q.1, q.2]) i| ≤
      2 * K * momentumNorm q := by
    intro i
    have hrow : (Matrix.mulVec M ![q.1, q.2]) i =
        M i 0 * q.1 + M i 1 * q.2 := by
      fin_cases i <;> simp [Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]
    rw [hrow]
    have h₁ : |M i 0| * |q.1| ≤ K * momentumNorm q := by
      calc
        |M i 0| * |q.1| ≤ K * |q.1| :=
          mul_le_mul_of_nonneg_right (hM i 0) (abs_nonneg _)
        _ ≤ K * momentumNorm q := mul_le_mul_of_nonneg_left hq₁ hK
    have h₂ : |M i 1| * |q.2| ≤ K * momentumNorm q := by
      calc
        |M i 1| * |q.2| ≤ K * |q.2| :=
          mul_le_mul_of_nonneg_right (hM i 1) (abs_nonneg _)
        _ ≤ K * momentumNorm q := mul_le_mul_of_nonneg_left hq₂ hK
    calc
      |M i 0 * q.1 + M i 1 * q.2| ≤
          |M i 0 * q.1| + |M i 1 * q.2| := abs_add_le _ _
      _ = |M i 0| * |q.1| + |M i 1| * |q.2| := by rw [abs_mul, abs_mul]
      _ ≤ K * momentumNorm q + K * momentumNorm q := add_le_add h₁ h₂
      _ = 2 * K * momentumNorm q := by ring
  have hprod : ‖dressedChartMatrixApply M q‖ ≤ 2 * K * momentumNorm q := by
    rw [Prod.norm_def]
    apply max_le
    · exact (le_abs_self _).trans (by simpa [dressedChartMatrixApply] using hcoord 0)
    · exact (le_abs_self _).trans (by simpa [dressedChartMatrixApply] using hcoord 1)
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
  calc
    momentumNorm (dressedChartMatrixApply M q) ≤
        Real.sqrt 2 * ‖dressedChartMatrixApply M q‖ :=
      momentumNorm_le_sqrt_two_mul_productNorm _
    _ ≤ Real.sqrt 2 * (2 * K * momentumNorm q) :=
      mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg _)
    _ ≤ 2 * (2 * K * momentumNorm q) :=
      mul_le_mul_of_nonneg_right hsqrt
        (mul_nonneg (mul_nonneg (by norm_num) hK) (momentumNorm_nonneg q))
    _ = 4 * K * momentumNorm q := by ring

/-- Applying the explicit inverse after the coordinate matrix recovers the original momentum. -/
private theorem dressedChartMatrixApply_inverse
    (N M : Matrix (Fin 2) (Fin 2) ℝ) (hNM : N * M = 1)
    (q : ℝ × ℝ) :
    dressedChartMatrixApply N (dressedChartMatrixApply M q) = q := by
  let v : Fin 2 → ℝ := ![q.1, q.2]
  have hvec : ![(dressedChartMatrixApply N (dressedChartMatrixApply M q)).1,
      (dressedChartMatrixApply N (dressedChartMatrixApply M q)).2] =
        Matrix.mulVec N (Matrix.mulVec M v) := by
    funext i
    fin_cases i <;> simp [dressedChartMatrixApply, v, Matrix.mulVec,
      Matrix.vecHead, Matrix.vecTail]
  have hmul : Matrix.mulVec N (Matrix.mulVec M v) = v := by
    rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
  apply Prod.ext
  · have h := congrArg (fun w : Fin 2 → ℝ => w 0) (hvec.trans hmul)
    simpa [v, dressedChartMatrixApply] using h
  · have h := congrArg (fun w : Fin 2 → ℝ => w 1) (hvec.trans hmul)
    simpa [v, dressedChartMatrixApply] using h

/-- The support conclusion of `dressedDispersionFamily_cutoff_support_bound` at a given scale
threshold `ε` and support constant `K`. -/
def DressedChartSupportAt (B : DressedDispersionFamilyChartData) (ε K : ℝ) : Prop :=
  ∀ s₀ : ℝ, ∀ hs₀ : 0 < s₀, s₀ ≤ ε →
    ∀ bStar : ℝ, 0 < bStar → bStar ≤ ε →
      ∀ y : PhysicalChartParameter,
        physicalChartParameterNorm y ≤ bStar * s₀ →
          ∀ q : ℝ × ℝ,
            dressedDispersionFamilyAdaptedCutoff B ⟨s₀, hs₀⟩ y q ≠ 0 →
              momentumNorm q ≤ K * s₀

/-- The adapted cutoffs are supported in `|q| ≤ 8K s₀` wherever the moving-matrix bounds hold
with entry bound `K` (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem dressedDispersionFamily_cutoff_support_bound_of_matrix
    (B : DressedDispersionFamilyChartData) {ε K : ℝ} (hK : 0 < K)
    (hMatrix : DressedChartMatrixBoundsAt B ε K) : DressedChartSupportAt B ε (8 * K) := by
  intro s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy q hcut
  let ell := dressedDispersionFamilyChartCoefficient B ⟨s₀, hs₀⟩ y
  let M := dressedChartCoordinateMatrix ell
  let N := dressedChartInverseMatrix ell
  let Aq := dressedChartMatrixApply M q
  obtain ⟨hdet, hNM, hMN, hentries⟩ :=
    hMatrix s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy
  have hNentries : ∀ i j, |N i j| ≤ K := by
    intro i j
    simpa [N, ell, dressedChartInverseMatrix] using (hentries i j).2
  have hAqCut : B.chi (Aq.1 / s₀, Aq.2 / s₀) ≠ 0 := by
    simpa [Aq, ell, M, dressedDispersionFamilyAdaptedCutoff,
      dressedDispersionFamilyCoordinateMatrix] using hcut
  have hscaledLt : momentumNorm (Aq.1 / s₀, Aq.2 / s₀) < 2 := by
    by_contra hnot
    have hge : 2 ≤ momentumNorm (Aq.1 / s₀, Aq.2 / s₀) := le_of_not_gt hnot
    have hzero := B.chi_zero (Aq.1 / s₀, Aq.2 / s₀) hge
    exact hAqCut hzero
  have hnormDiv : momentumNorm (Aq.1 / s₀, Aq.2 / s₀) =
      momentumNorm Aq / s₀ := momentumNorm_div Aq s₀ hs₀
  have hAqNorm : momentumNorm Aq < 2 * s₀ := by
    rw [hnormDiv] at hscaledLt
    exact (div_lt_iff₀ hs₀).mp hscaledLt
  have hrecover := dressedChartMatrixApply_inverse N M hNM q
  have hbound := dressedChartMatrixApply_norm_le N K (le_of_lt hK) hNentries Aq
  have hbound' : momentumNorm (dressedChartMatrixApply N Aq) ≤
      4 * K * momentumNorm Aq := by simpa [N] using hbound
  have hqbound : momentumNorm q ≤ 4 * K * momentumNorm Aq := by
    rw [← hrecover]
    simpa [Aq, N] using hbound'
  have hfinal : 4 * K * momentumNorm Aq < (8 * K) * s₀ := by
    have hmul := mul_lt_mul_of_pos_left hAqNorm (by positivity : 0 < 4 * K)
    nlinarith
  exact le_of_lt (lt_of_le_of_lt hqbound hfinal)

/-- Every nonzero point of the adapted cutoff lies in a uniformly small chart around its moving
zero (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem dressedDispersionFamily_cutoff_support_bound
    (B : DressedDispersionFamilyChartData) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
      ∀ s₀ : ℝ, ∀ hs₀ : 0 < s₀, s₀ ≤ ε →
        ∀ bStar : ℝ, 0 < bStar → bStar ≤ ε →
          ∀ y : PhysicalChartParameter,
            physicalChartParameterNorm y ≤ bStar * s₀ →
              ∀ q : ℝ × ℝ,
                dressedDispersionFamilyAdaptedCutoff B ⟨s₀, hs₀⟩ y q ≠ 0 →
                  momentumNorm q ≤ K * s₀ := by
  obtain ⟨ε, K, hε, hK, hMatrix⟩ := dressedDispersionFamily_movingMatrix_bounds B
  exact ⟨ε, 8 * K, hε, by positivity,
    dressedDispersionFamily_cutoff_support_bound_of_matrix B hK hMatrix⟩

/-- A period vector in momentum coordinates (eq. (5.20) [`eq:physical-parameter-chart`]). -/
noncomputable def dressedDispersionFamilyPeriod (m n : ℤ) : ℝ × ℝ :=
  (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))

/-- The fixed torus chart around one of the two bare zeros.  It is the union of the radius-`ρ`
balls around all period representatives of that zero (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
@[expose] def dressedDispersionFamilyFixedTorusChart
    (B : DressedDispersionFamilyChartData) (ω : Fin 2) (ρ : ℝ) : Set (ℝ × ℝ) :=
  {k | ∃ m n : ℤ,
    momentumNorm (k - Complex.equivRealProd (B.p ω) -
      dressedDispersionFamilyPeriod m n) < ρ}

/-- The plus bare zero viewed as an offset from the moving plus chart center
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
noncomputable def dressedDispersionFamilyPlusBareOffset
    (B : DressedDispersionFamilyChartData) (s₀ : {x : ℝ // 0 < x})
    (y : PhysicalChartParameter) : ℝ × ℝ :=
  Complex.equivRealProd (B.p 0 - dressedDispersionFamilyChartPoint B s₀ y)

/-- The minus bare zero viewed as an offset from the moving minus chart center
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
noncomputable def dressedDispersionFamilyMinusBareOffset
    (B : DressedDispersionFamilyChartData) (s₀ : {x : ℝ // 0 < x})
    (y : PhysicalChartParameter) : ℝ × ℝ :=
  Complex.equivRealProd (B.p 1 + dressedDispersionFamilyChartPoint B s₀ y)

/-- The Euclidean momentum norm is subadditive, by its identification with the complex norm. -/
private theorem momentumNorm_sub_le (a b : ℝ × ℝ) :
    momentumNorm (a - b) ≤ momentumNorm a + momentumNorm b := by
  let ca : ℂ := (a.1 : ℂ) + a.2 * Complex.I
  let cb : ℂ := (b.1 : ℂ) + b.2 * Complex.I
  have hcoordA : Complex.equivRealProd ca = a := by
    ext <;> simp [ca, Complex.equivRealProd]
  have hcoordB : Complex.equivRealProd cb = b := by
    ext <;> simp [cb, Complex.equivRealProd]
  have hcoordSub : Complex.equivRealProd (ca - cb) = a - b := by
    ext <;> simp [ca, cb, Complex.equivRealProd, Complex.mul_re, Complex.mul_im] <;> ring
  have hA : momentumNorm a = ‖ca‖ := by
    rw [← hcoordA]
    exact momentumNorm_equivRealProd ca
  have hB : momentumNorm b = ‖cb‖ := by
    rw [← hcoordB]
    exact momentumNorm_equivRealProd cb
  have hsub : momentumNorm (a - b) = ‖ca - cb‖ := by
    rw [← hcoordSub]
    exact momentumNorm_equivRealProd (ca - cb)
  rw [hsub, hA, hB]
  exact norm_sub_le _ _

/-- Subadditivity for momentum vectors. -/
private theorem momentumNorm_add_le (a b : ℝ × ℝ) :
    momentumNorm (a + b) ≤ momentumNorm a + momentumNorm b := by
  have h := momentumNorm_sub_le a (-b)
  simpa [momentumNorm] using h

/-- Negation preserves the Euclidean momentum norm. -/
private theorem momentumNorm_neg (q : ℝ × ℝ) : momentumNorm (-q) = momentumNorm q := by
  simp [momentumNorm]

/-- Translating a point and its chart center commutes with the real-coordinate identification. -/
private theorem equivRealProd_translation (z w : ℂ) (q : ℝ × ℝ) :
    Complex.equivRealProd z + q - Complex.equivRealProd w =
      Complex.equivRealProd (z - w) + q := by
  ext <;> simp [Complex.equivRealProd] <;> ring

/-- The chart matrix acts linearly on momentum coordinates. -/
private theorem dressedChartMatrixApply_add (M : Matrix (Fin 2) (Fin 2) ℝ)
    (q r : ℝ × ℝ) :
    dressedChartMatrixApply M (q + r) =
      dressedChartMatrixApply M q + dressedChartMatrixApply M r := by
  ext <;> simp [dressedChartMatrixApply, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- The scaled matrix action also distributes over addition. -/
private theorem dressedChartMatrixApply_scaled_add (M : Matrix (Fin 2) (Fin 2) ℝ)
    (q r : ℝ × ℝ) (s₀ : ℝ) (hs₀ : s₀ ≠ 0) :
    ((dressedChartMatrixApply M (q + r)).1 / s₀,
      (dressedChartMatrixApply M (q + r)).2 / s₀) =
    ((dressedChartMatrixApply M q).1 / s₀,
      (dressedChartMatrixApply M q).2 / s₀) +
      ((dressedChartMatrixApply M r).1 / s₀,
        (dressedChartMatrixApply M r).2 / s₀) := by
  rw [dressedChartMatrixApply_add]
  apply Prod.ext
  · simp only [Prod.fst_add]
    field_simp [hs₀]
  · simp only [Prod.snd_add]
    field_simp [hs₀]

/-- The two fixed charts are disjoint whenever their radius is less than half the torus
separation (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem dressedDispersionFamily_fixedTorusCharts_disjoint
    (B : DressedDispersionFamilyChartData) {δ ρ : ℝ}
    (hδ : 0 < δ)
    (hseparation : ∀ m n : ℤ, δ ≤ momentumNorm
      (Complex.equivRealProd (B.p 0 - B.p 1) - dressedDispersionFamilyPeriod m n))
    (hρ : 2 * ρ < δ) :
    Disjoint (dressedDispersionFamilyFixedTorusChart B 0 ρ)
      (dressedDispersionFamilyFixedTorusChart B 1 ρ) := by
  apply Set.disjoint_left.mpr
  intro k hk₀ hk₁
  obtain ⟨m₀, n₀, h₀⟩ := hk₀
  obtain ⟨m₁, n₁, h₁⟩ := hk₁
  let c₀ := Complex.equivRealProd (B.p 0)
  let c₁ := Complex.equivRealProd (B.p 1)
  let t₀ := dressedDispersionFamilyPeriod m₀ n₀
  let t₁ := dressedDispersionFamilyPeriod m₁ n₁
  have hperiod : dressedDispersionFamilyPeriod (m₁ - m₀) (n₁ - n₀) = t₁ - t₀ := by
    ext <;> simp [dressedDispersionFamilyPeriod, t₀, t₁] <;> ring
  have hsep := hseparation (m₁ - m₀) (n₁ - n₀)
  have hdiff : Complex.equivRealProd (B.p 0 - B.p 1) -
      dressedDispersionFamilyPeriod (m₁ - m₀) (n₁ - n₀) =
        (k - c₁ - t₁) - (k - c₀ - t₀) := by
    rw [hperiod]
    dsimp [c₀, c₁, t₀, t₁]
    ext <;> simp [Complex.equivRealProd, dressedDispersionFamilyPeriod] <;> ring
  have htri := momentumNorm_sub_le (k - c₁ - t₁) (k - c₀ - t₀)
  rw [← hdiff] at htri
  linarith

/-- The explicit scale threshold of `dressedDispersionFamily_chartBounds_of_constants`. -/
noncomputable def dressedChartBoundsScale (C₀ η₀ εM KM εS KS δ : ℝ) : ℝ :=
  min 1 (min (η₀ / 2) (min εM (min εS (min (δ / (8 * (C₀ + (KM + KS + 1) + 1)))
    (1 / (8 * (KM + KS + 1) * C₀))))))

/-- **Chart bounds with explicit constants.** The conclusion of
`dressedDispersionFamily_chartBounds` holds with `C = C₀`, `K = KM + KS + 1`, `ρ = δ/4` and the
explicit threshold `dressedChartBoundsScale`, given the chart estimates (`C₀, η₀`), the
moving-matrix bounds (`εM, KM`), the support bounds (`εS, KS`) and a separation `δ` of the two
zeros (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem dressedDispersionFamily_chartBounds_of_constants
    (B : DressedDispersionFamilyChartData) {C₀ η₀ εM KM εS KS δ : ℝ}
    (hC₀ : 0 < C₀) (hη₀ : 0 < η₀) (hEstimate : DressedChartEstimateAt B C₀ η₀)
    (hεM : 0 < εM) (hKM : 0 < KM) (hMatrix : DressedChartMatrixBoundsAt B εM KM)
    (hεS : 0 < εS) (hKS : 0 < KS) (hSupport : DressedChartSupportAt B εS KS)
    (hδ : 0 < δ) (hseparation : ∀ m n : ℤ,
      δ ≤ momentumNorm (Complex.equivRealProd (B.p 0 - B.p 1) -
        (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)))) :
    ∃ C K ρ rInner ε : ℝ, C = C₀ ∧ K = KM + KS + 1 ∧ ρ = δ / 4 ∧
      ε = dressedChartBoundsScale C₀ η₀ εM KM εS KS δ ∧
      0 < C ∧ 0 < K ∧ 0 < ρ ∧ 0 < rInner ∧ 0 < ε ∧
      Disjoint (dressedDispersionFamilyFixedTorusChart B 0 ρ)
        (dressedDispersionFamilyFixedTorusChart B 1 ρ) ∧
      ∀ s₀ : ℝ, ∀ hs₀ : 0 < s₀, s₀ ≤ ε →
        ∀ bStar : ℝ, 0 < bStar → bStar ≤ ε →
          ∀ y : PhysicalChartParameter,
            physicalChartParameterNorm y ≤ bStar * s₀ →
              y ∈ physicalParameterChartDomain B.D (B.p 0) (B.simpleZero 0)
                  ⟨s₀, hs₀⟩ ∧
              ‖dressedDispersionFamilyChartPoint B ⟨s₀, hs₀⟩ y - B.p 0‖ ≤
                C * s₀ * physicalChartParameterNorm y ∧
              ‖dressedDispersionFamilyChartCoefficient B ⟨s₀, hs₀⟩ y -
                  bareGradientCoordinates B.D (B.p 0)‖ ≤
                C * physicalChartParameterNorm y ∧
              (dressedDispersionFamilyCoordinateMatrix B ⟨s₀, hs₀⟩ y).det ≠ 0 ∧
              dressedChartInverseMatrix
                  (dressedDispersionFamilyChartCoefficient B ⟨s₀, hs₀⟩ y) *
                dressedDispersionFamilyCoordinateMatrix B ⟨s₀, hs₀⟩ y = 1 ∧
              dressedDispersionFamilyCoordinateMatrix B ⟨s₀, hs₀⟩ y *
                dressedChartInverseMatrix
                  (dressedDispersionFamilyChartCoefficient B ⟨s₀, hs₀⟩ y) = 1 ∧
              (∀ i j : Fin 2,
                |dressedDispersionFamilyCoordinateMatrix B ⟨s₀, hs₀⟩ y i j| ≤ K ∧
                |dressedChartInverseMatrix
                    (dressedDispersionFamilyChartCoefficient B ⟨s₀, hs₀⟩ y) i j| ≤ K) ∧
              (∀ q : ℝ × ℝ,
                dressedDispersionFamilyAdaptedCutoff B ⟨s₀, hs₀⟩ y q ≠ 0 →
                  momentumNorm q ≤ K * s₀) ∧
              (∀ q : ℝ × ℝ,
                dressedDispersionFamilyMinusAdaptedCutoff B ⟨s₀, hs₀⟩ y q ≠ 0 →
                  momentumNorm q ≤ K * s₀) ∧
              (∀ q : ℝ × ℝ,
                dressedDispersionFamilyAdaptedCutoff B ⟨s₀, hs₀⟩ y q ≠ 0 →
                  Complex.equivRealProd
                      (dressedDispersionFamilyChartPoint B ⟨s₀, hs₀⟩ y) + q ∈
                    dressedDispersionFamilyFixedTorusChart B 0 ρ) ∧
              (∀ q : ℝ × ℝ,
                dressedDispersionFamilyMinusAdaptedCutoff B ⟨s₀, hs₀⟩ y q ≠ 0 →
                  Complex.equivRealProd
                      (-dressedDispersionFamilyChartPoint B ⟨s₀, hs₀⟩ y) + q ∈
                    dressedDispersionFamilyFixedTorusChart B 1 ρ) ∧
              (∀ v : ℝ × ℝ,
                momentumNorm v ≤ rInner * s₀ →
                  dressedDispersionFamilyAdaptedCutoff B ⟨s₀, hs₀⟩ y
                    (dressedDispersionFamilyPlusBareOffset B ⟨s₀, hs₀⟩ y + v) = 1 ∧
                  dressedDispersionFamilyMinusAdaptedCutoff B ⟨s₀, hs₀⟩ y
                    (dressedDispersionFamilyMinusBareOffset B ⟨s₀, hs₀⟩ y + v) = 1) := by
  let K := KM + KS + 1
  let ρ := δ / 4
  let rInner := 1 / (8 * (K + 1))
  let εgeom := δ / (8 * (C₀ + K + 1))
  let εinner := 1 / (8 * K * C₀)
  let ε := min 1 (min (η₀ / 2) (min εM (min εS (min εgeom εinner))))
  have hK : 0 < K := by dsimp [K]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hrInner : 0 < rInner := by dsimp [rInner]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεone : ε ≤ 1 := by dsimp [ε]; exact min_le_left _ _
  have hεrest : ε ≤ min (η₀ / 2) (min εM (min εS (min εgeom εinner))) := by
    dsimp [ε]
    exact min_le_right _ _
  have hεη : ε ≤ η₀ / 2 := hεrest.trans (min_le_left _ _)
  have hεbelow : ε ≤ min εM (min εS (min εgeom εinner)) :=
    hεrest.trans (min_le_right _ _)
  have hεM' : ε ≤ εM := hεbelow.trans (min_le_left _ _)
  have hεtail : ε ≤ min εS (min εgeom εinner) :=
    hεbelow.trans (min_le_right _ _)
  have hεS' : ε ≤ εS := hεtail.trans (min_le_left _ _)
  have hεgeomInner : ε ≤ min εgeom εinner :=
    hεtail.trans (min_le_right _ _)
  have hεgeom' : ε ≤ εgeom := hεgeomInner.trans (min_le_left _ _)
  have hεinner' : ε ≤ εinner := hεgeomInner.trans (min_le_right _ _)
  have hdisjoint : Disjoint (dressedDispersionFamilyFixedTorusChart B 0 ρ)
      (dressedDispersionFamilyFixedTorusChart B 1 ρ) := by
    apply dressedDispersionFamily_fixedTorusCharts_disjoint B hδ hseparation
    dsimp [ρ]
    linarith
  refine ⟨C₀, K, ρ, rInner, ε, rfl, rfl, rfl, rfl, hC₀, hK, hρ, hrInner, hε, hdisjoint, ?_⟩
  intro s₀ hs₀ hs₀ε bStar hbStar hbStarε y hy
  have hsmall : bStar * s₀ ^ 2 < η₀ := by
    have hsquare : s₀ ^ 2 ≤ ε ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ ε - s₀ by linarith)
        (show 0 ≤ ε + s₀ by positivity)]
    have hprod : bStar * s₀ ^ 2 ≤ ε ^ 3 := by
      calc
        bStar * s₀ ^ 2 ≤ ε * s₀ ^ 2 :=
          mul_le_mul_of_nonneg_right hbStarε (sq_nonneg s₀)
        _ ≤ ε * ε ^ 2 := mul_le_mul_of_nonneg_left hsquare (le_of_lt hε)
        _ = ε ^ 3 := by ring
    have hcube : ε ^ 3 ≤ ε := by
      nlinarith [mul_nonneg (sq_nonneg ε) (by linarith : 0 ≤ 1 - ε)]
    have hεlt : ε < η₀ := by linarith [hεη, hη₀]
    exact lt_of_le_of_lt (hprod.trans hcube) hεlt
  obtain ⟨hDomain, hPoint, hCoefficient⟩ :=
    hEstimate s₀ hs₀ bStar (le_trans hs₀ε hεone) hbStar hsmall y hy
  have hnormYsq : physicalChartParameterNorm y ≤ ε ^ 2 := by
    calc
      physicalChartParameterNorm y ≤ bStar * s₀ := hy
      _ ≤ ε * ε := mul_le_mul hbStarε hs₀ε
        (by positivity : 0 ≤ s₀) (by positivity : 0 ≤ ε)
      _ = ε ^ 2 := by ring
  have hnormY : physicalChartParameterNorm y ≤ ε := by
    have hεsq : ε ^ 2 ≤ ε := by nlinarith [sq_nonneg ε]
    exact hnormYsq.trans hεsq
  let ell := dressedDispersionFamilyChartCoefficient B ⟨s₀, hs₀⟩ y
  let M := dressedChartCoordinateMatrix ell
  let N := dressedChartInverseMatrix ell
  obtain ⟨hdet, hNM, hMN, hentries⟩ :=
    hMatrix s₀ hs₀ (le_trans hs₀ε hεM') bStar hbStar
      (le_trans hbStarε hεM') y hy
  have hentriesK : ∀ i j, |M i j| ≤ K ∧ |N i j| ≤ K := by
    intro i j
    have h := hentries i j
    constructor
    · exact h.1.trans (by dsimp [K]; linarith)
    · exact h.2.trans (by dsimp [K]; linarith)
  have hsupportSmall : ∀ q : ℝ × ℝ,
      dressedDispersionFamilyAdaptedCutoff B ⟨s₀, hs₀⟩ y q ≠ 0 →
        momentumNorm q ≤ K * s₀ := by
    intro q hq
    have hq' := hSupport s₀ hs₀ (le_trans hs₀ε hεS') bStar hbStar
      (le_trans hbStarε hεS') y hy q hq
    exact hq'.trans (mul_le_mul_of_nonneg_right
      (by dsimp [K]; linarith) (le_of_lt hs₀))
  have hminusSupportSmall : ∀ q : ℝ × ℝ,
      dressedDispersionFamilyMinusAdaptedCutoff B ⟨s₀, hs₀⟩ y q ≠ 0 →
        momentumNorm q ≤ K * s₀ := by
    intro q hq
    apply hsupportSmall q
    rw [← dressedDispersionFamily_minusCutoff_eq_plus]
    exact hq
  let p := dressedDispersionFamilyChartPoint B ⟨s₀, hs₀⟩ y
  have hmovePlus : momentumNorm (Complex.equivRealProd (p - B.p 0)) ≤
      C₀ * s₀ * physicalChartParameterNorm y := by
    calc
      momentumNorm (Complex.equivRealProd (p - B.p 0)) = ‖p - B.p 0‖ :=
        momentumNorm_equivRealProd _
      _ ≤ C₀ * s₀ * physicalChartParameterNorm y := by simpa [p] using hPoint
  have hmoveMinus : momentumNorm (Complex.equivRealProd (-p - B.p 1)) ≤
      C₀ * s₀ * physicalChartParameterNorm y := by
    have hcoordinate : Complex.equivRealProd (-p - B.p 1) =
        -Complex.equivRealProd (p - B.p 0) := by
      rw [B.minus_eq_neg_plus]
      ext <;> simp [Complex.equivRealProd] <;> ring
    rw [hcoordinate, momentumNorm_neg]
    exact hmovePlus
  have hcube : ε ^ 3 ≤ ε := by
    nlinarith [mul_nonneg (sq_nonneg ε) (by linarith : 0 ≤ 1 - ε)]
  have hprod : s₀ * physicalChartParameterNorm y ≤ ε ^ 3 := by
    calc
      s₀ * physicalChartParameterNorm y ≤ ε * ε ^ 2 :=
        mul_le_mul hs₀ε hnormYsq
          (by unfold physicalChartParameterNorm; positivity)
          (by positivity)
      _ = ε ^ 3 := by ring
  have hmoveBound : C₀ * s₀ * physicalChartParameterNorm y ≤ C₀ * ε := by
    calc
      C₀ * s₀ * physicalChartParameterNorm y = C₀ *
          (s₀ * physicalChartParameterNorm y) := by ring
      _ ≤ C₀ * ε := mul_le_mul_of_nonneg_left (hprod.trans hcube) (le_of_lt hC₀)
  have hGeomFactor : (C₀ + K + 1) * ε ≤ δ / 8 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * (C₀ + K + 1))).mp hεgeom'
    nlinarith
  have htotalSmall : C₀ * s₀ * physicalChartParameterNorm y + K * s₀ < ρ := by
    have hsupportRadius : K * s₀ ≤ K * ε :=
      mul_le_mul_of_nonneg_left hs₀ε (le_of_lt hK)
    calc
      C₀ * s₀ * physicalChartParameterNorm y + K * s₀ ≤ C₀ * ε + K * ε :=
        add_le_add hmoveBound hsupportRadius
      _ ≤ δ / 8 := by nlinarith [hGeomFactor]
      _ < ρ := by dsimp [ρ]; linarith
  have hdet' : M.det ≠ 0 := by simpa [M, ell] using hdet
  have hNM' : N * M = 1 := by simpa [M, N, ell] using hNM
  have hMN' : M * N = 1 := by simpa [M, N, ell] using hMN
  refine ⟨hDomain, hPoint, hCoefficient, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [M, ell, dressedDispersionFamilyCoordinateMatrix] using hdet'
  · simpa [M, N, ell, dressedDispersionFamilyCoordinateMatrix,
      dressedDispersionFamilyChartCoefficient] using hNM'
  · simpa [M, N, ell, dressedDispersionFamilyCoordinateMatrix,
      dressedDispersionFamilyChartCoefficient] using hMN'
  · intro i j
    simpa [M, N, ell, dressedDispersionFamilyCoordinateMatrix,
      dressedDispersionFamilyChartCoefficient] using hentriesK i j
  · exact hsupportSmall
  · exact hminusSupportSmall
  · intro q hq
    have hqBound := hsupportSmall q hq
    have hshift := equivRealProd_translation p (B.p 0) q
    have hdist : momentumNorm (Complex.equivRealProd p + q -
        Complex.equivRealProd (B.p 0)) < ρ := by
      calc
        momentumNorm (Complex.equivRealProd p + q - Complex.equivRealProd (B.p 0)) =
            momentumNorm (Complex.equivRealProd (p - B.p 0) + q) := by rw [hshift]
        _ ≤ momentumNorm (Complex.equivRealProd (p - B.p 0)) + momentumNorm q :=
          momentumNorm_add_le _ _
        _ ≤ C₀ * s₀ * physicalChartParameterNorm y + K * s₀ :=
          add_le_add hmovePlus hqBound
        _ < ρ := htotalSmall
    refine ⟨0, 0, ?_⟩
    have hzero : dressedDispersionFamilyPeriod 0 0 = (0, 0) := by
      ext <;> simp [dressedDispersionFamilyPeriod]
    rw [hzero]
    have hpair : (Complex.equivRealProd p + q - Complex.equivRealProd (B.p 0)) -
        (0, 0) = Complex.equivRealProd p + q - Complex.equivRealProd (B.p 0) := by
      ext <;> simp
    rw [hpair]
    exact hdist
  · intro q hq
    have hqBound := hminusSupportSmall q hq
    have hshift := equivRealProd_translation (-p) (B.p 1) q
    have hdist : momentumNorm (Complex.equivRealProd (-p) + q -
        Complex.equivRealProd (B.p 1)) < ρ := by
      calc
        momentumNorm (Complex.equivRealProd (-p) + q - Complex.equivRealProd (B.p 1)) =
            momentumNorm (Complex.equivRealProd (-p - B.p 1) + q) := by rw [hshift]
        _ ≤ momentumNorm (Complex.equivRealProd (-p - B.p 1)) + momentumNorm q :=
          momentumNorm_add_le _ _
        _ ≤ C₀ * s₀ * physicalChartParameterNorm y + K * s₀ :=
          add_le_add hmoveMinus hqBound
        _ < ρ := htotalSmall
    refine ⟨0, 0, ?_⟩
    have hzero : dressedDispersionFamilyPeriod 0 0 = (0, 0) := by
      ext <;> simp [dressedDispersionFamilyPeriod]
    rw [hzero]
    have hpair : (Complex.equivRealProd (-p) + q - Complex.equivRealProd (B.p 1)) -
        (0, 0) = Complex.equivRealProd (-p) + q - Complex.equivRealProd (B.p 1) := by
      ext <;> simp
    rw [hpair]
    exact hdist
  · intro v hv
    let qPlus := dressedDispersionFamilyPlusBareOffset B ⟨s₀, hs₀⟩ y
    let qMinus := dressedDispersionFamilyMinusBareOffset B ⟨s₀, hs₀⟩ y
    have hqPlusNeg : qPlus = -Complex.equivRealProd (p - B.p 0) := by
      dsimp [qPlus, dressedDispersionFamilyPlusBareOffset, p]
      ext <;> simp [Complex.equivRealProd] <;> ring
    have hqMinusNeg : qMinus = -qPlus := by
      dsimp [qMinus, qPlus, dressedDispersionFamilyMinusBareOffset,
        dressedDispersionFamilyPlusBareOffset, p]
      rw [B.minus_eq_neg_plus]
      ext <;> simp [Complex.equivRealProd] <;> ring
    have hqPlusNorm : momentumNorm qPlus ≤
        C₀ * s₀ * physicalChartParameterNorm y := by
      rw [hqPlusNeg, momentumNorm_neg]
      exact hmovePlus
    let Aq := dressedChartMatrixApply M qPlus
    let Av := dressedChartMatrixApply M v
    have hAqNorm : momentumNorm Aq ≤ 4 * K * momentumNorm qPlus :=
      dressedChartMatrixApply_norm_le M K (le_of_lt hK)
        (fun i j => (hentriesK i j).1) qPlus
    have hAvNorm : momentumNorm Av ≤ 4 * K * momentumNorm v :=
      dressedChartMatrixApply_norm_le M K (le_of_lt hK)
        (fun i j => (hentriesK i j).1) v
    have hscaledAq : momentumNorm (Aq.1 / s₀, Aq.2 / s₀) ≤
        4 * K * C₀ * physicalChartParameterNorm y := by
      rw [momentumNorm_div Aq s₀ hs₀]
      apply (div_le_iff₀ hs₀).2
      calc
        momentumNorm Aq ≤ 4 * K * C₀ * s₀ * physicalChartParameterNorm y := by
          calc
            momentumNorm Aq ≤ 4 * K * momentumNorm qPlus := hAqNorm
            _ ≤ 4 * K * (C₀ * s₀ * physicalChartParameterNorm y) :=
              mul_le_mul_of_nonneg_left hqPlusNorm (by positivity)
            _ = 4 * K * C₀ * s₀ * physicalChartParameterNorm y := by ring
        _ = (4 * K * C₀ * physicalChartParameterNorm y) * s₀ := by ring
    have hcenterSmall : 4 * K * C₀ * physicalChartParameterNorm y ≤ 1 / 2 := by
      have hden' : ε * (8 * K * C₀) ≤ 1 :=
        (le_div_iff₀ (by positivity : 0 < 8 * K * C₀)).mp hεinner'
      have hden : 8 * K * C₀ * ε ≤ 1 := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hden'
      have hmain : 4 * K * C₀ * ε ≤ 1 / 2 := by
        calc
          4 * K * C₀ * ε = (8 * K * C₀ * ε) / 2 := by ring
          _ ≤ 1 / 2 := div_le_div_of_nonneg_right hden (by norm_num)
      calc
        4 * K * C₀ * physicalChartParameterNorm y ≤ 4 * K * C₀ * ε :=
          mul_le_mul_of_nonneg_left hnormY (by positivity)
        _ ≤ 1 / 2 := hmain
    have hscaledAv : momentumNorm (Av.1 / s₀, Av.2 / s₀) ≤ 4 * K * rInner := by
      rw [momentumNorm_div Av s₀ hs₀]
      apply (div_le_iff₀ hs₀).2
      calc
        momentumNorm Av ≤ 4 * K * momentumNorm v := hAvNorm
        _ ≤ 4 * K * (rInner * s₀) := mul_le_mul_of_nonneg_left hv (by positivity)
        _ = (4 * K * rInner) * s₀ := by ring
    have hpertSmall : 4 * K * rInner ≤ 1 / 2 := by
      change 4 * K * (1 / (8 * (K + 1))) ≤ 1 / 2
      have hden : 0 < 8 * (K + 1) := by positivity
      have hrewrite : 4 * K * (1 / (8 * (K + 1))) =
          (4 * K) / (8 * (K + 1)) := by field_simp
      rw [hrewrite, div_le_iff₀ hden]
      calc
        4 * K ≤ 4 * (K + 1) := mul_le_mul_of_nonneg_left
          (by linarith [hK]) (by norm_num)
        _ = (1 / 2) * (8 * (K + 1)) := by ring
    have hscaledLin :
        ((dressedChartMatrixApply M (qPlus + v)).1 / s₀,
          (dressedChartMatrixApply M (qPlus + v)).2 / s₀) =
        (Aq.1 / s₀, Aq.2 / s₀) + (Av.1 / s₀, Av.2 / s₀) := by
      exact dressedChartMatrixApply_scaled_add M qPlus v s₀ (ne_of_gt hs₀)
    have hscaledSum : momentumNorm
        ((dressedChartMatrixApply M (qPlus + v)).1 / s₀,
          (dressedChartMatrixApply M (qPlus + v)).2 / s₀) ≤ 1 := by
      rw [hscaledLin]
      calc
        momentumNorm ((Aq.1 / s₀, Aq.2 / s₀) + (Av.1 / s₀, Av.2 / s₀)) ≤
            momentumNorm (Aq.1 / s₀, Aq.2 / s₀) +
              momentumNorm (Av.1 / s₀, Av.2 / s₀) := momentumNorm_add_le _ _
        _ ≤ 1 := by linarith [hscaledAq, hcenterSmall, hscaledAv, hpertSmall]
    have hPlus : dressedDispersionFamilyAdaptedCutoff B ⟨s₀, hs₀⟩ y
        (qPlus + v) = 1 := by
      change B.chi
        ((dressedChartMatrixApply M (qPlus + v)).1 / s₀,
          (dressedChartMatrixApply M (qPlus + v)).2 / s₀) = 1
      exact B.chi_one _ hscaledSum
    have hMinus : dressedDispersionFamilyMinusAdaptedCutoff B ⟨s₀, hs₀⟩ y
        (qMinus + v) = 1 := by
      rw [dressedDispersionFamily_minusCutoff_eq_plus, hqMinusNeg]
      have hEven := dressedDispersionFamily_plusCutoff_neg_eq B ⟨s₀, hs₀⟩ y
        (qPlus.1 - v.1, qPlus.2 - v.2)
      have hvNeg : momentumNorm (-v.1, -v.2) ≤ rInner * s₀ := by
        simpa [momentumNorm] using hv
      have hAnegNorm : momentumNorm (dressedChartMatrixApply M (-v.1, -v.2)) ≤
          4 * K * momentumNorm (-v.1, -v.2) :=
        dressedChartMatrixApply_norm_le M K (le_of_lt hK)
          (fun i j => (hentriesK i j).1) (-v.1, -v.2)
      have hscaledAneg :
          momentumNorm ((dressedChartMatrixApply M (-v.1, -v.2)).1 / s₀,
            (dressedChartMatrixApply M (-v.1, -v.2)).2 / s₀) ≤ 4 * K * rInner := by
        rw [momentumNorm_div _ s₀ hs₀]
        apply (div_le_iff₀ hs₀).2
        calc
          momentumNorm (dressedChartMatrixApply M (-v.1, -v.2)) ≤
              4 * K * momentumNorm (-v.1, -v.2) := hAnegNorm
          _ ≤ 4 * K * (rInner * s₀) := mul_le_mul_of_nonneg_left hvNeg (by positivity)
          _ = (4 * K * rInner) * s₀ := by ring
      have hscaledLinNeg :
          ((dressedChartMatrixApply M (qPlus + (-v.1, -v.2))).1 / s₀,
            (dressedChartMatrixApply M (qPlus + (-v.1, -v.2))).2 / s₀) =
          (Aq.1 / s₀, Aq.2 / s₀) +
            ((dressedChartMatrixApply M (-v.1, -v.2)).1 / s₀,
              (dressedChartMatrixApply M (-v.1, -v.2)).2 / s₀) := by
        exact dressedChartMatrixApply_scaled_add M qPlus (-v.1, -v.2) s₀
          (ne_of_gt hs₀)
      have hscaledSumNeg : momentumNorm
          ((dressedChartMatrixApply M (qPlus + (-v.1, -v.2))).1 / s₀,
            (dressedChartMatrixApply M (qPlus + (-v.1, -v.2))).2 / s₀) ≤ 1 := by
        rw [hscaledLinNeg]
        calc
          momentumNorm ((Aq.1 / s₀, Aq.2 / s₀) +
              ((dressedChartMatrixApply M (-v.1, -v.2)).1 / s₀,
                (dressedChartMatrixApply M (-v.1, -v.2)).2 / s₀)) ≤
            momentumNorm (Aq.1 / s₀, Aq.2 / s₀) +
              momentumNorm ((dressedChartMatrixApply M (-v.1, -v.2)).1 / s₀,
                (dressedChartMatrixApply M (-v.1, -v.2)).2 / s₀) := momentumNorm_add_le _ _
          _ ≤ 1 := by linarith [hscaledAq, hcenterSmall, hscaledAneg, hpertSmall]
      have hPlusNeg : dressedDispersionFamilyAdaptedCutoff B ⟨s₀, hs₀⟩ y
          (qPlus + (-v.1, -v.2)) = 1 := by
        change B.chi
          ((dressedChartMatrixApply M (qPlus + (-v.1, -v.2))).1 / s₀,
            (dressedChartMatrixApply M (qPlus + (-v.1, -v.2))).2 / s₀) = 1
        exact B.chi_one _ hscaledSumNeg
      have harg : -qPlus + v =
          (-(qPlus.1 - v.1), -(qPlus.2 - v.2)) := by
        ext <;> simp [Prod.fst_sub, Prod.snd_sub] <;> ring
      rw [harg, hEven]
      have hsumNeg : qPlus + (-v.1, -v.2) =
          (qPlus.1 - v.1, qPlus.2 - v.2) := by
        ext <;> simp [Prod.fst_sub, Prod.snd_sub] <;> ring
      rw [← hsumNeg]
      exact hPlusNeg
    exact ⟨hPlus, hMinus⟩

/-- Uniform chart control for the paired dressed-dispersion family.  The bounds hold for every
`|y| ≤ bStar * s₀` once both scales are sufficiently small.  The support conclusions place the
periodic plus and minus cutoff supports in fixed disjoint charts around the two bare zeros; the
inner conclusion gives a common neighborhood of each bare zero on which its adapted cutoff is
one (Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem dressedDispersionFamily_chartBounds
    (B : DressedDispersionFamilyChartData) :
    ∃ C K ρ rInner ε : ℝ,
      0 < C ∧ 0 < K ∧ 0 < ρ ∧ 0 < rInner ∧ 0 < ε ∧
      Disjoint (dressedDispersionFamilyFixedTorusChart B 0 ρ)
        (dressedDispersionFamilyFixedTorusChart B 1 ρ) ∧
      ∀ s₀ : ℝ, ∀ hs₀ : 0 < s₀, s₀ ≤ ε →
        ∀ bStar : ℝ, 0 < bStar → bStar ≤ ε →
          ∀ y : PhysicalChartParameter,
            physicalChartParameterNorm y ≤ bStar * s₀ →
              y ∈ physicalParameterChartDomain B.D (B.p 0) (B.simpleZero 0)
                  ⟨s₀, hs₀⟩ ∧
              ‖dressedDispersionFamilyChartPoint B ⟨s₀, hs₀⟩ y - B.p 0‖ ≤
                C * s₀ * physicalChartParameterNorm y ∧
              ‖dressedDispersionFamilyChartCoefficient B ⟨s₀, hs₀⟩ y -
                  bareGradientCoordinates B.D (B.p 0)‖ ≤
                C * physicalChartParameterNorm y ∧
              (dressedDispersionFamilyCoordinateMatrix B ⟨s₀, hs₀⟩ y).det ≠ 0 ∧
              dressedChartInverseMatrix
                  (dressedDispersionFamilyChartCoefficient B ⟨s₀, hs₀⟩ y) *
                dressedDispersionFamilyCoordinateMatrix B ⟨s₀, hs₀⟩ y = 1 ∧
              dressedDispersionFamilyCoordinateMatrix B ⟨s₀, hs₀⟩ y *
                dressedChartInverseMatrix
                  (dressedDispersionFamilyChartCoefficient B ⟨s₀, hs₀⟩ y) = 1 ∧
              (∀ i j : Fin 2,
                |dressedDispersionFamilyCoordinateMatrix B ⟨s₀, hs₀⟩ y i j| ≤ K ∧
                |dressedChartInverseMatrix
                    (dressedDispersionFamilyChartCoefficient B ⟨s₀, hs₀⟩ y) i j| ≤ K) ∧
              (∀ q : ℝ × ℝ,
                dressedDispersionFamilyAdaptedCutoff B ⟨s₀, hs₀⟩ y q ≠ 0 →
                  momentumNorm q ≤ K * s₀) ∧
              (∀ q : ℝ × ℝ,
                dressedDispersionFamilyMinusAdaptedCutoff B ⟨s₀, hs₀⟩ y q ≠ 0 →
                  momentumNorm q ≤ K * s₀) ∧
              (∀ q : ℝ × ℝ,
                dressedDispersionFamilyAdaptedCutoff B ⟨s₀, hs₀⟩ y q ≠ 0 →
                  Complex.equivRealProd
                      (dressedDispersionFamilyChartPoint B ⟨s₀, hs₀⟩ y) + q ∈
                    dressedDispersionFamilyFixedTorusChart B 0 ρ) ∧
              (∀ q : ℝ × ℝ,
                dressedDispersionFamilyMinusAdaptedCutoff B ⟨s₀, hs₀⟩ y q ≠ 0 →
                  Complex.equivRealProd
                      (-dressedDispersionFamilyChartPoint B ⟨s₀, hs₀⟩ y) + q ∈
                    dressedDispersionFamilyFixedTorusChart B 1 ρ) ∧
              (∀ v : ℝ × ℝ,
                momentumNorm v ≤ rInner * s₀ →
                  dressedDispersionFamilyAdaptedCutoff B ⟨s₀, hs₀⟩ y
                    (dressedDispersionFamilyPlusBareOffset B ⟨s₀, hs₀⟩ y + v) = 1 ∧
                  dressedDispersionFamilyMinusAdaptedCutoff B ⟨s₀, hs₀⟩ y
                    (dressedDispersionFamilyMinusBareOffset B ⟨s₀, hs₀⟩ y + v) = 1) := by
  obtain ⟨C₀, η₀, hC₀, hη₀, hEstimate⟩ :=
    dressedDispersionFamily_chartEstimate_twoZero B
  obtain ⟨εM, KM, hεM, hKM, hMatrix⟩ :=
    dressedDispersionFamily_movingMatrix_bounds B
  obtain ⟨εS, KS, hεS, hKS, hSupport⟩ :=
    dressedDispersionFamily_cutoff_support_bound B
  obtain ⟨δ, hδ, hseparation⟩ := B.separation
  obtain ⟨C, K, ρ, rInner, ε, -, -, -, -, h⟩ :=
    dressedDispersionFamily_chartBounds_of_constants B hC₀ hη₀ hEstimate hεM hKM hMatrix hεS hKS
      hSupport hδ hseparation
  exact ⟨C, K, ρ, rInner, ε, h⟩

end TiltedIsing.Impl.RG

/-!
## Paired chart estimate helper

Verbatim declaration: `dressedDispersionFamily_chartEstimate_twoZero` above.

- The source carrier has two zeros `p 0` and `p 1`, each a simple zero with invertible real
  differential: `simpleZero`.
- They are paired as `p⁻=-p⁺`: `minus_eq_neg_plus`.
- The zeros are separated on the momentum torus: `separation` gives one positive lower bound
  over every `2π` period translate.
- For every chart parameter with `|y|≤b⋆s₀`: the final universal quantifier and norm bound.
- `|p(y)-p⁰|≤Cs₀|y|`: the first estimate after the chart-domain clause.
- `|ell(y)-ell⁰|≤C|y|`: the final estimate.
- `C,η` are uniform over `s₀,b⋆,y`: they are selected before those quantifiers.

This helper proves the chart-position and chart-coefficient estimates. The public node declaration
`dressedDispersionFamily_chartBounds` above combines these with the uniform inverse, support,
disjointness, and inner cutoff conclusions.
-/

/-!
## `lem:dressed-dispersion-family#chart-bounds`

Verbatim Lean statement:

```lean
theorem dressedDispersionFamily_chartBounds
    (B : DressedDispersionFamilyChartData) :
    ∃ C K ρ rInner ε : ℝ,
      0 < C ∧ 0 < K ∧ 0 < ρ ∧ 0 < rInner ∧ 0 < ε ∧
      Disjoint (dressedDispersionFamilyFixedTorusChart B 0 ρ)
        (dressedDispersionFamilyFixedTorusChart B 1 ρ) ∧
      ∀ s₀ : ℝ, ∀ hs₀ : 0 < s₀, s₀ ≤ ε →
        ∀ bStar : ℝ, 0 < bStar → bStar ≤ ε →
          ∀ y : PhysicalChartParameter,
            physicalChartParameterNorm y ≤ bStar * s₀ →
              y ∈ physicalParameterChartDomain B.D (B.p 0) (B.simpleZero 0)
                  ⟨s₀, hs₀⟩ ∧
              ‖dressedDispersionFamilyChartPoint B ⟨s₀, hs₀⟩ y - B.p 0‖ ≤
                C * s₀ * physicalChartParameterNorm y ∧
              ‖dressedDispersionFamilyChartCoefficient B ⟨s₀, hs₀⟩ y -
                  bareGradientCoordinates B.D (B.p 0)‖ ≤
                C * physicalChartParameterNorm y ∧
              (dressedDispersionFamilyCoordinateMatrix B ⟨s₀, hs₀⟩ y).det ≠ 0 ∧
              dressedChartInverseMatrix
                  (dressedDispersionFamilyChartCoefficient B ⟨s₀, hs₀⟩ y) *
                dressedDispersionFamilyCoordinateMatrix B ⟨s₀, hs₀⟩ y = 1 ∧
              dressedDispersionFamilyCoordinateMatrix B ⟨s₀, hs₀⟩ y *
                dressedChartInverseMatrix
                  (dressedDispersionFamilyChartCoefficient B ⟨s₀, hs₀⟩ y) = 1 ∧
              (∀ i j : Fin 2,
                |dressedDispersionFamilyCoordinateMatrix B ⟨s₀, hs₀⟩ y i j| ≤ K ∧
                |dressedChartInverseMatrix
                    (dressedDispersionFamilyChartCoefficient B ⟨s₀, hs₀⟩ y) i j| ≤ K) ∧
              (∀ q : ℝ × ℝ,
                dressedDispersionFamilyAdaptedCutoff B ⟨s₀, hs₀⟩ y q ≠ 0 →
                  momentumNorm q ≤ K * s₀) ∧
              (∀ q : ℝ × ℝ,
                dressedDispersionFamilyMinusAdaptedCutoff B ⟨s₀, hs₀⟩ y q ≠ 0 →
                  momentumNorm q ≤ K * s₀) ∧
              (∀ q : ℝ × ℝ,
                dressedDispersionFamilyAdaptedCutoff B ⟨s₀, hs₀⟩ y q ≠ 0 →
                  Complex.equivRealProd
                      (dressedDispersionFamilyChartPoint B ⟨s₀, hs₀⟩ y) + q ∈
                    dressedDispersionFamilyFixedTorusChart B 0 ρ) ∧
              (∀ q : ℝ × ℝ,
                dressedDispersionFamilyMinusAdaptedCutoff B ⟨s₀, hs₀⟩ y q ≠ 0 →
                  Complex.equivRealProd
                      (-dressedDispersionFamilyChartPoint B ⟨s₀, hs₀⟩ y) + q ∈
                    dressedDispersionFamilyFixedTorusChart B 1 ρ) ∧
              (∀ v : ℝ × ℝ,
                momentumNorm v ≤ rInner * s₀ →
                  dressedDispersionFamilyAdaptedCutoff B ⟨s₀, hs₀⟩ y
                    (dressedDispersionFamilyPlusBareOffset B ⟨s₀, hs₀⟩ y + v) = 1 ∧
                  dressedDispersionFamilyMinusAdaptedCutoff B ⟨s₀, hs₀⟩ y
                    (dressedDispersionFamilyMinusBareOffset B ⟨s₀, hs₀⟩ y + v) = 1)
```

- The two simple zeros with invertible differentials, the pairing `p 1 = -p 0`, and their
  uniform torus separation are the carrier fields `simpleZero`, `minus_eq_neg_plus`, and
  `separation`; the simple-zero data supplies the local inverse used by the chart.
- The small-scale quantifiers and the restriction `|y| ≤ bStar * s₀` are the `s₀`, `bStar`,
  and `y` quantifiers before the concluding conjunction.
- The point and coefficient estimates are the first two quantitative clauses after the chart
  domain clause; their constant `C` is chosen before all scale and parameter quantifiers.
- Invertibility and the uniform bounds for `A_y` and `A_y⁻¹` are the determinant, two inverse
  identities, and entrywise `K` bounds.
- The fixed disjoint support charts are `Disjoint ...` and the two cutoff-support inclusion
  clauses, with charts centered at the two bare zeros modulo every `2π` period.
- The common inner region is the final universal `v` clause: both adapted cutoffs equal one on
  the radius-`rInner * s₀` neighborhoods of their bare-zero offsets.
- All constants `C`, `K`, `ρ`, `rInner`, and `ε` are selected before `s₀`, `bStar`, and `y`.
- Proof dependencies are the local-chart estimate and the explicit determinant/inverse
  and cutoff geometry arguments in this module; no new hypotheses are introduced.
-/

