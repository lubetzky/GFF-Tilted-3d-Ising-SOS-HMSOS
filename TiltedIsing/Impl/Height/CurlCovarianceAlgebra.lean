-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# Curl determines the homogeneous covariance

Formalization of Lemma 5.53 [`lem:curl-covariance-algebra`].
-/

@[expose] public section

namespace TiltedIsing.Impl

open Complex

abbrev CurlPlane := EuclideanSpace ℝ (Fin 2)
abbrev CurlMatrix := Matrix (Fin 2) (Fin 2) ℝ

/-- A complex linear form is real-invertible when it is a bijection of real vector spaces;
in dimension two this is equivalent to its real and imaginary coordinate forms being linearly
independent over `ℝ` (Lemma 5.53 [`lem:curl-covariance-algebra`]). -/
def RealInvertibleComplexForm (L : (Fin 2 → ℝ) →ₗ[ℝ] ℂ) : Prop :=
  Function.Bijective L

/-- The quadratic form `Q(p) = |L(p)|²` from Lemma 5.53 [`lem:curl-covariance-algebra`]. -/
noncomputable def curlCovarianceQ (L : (Fin 2 → ℝ) →ₗ[ℝ] ℂ) (p : CurlPlane) : ℝ :=
  ‖L ((EuclideanSpace.equiv (Fin 2) ℝ) p)‖ ^ 2

/-- The matrix-valued function in the source lemma, on its stated domain `p ≠ 0`;
the two complex terms are exactly `u uᵀ conj(L(p))/L(p)` and its conjugate
(Lemma 5.53 [`lem:curl-covariance-algebra`]). -/
noncomputable def curlCovarianceS₀
    (L : (Fin 2 → ℝ) →ₗ[ℝ] ℂ) (C : CurlMatrix) (u : Fin 2 → ℂ)
    (p : {p : CurlPlane // p ≠ 0}) : CurlMatrix :=
  C + Matrix.of fun i j =>
    (u i * u j * (star (L ((EuclideanSpace.equiv (Fin 2) ℝ) p.1)) /
        L ((EuclideanSpace.equiv (Fin 2) ℝ) p.1)) +
      star (u i) * star (u j) *
        (L ((EuclideanSpace.equiv (Fin 2) ℝ) p.1) /
          star (L ((EuclideanSpace.equiv (Fin 2) ℝ) p.1)))).re

/-- The matrix `a p pᵀ / Q(p)` in Lemma 5.53 [`lem:curl-covariance-algebra`]. -/
noncomputable def curlCovarianceTarget (L : (Fin 2 → ℝ) →ₗ[ℝ] ℂ)
    (a : ℝ) (p : CurlPlane) : CurlMatrix :=
  Matrix.of fun i j => a * p i * p j / curlCovarianceQ L p

/-- The real quadratic numerator obtained by multiplying one entry of the source covariance by
`Q`; its quadratic nature is used in the proof of `lem:curl-covariance-algebra`. -/
noncomputable def curlCovarianceNumeratorEntry
    (L : (Fin 2 → ℝ) →ₗ[ℝ] ℂ) (C : CurlMatrix) (u : Fin 2 → ℂ)
    (i j : Fin 2) (p : CurlPlane) : ℝ :=
  let z := L ((EuclideanSpace.equiv (Fin 2) ℝ) p)
  let w := u i * u j
  C i j * (z.re ^ 2 + z.im ^ 2) +
    2 * (w.re * (z.re ^ 2 - z.im ^ 2) + 2 * w.im * z.re * z.im)

/-- The real and imaginary coordinate forms of `L`, viewed on Euclidean coordinates. -/
noncomputable def curlCovarianceLRe (L : (Fin 2 → ℝ) →ₗ[ℝ] ℂ) :
    CurlPlane →ₗ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.comp L |>.comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toLinearMap

noncomputable def curlCovarianceLIm (L : (Fin 2 → ℝ) →ₗ[ℝ] ℂ) :
    CurlPlane →ₗ[ℝ] ℝ :=
  Complex.imCLM.toLinearMap.comp L |>.comp
    (EuclideanSpace.equiv (Fin 2) ℝ).toLinearMap

/-- A homogeneous quadratic expression in two linear coordinates is a quadratic polynomial in
the two plane coordinates. -/
private theorem linearQuadratic_expansion (f g : CurlPlane →ₗ[ℝ] ℝ)
    (A B D : ℝ) : ∃ a b c : ℝ, ∀ p,
      A * (f p) ^ 2 + B * f p * g p + D * (g p) ^ 2 =
        a * (p 0) ^ 2 + b * p 0 * p 1 + c * (p 1) ^ 2 := by
  let e₀ : CurlPlane := WithLp.toLp 2 ![1, 0]
  let e₁ : CurlPlane := WithLp.toLp 2 ![0, 1]
  let F : CurlPlane → ℝ := fun p =>
    A * (f p) ^ 2 + B * f p * g p + D * (g p) ^ 2
  refine ⟨F e₀, F (e₀ + e₁) - F e₀ - F e₁, F e₁, ?_⟩
  intro p
  have hp : p = p 0 • e₀ + p 1 • e₁ := by
    ext i
    fin_cases i <;> simp [e₀, e₁]
  have hfp : f p = p 0 * f e₀ + p 1 * f e₁ := by
    calc
      f p = f (p 0 • e₀ + p 1 • e₁) := congrArg f hp
      _ = p 0 * f e₀ + p 1 * f e₁ := by simp [smul_eq_mul]
  have hgp : g p = p 0 * g e₀ + p 1 * g e₁ := by
    calc
      g p = g (p 0 • e₀ + p 1 • e₁) := congrArg g hp
      _ = p 0 * g e₀ + p 1 * g e₁ := by simp [smul_eq_mul]
  rw [hfp, hgp]
  dsimp [F]
  simp only [map_add]
  ring

private theorem curlCovarianceNumeratorEntry_quadratic
    (L : (Fin 2 → ℝ) →ₗ[ℝ] ℂ) (C : CurlMatrix) (u : Fin 2 → ℂ)
    (i j : Fin 2) : ∃ a b c : ℝ, ∀ p : CurlPlane,
      curlCovarianceNumeratorEntry L C u i j p =
        a * (p 0) ^ 2 + b * p 0 * p 1 + c * (p 1) ^ 2 := by
  let f := curlCovarianceLRe L
  let g := curlCovarianceLIm L
  let w := u i * u j
  have h := linearQuadratic_expansion f g
    (C i j + 2 * w.re) (4 * w.im) (C i j - 2 * w.re)
  obtain ⟨a, b, c, h⟩ := h
  refine ⟨a, b, c, ?_⟩
  intro p
  have hz : (L ((EuclideanSpace.equiv (Fin 2) ℝ) p)).re = f p := rfl
  have hi : (L ((EuclideanSpace.equiv (Fin 2) ℝ) p)).im = g p := rfl
  have hnum : curlCovarianceNumeratorEntry L C u i j p =
      (C i j + 2 * w.re) * (f p) ^ 2 +
        4 * w.im * f p * g p + (C i j - 2 * w.re) * (g p) ^ 2 := by
    simp [curlCovarianceNumeratorEntry, f, g, w, hz, hi]
    ring
  rw [hnum, h p]

private theorem curlCovarianceL_ne_zero
    (L : (Fin 2 → ℝ) →ₗ[ℝ] ℂ) (hL : RealInvertibleComplexForm L)
    {p : CurlPlane} (hp : p ≠ 0) :
    L ((EuclideanSpace.equiv (Fin 2) ℝ) p) ≠ 0 := by
  intro hz
  apply hp
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  exact hL.1 (by simp [hz])

private theorem curlCovarianceQ_pos
    (L : (Fin 2 → ℝ) →ₗ[ℝ] ℂ) (hL : RealInvertibleComplexForm L)
    {p : CurlPlane} (hp : p ≠ 0) : 0 < curlCovarianceQ L p := by
  unfold curlCovarianceQ
  exact pow_pos (norm_pos_iff.mpr (curlCovarianceL_ne_zero L hL hp)) 2

private theorem curlCovarianceS₀_mul_Q
    (L : (Fin 2 → ℝ) →ₗ[ℝ] ℂ) (C : CurlMatrix) (u : Fin 2 → ℂ)
    (hL : RealInvertibleComplexForm L) {p : CurlPlane} (hp : p ≠ 0)
    (i j : Fin 2) :
    curlCovarianceQ L p * curlCovarianceS₀ L C u ⟨p, hp⟩ i j =
      curlCovarianceNumeratorEntry L C u i j p := by
  let z := L ((EuclideanSpace.equiv (Fin 2) ℝ) p)
  let w := u i * u j
  let q := curlCovarianceQ L p
  have hz : z ≠ 0 := curlCovarianceL_ne_zero L hL hp
  have hq : (q : ℂ) = star z * z := by
    dsimp [q, curlCovarianceQ, z]
    simpa only [Complex.star_def, Complex.ofReal_pow] using
      (Complex.conj_mul' (L ((EuclideanSpace.equiv (Fin 2) ℝ) p))).symm
  have hqne : q ≠ 0 := (curlCovarianceQ_pos L hL hp).ne'
  have hfirst : star z / z = star z ^ 2 / (q : ℂ) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, hq]
    field_simp [hz]
  have hsecond : z / star z = z ^ 2 / (q : ℂ) := by
    have hsz : star z ≠ 0 := star_ne_zero.mpr hz
    rw [div_eq_mul_inv, div_eq_mul_inv, hq]
    field_simp [hz, hsz]
  have hcorrection :
      q * (w * (star z / z) + star w * (z / star z)).re =
        2 * (w.re * (z.re ^ 2 - z.im ^ 2) + 2 * w.im * z.re * z.im) := by
    rw [hfirst, hsecond, ← mul_div_assoc, ← mul_div_assoc,
      Complex.add_re, Complex.div_ofReal_re, Complex.div_ofReal_re]
    have hreal :
        (w * star z ^ 2).re + (star w * z ^ 2).re =
          2 * (w.re * (z.re ^ 2 - z.im ^ 2) + 2 * w.im * z.re * z.im) := by
      simp [pow_two, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring
    rw [← add_div, hreal]
    field_simp [hqne]
  have hqform : q = z.re ^ 2 + z.im ^ 2 := by
    dsimp [q, curlCovarianceQ, z]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  simp only [curlCovarianceS₀, Matrix.add_apply, Matrix.of_apply]
  change q * (C i j +
    (u i * u j * (star z / z) + star (u i) * star (u j) * (z / star z)).re) = _
  rw [show u i * u j = w by rfl,
    show star (u i) * star (u j) = star w by simp [w]]
  calc
    q * (C i j + (w * (star z / z) + star w * (z / star z)).re) =
        C i j * q + q * (w * (star z / z) + star w * (z / star z)).re := by ring
    _ = C i j * q +
        2 * (w.re * (z.re ^ 2 - z.im ^ 2) + 2 * w.im * z.re * z.im) := by
      rw [hcorrection]
    _ = curlCovarianceNumeratorEntry L C u i j p := by
      simp [curlCovarianceNumeratorEntry, z, w, hqform]

private theorem curlQuadraticEntries_of_curl
    (a₁₁ b₁₁ c₁₁ a₁₂ b₁₂ c₁₂ a₂₂ b₂₂ c₂₂ : ℝ)
    (h₁ : ∀ p : CurlPlane,
      p 1 * (a₁₁ * (p 0) ^ 2 + b₁₁ * p 0 * p 1 + c₁₁ * (p 1) ^ 2) =
        p 0 * (a₁₂ * (p 0) ^ 2 + b₁₂ * p 0 * p 1 + c₁₂ * (p 1) ^ 2))
    (h₂ : ∀ p : CurlPlane,
      p 1 * (a₁₂ * (p 0) ^ 2 + b₁₂ * p 0 * p 1 + c₁₂ * (p 1) ^ 2) =
        p 0 * (a₂₂ * (p 0) ^ 2 + b₂₂ * p 0 * p 1 + c₂₂ * (p 1) ^ 2)) :
    ∃ a : ℝ, a₁₁ = a ∧ b₁₁ = 0 ∧ c₁₁ = 0 ∧ a₁₂ = 0 ∧ b₁₂ = a ∧
      c₁₂ = 0 ∧ a₂₂ = 0 ∧ b₂₂ = 0 ∧ c₂₂ = a := by
  have h₁₀ := h₁ (WithLp.toLp 2 ![1, 0])
  have h₁₁ := h₁ (WithLp.toLp 2 ![1, 1])
  have h₁m := h₁ (WithLp.toLp 2 ![1, -1])
  have h₁₂ := h₁ (WithLp.toLp 2 ![1, 2])
  have h₂₀ := h₂ (WithLp.toLp 2 ![1, 0])
  have h₂₁ := h₂ (WithLp.toLp 2 ![1, 1])
  have h₂m := h₂ (WithLp.toLp 2 ![1, -1])
  have h₂₂ := h₂ (WithLp.toLp 2 ![1, 2])
  norm_num at h₁₀ h₁₁ h₁m h₁₂ h₂₀ h₂₁ h₂m h₂₂
  have ha₁₂ : a₁₂ = 0 := by nlinarith [h₁₀]
  have ha₂₂ : a₂₂ = 0 := by nlinarith [h₂₀]
  have hc₁₁ : c₁₁ = 0 := by nlinarith [h₁₀, h₁₁, h₁m, h₁₂]
  have hc₁₂ : c₁₂ = 0 := by nlinarith [h₂₀, h₂₁, h₂m, h₂₂, ha₁₂]
  have hb₁₂ : b₁₂ = a₁₁ := by
    nlinarith [h₁₀, h₁₁, h₁m, hc₁₁]
  have hb₁₁ : b₁₁ = 0 := by
    nlinarith [h₁₀, h₁₁, h₁m, h₂₀, h₂₁, h₂m, h₂₂, hc₁₂, hb₁₂]
  have hb₂₂ : b₂₂ = 0 := by nlinarith [h₂₀, h₂₁, h₂m, h₂₂, hc₁₂]
  have hc₂₂ : c₂₂ = a₁₁ := by
    nlinarith [h₂₀, h₂₁, h₂m, h₂₂, ha₁₂, ha₂₂, hb₁₂, hc₁₂]
  exact ⟨a₁₁, rfl, hb₁₁, hc₁₁, ha₁₂, hb₁₂, hc₁₂, ha₂₂, hb₂₂, hc₂₂⟩

private theorem curlFourier_nonzero (w : ℂ) (hw : w ≠ 0) (c : ℝ)
    (h₁ : c + (w + star w).re = 0)
    (hneg : c + (-w - star w).re = 0)
    (hᵢ : c + (w * (-Complex.I) + star w * Complex.I).re = 0) : False := by
  have hreal₁ : c + 2 * w.re = 0 := by
    have hreal₁' : c + (w.re + w.re) = 0 := by
      simpa [Complex.add_re, Complex.conj_re] using h₁
    nlinarith [hreal₁']
  have hreal₂ : c - 2 * w.re = 0 := by
    have hreal₂' : c + (-w.re - w.re) = 0 := by
      simpa [Complex.add_re, Complex.neg_re, Complex.sub_re, Complex.conj_re] using hneg
    nlinarith [hreal₂']
  have hr : w.re = 0 := by linarith [hreal₁, hreal₂]
  have hc : c = 0 := by linarith [hreal₁, hreal₂]
  have hi : w.im = 0 := by
    have hᵢ'' : c + (w.im + w.im) = 0 := by
      simpa [Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] using hᵢ
    nlinarith [hᵢ'', hc]
  apply hw
  apply Complex.ext
  · exact hr
  · exact hi

/-- Curl determines the homogeneous covariance (Lemma 5.53 [`lem:curl-covariance-algebra`]).
The real-invertibility hypothesis means that the real and imaginary parts of `L` are linearly
independent; it is represented by bijectivity of the corresponding real-linear map. -/
theorem curlCovarianceAlgebra
    (L : (Fin 2 → ℝ) →ₗ[ℝ] ℂ) (hL : RealInvertibleComplexForm L)
    (C : CurlMatrix) (hC : Matrix.transpose C = C) (u : Fin 2 → ℂ) (hu : u ≠ 0)
    (hPSD : ∀ (p : CurlPlane) (hp : p ≠ 0),
      (curlCovarianceS₀ L C u ⟨p, hp⟩).PosSemidef)
    (hcurl : ∀ (p : CurlPlane) (hp : p ≠ 0) (j : Fin 2),
      p 1 * curlCovarianceS₀ L C u ⟨p, hp⟩ 0 j =
        p 0 * curlCovarianceS₀ L C u ⟨p, hp⟩ 1 j) :
    ∃ aStar : ℝ, 0 < aStar ∧ ∀ (p : CurlPlane) (hp : p ≠ 0),
      curlCovarianceS₀ L C u ⟨p, hp⟩ = curlCovarianceTarget L aStar p := by
  have hCij : ∀ i j : Fin 2, C i j = C j i := by
    intro i j
    have h := congrFun (congrFun hC i) j
    simpa [Matrix.transpose_apply] using h.symm
  have hSsym : ∀ (p : {p : CurlPlane // p ≠ 0}) (i j : Fin 2),
      curlCovarianceS₀ L C u p i j = curlCovarianceS₀ L C u p j i := by
    intro p i j
    simp only [curlCovarianceS₀, Matrix.add_apply, Matrix.of_apply]
    rw [hCij i j]
    simp [mul_comm]
  have hNsym : ∀ (p : CurlPlane) (i j : Fin 2),
      curlCovarianceNumeratorEntry L C u i j p =
        curlCovarianceNumeratorEntry L C u j i p := by
    intro p i j
    simp [curlCovarianceNumeratorEntry, hCij, mul_comm]
  obtain ⟨a₀₀, b₀₀, c₀₀, h₀₀⟩ :=
    curlCovarianceNumeratorEntry_quadratic L C u 0 0
  obtain ⟨a₀₁, b₀₁, c₀₁, h₀₁⟩ :=
    curlCovarianceNumeratorEntry_quadratic L C u 0 1
  obtain ⟨a₁₁, b₁₁, c₁₁, h₁₁⟩ :=
    curlCovarianceNumeratorEntry_quadratic L C u 1 1
  have hNcurl₀₁ : ∀ (p : CurlPlane),
      p 1 * curlCovarianceNumeratorEntry L C u 0 0 p =
        p 0 * curlCovarianceNumeratorEntry L C u 0 1 p := by
    intro p
    by_cases hp : p = 0
    · subst p
      simp [curlCovarianceNumeratorEntry]
    · have hcurl₀ := hcurl p hp 0
      have hsym := hSsym ⟨p, hp⟩ 0 1
      have hc : p 1 * curlCovarianceS₀ L C u ⟨p, hp⟩ 0 0 =
          p 0 * curlCovarianceS₀ L C u ⟨p, hp⟩ 0 1 := by
        calc
          p 1 * curlCovarianceS₀ L C u ⟨p, hp⟩ 0 0 =
              p 0 * curlCovarianceS₀ L C u ⟨p, hp⟩ 1 0 := hcurl₀
          _ = p 0 * curlCovarianceS₀ L C u ⟨p, hp⟩ 0 1 := by rw [hsym.symm]
      have hmul :
          p 1 * (curlCovarianceQ L p * curlCovarianceS₀ L C u ⟨p, hp⟩ 0 0) =
            p 0 * (curlCovarianceQ L p * curlCovarianceS₀ L C u ⟨p, hp⟩ 0 1) := by
        calc
          _ = curlCovarianceQ L p *
              (p 1 * curlCovarianceS₀ L C u ⟨p, hp⟩ 0 0) := by ring
          _ = curlCovarianceQ L p *
              (p 0 * curlCovarianceS₀ L C u ⟨p, hp⟩ 0 1) := by rw [hc]
          _ = _ := by ring
      rw [curlCovarianceS₀_mul_Q L C u hL hp 0 0,
        curlCovarianceS₀_mul_Q L C u hL hp 0 1] at hmul
      exact hmul
  have hNcurl₁₁ : ∀ (p : CurlPlane),
      p 1 * curlCovarianceNumeratorEntry L C u 0 1 p =
        p 0 * curlCovarianceNumeratorEntry L C u 1 1 p := by
    intro p
    by_cases hp : p = 0
    · subst p
      simp [curlCovarianceNumeratorEntry]
    · have hc := hcurl p hp 1
      have hmul :
          p 1 * (curlCovarianceQ L p * curlCovarianceS₀ L C u ⟨p, hp⟩ 0 1) =
            p 0 * (curlCovarianceQ L p * curlCovarianceS₀ L C u ⟨p, hp⟩ 1 1) := by
        calc
          _ = curlCovarianceQ L p *
              (p 1 * curlCovarianceS₀ L C u ⟨p, hp⟩ 0 1) := by ring
          _ = curlCovarianceQ L p *
              (p 0 * curlCovarianceS₀ L C u ⟨p, hp⟩ 1 1) := by rw [hc]
          _ = _ := by ring
      rw [curlCovarianceS₀_mul_Q L C u hL hp 0 1,
        curlCovarianceS₀_mul_Q L C u hL hp 1 1] at hmul
      exact hmul
  have hpoly₀₁ : ∀ p : CurlPlane,
      p 1 * (a₀₀ * (p 0) ^ 2 + b₀₀ * p 0 * p 1 + c₀₀ * (p 1) ^ 2) =
        p 0 * (a₀₁ * (p 0) ^ 2 + b₀₁ * p 0 * p 1 + c₀₁ * (p 1) ^ 2) := by
    intro p
    calc
      _ = p 1 * curlCovarianceNumeratorEntry L C u 0 0 p := by rw [h₀₀ p]
      _ = p 0 * curlCovarianceNumeratorEntry L C u 0 1 p := hNcurl₀₁ p
      _ = _ := by rw [h₀₁ p]
  have hpoly₁₁ : ∀ p : CurlPlane,
      p 1 * (a₀₁ * (p 0) ^ 2 + b₀₁ * p 0 * p 1 + c₀₁ * (p 1) ^ 2) =
        p 0 * (a₁₁ * (p 0) ^ 2 + b₁₁ * p 0 * p 1 + c₁₁ * (p 1) ^ 2) := by
    intro p
    calc
      _ = p 1 * curlCovarianceNumeratorEntry L C u 0 1 p := by rw [h₀₁ p]
      _ = p 0 * curlCovarianceNumeratorEntry L C u 1 1 p := hNcurl₁₁ p
      _ = _ := by rw [h₁₁ p]
  obtain ⟨a, ha₀₀, hb₀₀, hc₀₀, ha₀₁, hb₀₁, hc₀₁,
    ha₁₁, hb₁₁, hc₁₁⟩ :=
      curlQuadraticEntries_of_curl a₀₀ b₀₀ c₀₀ a₀₁ b₀₁ c₀₁ a₁₁ b₁₁ c₁₁
        hpoly₀₁ hpoly₁₁
  have hNentry : ∀ (p : CurlPlane) (i j : Fin 2),
      curlCovarianceNumeratorEntry L C u i j p = a * p i * p j := by
    intro p i j
    fin_cases i <;> fin_cases j
    · change curlCovarianceNumeratorEntry L C u 0 0 p = a * p 0 * p 0
      rw [h₀₀ p, ha₀₀, hb₀₀, hc₀₀]
      ring
    · change curlCovarianceNumeratorEntry L C u 0 1 p = a * p 0 * p 1
      rw [h₀₁ p, ha₀₁, hb₀₁, hc₀₁]
      ring
    · change curlCovarianceNumeratorEntry L C u 1 0 p = a * p 1 * p 0
      rw [hNsym p 1 0, h₀₁ p, ha₀₁, hb₀₁, hc₀₁]
      ring
    · change curlCovarianceNumeratorEntry L C u 1 1 p = a * p 1 * p 1
      rw [h₁₁ p, ha₁₁, hb₁₁, hc₁₁]
      ring
  have hshape : ∀ (p : CurlPlane) (hp : p ≠ 0),
      curlCovarianceS₀ L C u ⟨p, hp⟩ = curlCovarianceTarget L a p := by
    intro p hp
    ext i j
    have hqpos := curlCovarianceQ_pos L hL hp
    have hqne := hqpos.ne'
    have hmul := curlCovarianceS₀_mul_Q L C u hL hp i j
    calc
      curlCovarianceS₀ L C u ⟨p, hp⟩ i j =
          (curlCovarianceQ L p * curlCovarianceS₀ L C u ⟨p, hp⟩ i j) /
            curlCovarianceQ L p := by field_simp [hqne]
      _ = curlCovarianceNumeratorEntry L C u i j p / curlCovarianceQ L p := by
        rw [hmul]
      _ = a * p i * p j / curlCovarianceQ L p := by rw [hNentry p i j]
  let e₀ : CurlPlane := WithLp.toLp 2 ![1, 0]
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun p : CurlPlane => p 0) h
    simp [e₀] at h0
  have hdiag : 0 ≤ curlCovarianceS₀ L C u ⟨e₀, he₀⟩ 0 0 :=
    (hPSD e₀ he₀).diag_nonneg
  have hdiagEq := congrArg (fun M : CurlMatrix => M 0 0) (hshape e₀ he₀)
  rw [hdiagEq] at hdiag
  have hdiag' : 0 ≤ a / curlCovarianceQ L e₀ := by
    simpa [curlCovarianceTarget, e₀] using hdiag
  have ha_nonneg : 0 ≤ a := by
    have hqpos := curlCovarianceQ_pos L hL he₀
    have hmul := mul_nonneg hdiag' hqpos.le
    rw [div_mul_cancel₀ a hqpos.ne'] at hmul
    exact hmul
  have ha_pos : 0 < a := by
    by_contra hnot
    have ha_zero : a = 0 := le_antisymm (le_of_not_gt hnot) ha_nonneg
    obtain ⟨i, hui⟩ : ∃ i : Fin 2, u i ≠ 0 := by
      by_contra h
      push Not at h
      apply hu
      funext i
      exact h i
    let w := u i * u i
    have hw : w ≠ 0 := mul_ne_zero hui hui
    have hphase : ∀ (z : ℂ), z ≠ 0 →
        C i i + (w * (star z / z) + star w * (z / star z)).re = 0 := by
      intro z hz
      obtain ⟨x, hx⟩ := hL.2 z
      let p : CurlPlane := (EuclideanSpace.equiv (Fin 2) ℝ).symm x
      have hcoord : (EuclideanSpace.equiv (Fin 2) ℝ) p = x :=
        (EuclideanSpace.equiv (Fin 2) ℝ).apply_symm_apply x
      have hLp : L ((EuclideanSpace.equiv (Fin 2) ℝ) p) = z := by
        rw [hcoord]
        exact hx
      have hp : p ≠ 0 := by
        intro hp0
        apply hz
        rw [← hLp, hp0]
        simp
      have hzero : curlCovarianceS₀ L C u ⟨p, hp⟩ i i = 0 := by
        have h := congrArg (fun M : CurlMatrix => M i i) (hshape p hp)
        simpa [curlCovarianceTarget, ha_zero] using h
      simpa [curlCovarianceS₀, Matrix.add_apply, Matrix.of_apply, hLp,
        w, star_mul] using hzero
    have hone : C i i + (w + star w).re = 0 := by
      simpa using hphase 1 (by norm_num)
    have hminus' : C i i + (-w.re + -w.re) = 0 := by
      simpa [Complex.I_mul_I, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im] using hphase Complex.I Complex.I_ne_zero
    have hminus : C i i + (-w - star w).re = 0 := by
      simp only [Complex.sub_re, Complex.neg_re]
      have hs : (star w).re = w.re := by simp
      rw [hs]
      nlinarith [hminus']
    have hstar : star (1 + Complex.I : ℂ) = 1 - Complex.I := by
      rw [sub_eq_add_neg]
      simp
    have hratio₁ : star (1 + Complex.I : ℂ) / (1 + Complex.I) = -Complex.I := by
      rw [hstar]
      have hz : (1 + Complex.I : ℂ) ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        norm_num at this
      apply (div_eq_iff hz).2
      calc
        1 - Complex.I = -Complex.I + (-Complex.I * Complex.I) := by
          simp [Complex.I_mul_I, sub_eq_add_neg]
          ring
        _ = -Complex.I * (1 + Complex.I) := by ring
    have hratio₂ : (1 + Complex.I : ℂ) / star (1 + Complex.I) = Complex.I := by
      rw [hstar]
      have hz : (1 - Complex.I : ℂ) ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        norm_num at this
      apply (div_eq_iff hz).2
      calc
        1 + Complex.I = Complex.I + -(Complex.I * Complex.I) := by
          simp [Complex.I_mul_I]
          ring
        _ = Complex.I * (1 - Complex.I) := by ring
    have hthird : C i i + (w * (-Complex.I) + star w * Complex.I).re = 0 := by
      have hz : (1 + Complex.I : ℂ) ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        norm_num at this
      have h := hphase (1 + Complex.I) hz
      rw [hratio₁, hratio₂] at h
      exact h
    exact curlFourier_nonzero w hw (C i i) hone hminus hthird
  exact ⟨a, ha_pos, hshape⟩

end TiltedIsing.Impl

end
