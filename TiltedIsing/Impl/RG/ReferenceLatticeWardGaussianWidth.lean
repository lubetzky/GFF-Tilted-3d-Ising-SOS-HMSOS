-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardGaussianScalarBound
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardGaussian
import TiltedIsing.Impl.RG.ReferenceLatticeArbitraryTraceDilation
import TiltedIsing.Impl.RG.ReferenceLatticeGaussianSample
import Mathlib.Tactic

/-! # Gaussian covariance at the width transported by the adapted dimer chart -/

public section

namespace TiltedIsing.Impl.RG

/-- The shifted Gaussian multiplier of width `ρ` in the rescaled adapted chart. -/
@[expose] noncomputable def referenceLatticeWardGaussianWidthWeight
    (ρ : ℝ) (a p : ℝ × ℝ) : ℝ :=
  Real.exp (-(a.1 * p.1 + a.2 * p.2) - ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2) / 4)

@[simp] theorem referenceLatticeWardGaussianWidthWeight_one (a p : ℝ × ℝ) :
    referenceLatticeWardGaussianWidthWeight 1 a p = referenceLatticeWardGaussianWeight a p := by
  simp [referenceLatticeWardGaussianWidthWeight, referenceLatticeWardGaussianWeight]

/-- The potential of a Ward parameter record has width `ρ` in the current chart. -/
@[expose] def ReferenceLatticeWardHasGaussianWidth (P : GMT20WardTorusParameters) (ρ : ℝ) : Prop :=
  ∀ p : ℝ × ℝ, P.adaptedPotentialFourier p = (referenceLatticeWardGaussianWidthWeight ρ 0 p : ℂ)

theorem referenceLatticeWardHasGaussianWidth_one (P : GMT20WardTorusParameters)
    (hP : P.adaptedPotential = gmt20GaussianPotential) :
    ReferenceLatticeWardHasGaussianWidth P 1 := by
  intro p
  rw [referenceLatticeWardGaussianWidthWeight_one, P.adaptedPotentialFourier_of_gaussian hP]
  simp only [referenceLatticeWardGaussianWeight, Prod.fst_zero, Prod.snd_zero, zero_mul,
    add_zero, neg_zero, zero_sub, neg_div]

theorem ReferenceLatticeWardHasGaussianWidth.even {P : GMT20WardTorusParameters} {ρ : ℝ}
    (hP : ReferenceLatticeWardHasGaussianWidth P ρ) (p : ℝ × ℝ) :
    P.adaptedPotentialFourier (-p) = P.adaptedPotentialFourier p := by
  rw [hP, hP]
  simp [referenceLatticeWardGaussianWidthWeight]

theorem ReferenceLatticeWardHasGaussianWidth.norm_le_one {P : GMT20WardTorusParameters}
    {ρ : ℝ} (hP : ReferenceLatticeWardHasGaussianWidth P ρ) (p : ℝ × ℝ) :
    ‖P.adaptedPotentialFourier p‖ ≤ 1 := by
  rw [hP, Complex.norm_real]
  unfold referenceLatticeWardGaussianWidthWeight
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, neg_zero, zero_sub]
  have h : 0 ≤ ρ ^ 2 * (p.1 ^ 2 + p.2 ^ 2) / 4 := by positivity
  linarith

/-- The width-dependent weight at zero shift is summable on a fixed invertible grid. -/
theorem ReferenceLatticeWardHasGaussianWidth.summable {P : GMT20WardTorusParameters} {ρ : ℝ}
    (hP : ReferenceLatticeWardHasGaussianWidth P ρ) (hρ : 0 < ρ)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    Summable (fun p => ‖P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)‖) := by
  have hc : (ρ⁻¹ • B).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hρ.ne')) hB
  refine (referenceLatticeGaussianSample_summable _ hc).congr fun p => ?_
  congr 1
  rw [referenceLatticeGaussianSample, hP, referenceLatticeWardGaussianWidthWeight,
    referenceLatticePeriodicMomentum_dilate B hB _ (inv_pos.mpr hρ), inv_inv]
  simp only [Prod.smul_def, smul_eq_mul]
  rw [momentumNorm_scale _ _ hρ]
  congr 2
  simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero, neg_zero, zero_sub]
  rw [mul_pow, show momentumNorm (referenceLatticePeriodicMomentum B p) ^ 2 =
    (referenceLatticePeriodicMomentum B p).1 ^ 2 + (referenceLatticePeriodicMomentum B p).2 ^ 2
    from Real.sq_sqrt (by positivity)]
  ring

/-- A common Sobolev envelope for every width above a positive lower bound and every
physical shift of length at most one. -/
theorem referenceLatticeWardGaussianWidthSobolev_le
    (B : Matrix (Fin 2) (Fin 2) ℝ) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : δ ≤ ρ)
    (a : ℝ × ℝ) (ha : a.1 ^ 2 + a.2 ^ 2 ≤ 1) (p : ℤ × ℤ) :
    referenceLatticeWardSobolevWeight B p *
        referenceLatticeWardGaussianWidthWeight ρ a (referenceLatticePeriodicMomentum B p) ≤
      (max 1 (32 / δ ^ 2)) ^ 2 * Real.exp (2 / δ ^ 2) *
        Real.exp (-(δ ^ 2 * momentumNorm (referenceLatticePeriodicMomentum B p) ^ 2) / 16) := by
  let q := referenceLatticePeriodicMomentum B p
  let r := momentumNorm q ^ 2
  let L := max (1 : ℝ) (32 / δ ^ 2)
  have hr : r = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := sq_nonneg _
  have hδ₂ : 0 < δ ^ 2 := by positivity
  have hρ₂ : δ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hδ.le hρ _
  have hYoung (x y : ℝ) : -y * x ≤ δ ^ 2 * x ^ 2 / 8 + 2 / δ ^ 2 * y ^ 2 := by
    have hs := sq_nonneg (δ ^ 2 * x + 4 * y)
    have hb : -y * x - δ ^ 2 * x ^ 2 / 8 ≤ (2 * y ^ 2) / δ ^ 2 :=
      (le_div_iff₀ hδ₂).2 (by nlinarith only [hs])
    simp only [div_eq_mul_inv] at hb ⊢
    nlinarith only [hb]
  have hs : -(a.1 * q.1 + a.2 * q.2) - ρ ^ 2 * (q.1 ^ 2 + q.2 ^ 2) / 4 ≤
      2 / δ ^ 2 - δ ^ 2 * r / 8 := by
    have hs₁ := hYoung q.1 a.1
    have hs₂ := hYoung q.2 a.2
    have hs₃ := mul_le_mul_of_nonneg_left ha (show 0 ≤ 2 / δ ^ 2 by positivity)
    have hs₄ := mul_le_mul_of_nonneg_right hρ₂ hr0
    rw [hr] at hs₄ ⊢
    nlinarith only [hs₁, hs₂, hs₃, hs₄]
  have hL : 1 ≤ L := le_max_left _ _
  have hL' : 32 ≤ L * δ ^ 2 := (div_le_iff₀ hδ₂).mp (le_max_right _ _)
  have hp : 1 + r ≤ L * Real.exp (δ ^ 2 * r / 32) := by
    have hL₀ : 0 ≤ L := by linarith
    have hp₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (δ ^ 2 * r / 32)) hL₀
    have hp₂ := mul_le_mul_of_nonneg_right hL' hr0
    nlinarith only [hL, hp₁, hp₂]
  change (1 + r) ^ 2 * Real.exp (-(a.1 * q.1 + a.2 * q.2) -
    ρ ^ 2 * (q.1 ^ 2 + q.2 ^ 2) / 4) ≤ _
  calc
    _ ≤ (L * Real.exp (δ ^ 2 * r / 32)) ^ 2 * Real.exp (2 / δ ^ 2 - δ ^ 2 * r / 8) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hp 2) (Real.exp_le_exp.mpr hs)
        (Real.exp_pos _).le (sq_nonneg _)
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
      congr 2 <;> ring

/-- The envelope for a width family has a common pointwise bound over period lattices
and a summable majorant at each fixed period. -/
theorem referenceLatticeWardGaussianWidthEnvelope (δ : ℝ) (hδ : 0 < δ) :
    ∃ Q > (0 : ℝ), ∀ (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0),
      ∃ u : ℤ × ℤ → ℝ, Summable u ∧ (∀ p, 0 ≤ u p ∧ u p ≤ Q) ∧
        ∀ ρ ≥ δ, ∀ a : ℝ × ℝ, a.1 ^ 2 + a.2 ^ 2 ≤ 1 → ∀ p,
          referenceLatticeWardSobolevWeight B p *
            referenceLatticeWardGaussianWidthWeight ρ a (referenceLatticePeriodicMomentum B p) ≤ u p := by
  let Q := (max (1 : ℝ) (32 / δ ^ 2)) ^ 2 * Real.exp (2 / δ ^ 2)
  have hQ : 0 < Q := by
    have h := le_max_left (1 : ℝ) (32 / δ ^ 2)
    dsimp [Q]
    positivity
  refine ⟨Q, hQ, fun B hB => ?_⟩
  let c : ℝ := 2 / δ
  have hc : 0 < c := by dsimp [c]; positivity
  have hBc : (c • B).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hc.ne') hB
  let u := fun p => Q * ‖referenceLatticeGaussianSample (c • B) p‖
  have he (p : ℤ × ℤ) : ‖referenceLatticeGaussianSample (c • B) p‖ =
      Real.exp (-(δ ^ 2 * momentumNorm (referenceLatticePeriodicMomentum B p) ^ 2) / 16) := by
    rw [referenceLatticeGaussianSample, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), referenceLatticePeriodicMomentum_dilate B hB c hc]
    congr 1
    change -(momentumNorm (c⁻¹ * (referenceLatticePeriodicMomentum B p).1,
        c⁻¹ * (referenceLatticePeriodicMomentum B p).2)) ^ 2 / 4 = _
    rw [momentumNorm_scale _ _ (inv_pos.mpr hc)]
    dsimp [c]
    rw [inv_div]
    ring
  refine ⟨u, (referenceLatticeGaussianSample_summable (c • B) hBc).mul_left Q, ?_, ?_⟩
  · intro p
    refine ⟨mul_nonneg hQ.le (norm_nonneg _), ?_⟩
    dsimp [u]
    rw [he p]
    have hx : 0 ≤ δ ^ 2 * momentumNorm (referenceLatticePeriodicMomentum B p) ^ 2 / 16 := by
      positivity
    exact mul_le_of_le_one_right hQ.le (Real.exp_le_one_iff.mpr (by linarith))
  · intro ρ hρ a ha p
    dsimp [u]
    rw [he p]
    exact referenceLatticeWardGaussianWidthSobolev_le B hδ hρ a ha p

/-- The scalar Gaussian bound holds on a common disc for all widths above `δ`.
The fixed-period trace constant also works for all physical shifts of length at most one. -/
theorem referenceLatticeWardGeneratingPolynomial_norm_le_of_width
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ S ∈ K, ∀ V : ℝ, 1 ≤ V →
      let B := Real.sqrt V • S
      ∀ hB : B.det ≠ 0, ∃ T : ℝ, 0 ≤ T ∧
        ∀ ρ ≥ δ, ∀ a : ℝ × ℝ, a.1 ^ 2 + a.2 ^ 2 ≤ 1 →
          ∀ (N : ℕ) (g : ℂ), ‖g‖ < γ → ∀ J : ReferenceDensityTorusSource,
            ‖referenceLatticeTorusPartition χ B hB N g
              (fun p => (referenceLatticeWardGaussianWidthWeight ρ a
                (referenceLatticePeriodicMomentum B p) : ℂ)) J‖ ≤
            Real.exp (2 * C * referenceLatticeWardSourceCost B J + 2 * C * V + 8 * C * γ * T) := by
  obtain ⟨Q, hQ, henv⟩ := referenceLatticeWardGaussianWidthEnvelope δ hδ
  obtain ⟨C, γ, hC, hγ, h⟩ :=
    referenceLatticeWardGeneratingPolynomial_norm_le_of_covarianceBound χ K hK hvol Q hQ
  refine ⟨C, γ, hC, hγ, ?_⟩
  intro S hS V hV B hB
  obtain ⟨u, hsum, hu, hle⟩ := henv B hB
  refine ⟨∑' p, u p, tsum_nonneg (fun p => (hu p).1), ?_⟩
  intro ρ hρ a ha N g hg J
  let s := fun p => referenceLatticeWardGaussianWidthWeight ρ a (referenceLatticePeriodicMomentum B p)
  let w := fun p => referenceLatticeWardSobolevWeight B p * s p
  have hs (p : ℤ × ℤ) : 0 ≤ s p := (Real.exp_pos _).le
  have hw (p : ℤ × ℤ) : 0 ≤ w p := mul_nonneg (sq_nonneg _) (hs p)
  have hwu : ∀ p, w p ≤ u p := hle ρ hρ a ha
  have hsw := Summable.of_nonneg_of_le hw hwu hsum
  refine (h S hS V hV hB s hs (fun p => (hwu p).trans (hu p).2) hsw N g hg J).trans ?_
  exact Real.exp_le_exp.mpr (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hsw.tsum_le_tsum hwu hsum)
      (show 0 ≤ 8 * C * γ by positivity)))

end TiltedIsing.Impl.RG
