-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MixedDensityWardSolution
public import TiltedIsing.Impl.RG.ReferenceTwoEdgeNormalization
public import Mathlib.Topology.Algebra.Polynomial

/-! # The zero momentum ambiguity of the mixed density covariance

§5.7.2 [`sec:height-covariance`]. A point-supported Fourier residual has polynomial
position-space profiles. Decay at infinity kills the constant term as well
as all positive-degree terms.
-/

public section

open Filter
open scoped Topology FourierTransform

namespace TiltedIsing.Impl.RG

/-- A polynomial profile that tends to zero along a real ray vanishes
identically as a function of the ray parameter. -/
theorem mixedDensity_polynomial_eval_eq_zero_of_tendsto
    (P : Polynomial ℂ)
    (h : Tendsto (fun t : ℝ => P.eval (t : ℂ)) atTop (𝓝 0)) :
    ∀ t : ℝ, P.eval (t : ℂ) = 0 := by
  have hdeg : P.degree ≤ 0 := by
    by_contra! hpos
    have hNorm : Tendsto (fun t : ℝ => ‖(t : ℂ)‖) atTop atTop := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using
        (tendsto_abs_atTop_atTop : Tendsto (fun t : ℝ => |t|) atTop atTop)
    have hGrow := P.tendsto_norm_atTop hpos hNorm
    have hSmall : ∀ᶠ t : ℝ in atTop, ‖P.eval (t : ℂ)‖ < 1 := by
      have hn : Tendsto (fun t : ℝ => ‖P.eval (t : ℂ)‖) atTop (𝓝 0) := by
        simpa only [norm_zero] using h.norm
      exact hn.eventually_lt_const (by norm_num)
    have hLarge := hGrow.eventually_ge_atTop (1 : ℝ)
    obtain ⟨t, ht, ht'⟩ := (hSmall.and hLarge).exists
    exact (not_lt_of_ge ht') ht
  have hP : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_degree_le_zero hdeg
  have hEval (t : ℝ) : P.eval (t : ℂ) = P.coeff 0 := by
    conv_lhs => rw [hP]
    simp
  have hConst : Tendsto (fun t : ℝ => P.eval (t : ℂ)) atTop (𝓝 (P.coeff 0)) :=
    tendsto_const_nhds.congr fun t => (hEval t).symm
  have hZero := tendsto_nhds_unique hConst h
  intro t
  rw [hEval, hZero]

/-- On separated points. If the cutoff limit and the inverse Ward
multiplier both decay along rays, a residual polynomial cannot change
the covariance, even by a constant. The representation premise is the
position-space consequence of a residual supported at momentum zero. -/
theorem referenceMixedDensity_eq_inverseFourier_of_rayDecay
    (A : SchwartzMap ReferenceDensityGreenPlane ℂ)
    (S : ReferenceDensityGreenPlane → ℂ)
    (hS : ∀ x : ReferenceDensityGreenPlane, x ≠ 0 →
      Tendsto (fun t : ℝ => S (t • x)) atTop (𝓝 0))
    (hResidual : ∀ x : ReferenceDensityGreenPlane, x ≠ 0 →
      ∃ P : Polynomial ℂ, ∀ t : ℝ, t ≠ 0 →
        S (t • x) - (𝓕⁻ A : SchwartzMap ReferenceDensityGreenPlane ℂ) (t • x) =
          P.eval (t : ℂ)) :
    ∀ x : ReferenceDensityGreenPlane, x ≠ 0 →
      S x = (𝓕⁻ A : SchwartzMap ReferenceDensityGreenPlane ℂ) x := by
  intro x hx
  obtain ⟨P, hP⟩ := hResidual x hx
  obtain ⟨C, hC, hInv⟩ := referenceMixedDensity_inverseFourier_rapidDecay A 1
  have hProd : Tendsto (fun t : ℝ => t * ‖x‖) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b / ‖x‖)] with t ht
    exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mp ht
  have hA : Tendsto (fun t : ℝ => (𝓕⁻ A : SchwartzMap ReferenceDensityGreenPlane ℂ) (t • x))
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hBound : Tendsto (fun t : ℝ => C * (t * ‖x‖)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using (tendsto_inv_atTop_zero.comp hProd).const_mul C
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hBound
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h := hInv (t • x)
    rw [pow_one, norm_smul, Real.norm_of_nonneg ht.le] at h
    rw [← div_eq_mul_inv, le_div_iff₀ (mul_pos ht (norm_pos_iff.mpr hx)), mul_comm]
    exact h
  have hLimit := ((hS x hx).sub hA)
  rw [sub_zero] at hLimit
  have hEval : Tendsto (fun t : ℝ => P.eval (t : ℂ)) atTop (𝓝 0) := by
    apply hLimit.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact hP t ht.ne'
  have hOne := hP 1 one_ne_zero
  rw [one_smul, mixedDensity_polynomial_eval_eq_zero_of_tendsto P hEval 1] at hOne
  exact sub_eq_zero.mp hOne

/-- GMTH17 (5.3) is the adapted standard chiral symbol in the
rotated orthonormal coordinates, with discriminant two. -/
theorem gmth17DensityDispersion_eq_adapted (ω : Bool) (p : ReferenceDensityGreenPlane) :
    gmth17DensityDispersion ω p =
      (Real.sqrt 2 : ℂ) * referenceDensityDiracDispersion ω
        ((((p 0 + p 1) / Real.sqrt 2 : ℝ) : ℂ) +
          Complex.I * (((-p 0 + p 1) / Real.sqrt 2 : ℝ) : ℂ)) := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  cases ω <;>
    simp [gmth17DensityDispersion, referenceDensityDiracDispersion,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_div, Complex.ofReal_add] <;>
    field_simp [hs] <;> ring

/-- The covariance rescaling from discriminant Δ to the GMTH17
discriminant 2 preserves the bare density interaction and matches the
anomaly parameter. The density source amplitude enters the covariance
with its square. -/
theorem gmth17Density_prefactors_eq_GMT20 (P : GMT20WardTorusParameters) (Z₁ : ℝ) :
    let Δ := P.discriminant.val
    let Z := P.wavefunction.val
    let g := P.bareQuartic
    let Z' := Z * Real.sqrt (Δ / 2)
    let g' := 2 * g / Δ
    g' * Z' ^ 2 = g * Z ^ 2 ∧
      -g' / (8 * Real.pi) = referenceTwoEdgeTau P ∧
      Z₁ ^ 2 / (8 * Real.pi * Z' ^ 2) = Z₁ ^ 2 / (4 * Real.pi * Δ * Z ^ 2) := by
  dsimp [referenceTwoEdgeTau]
  have hΔ := P.discriminant.property
  have hZ := P.wavefunction.property
  have hπ := Real.pi_pos
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ P.discriminant.val / 2)]
  constructor
  · field_simp
  constructor <;> field_simp <;> ring

/-- Put a GMT20 model in GMTH17 field and coupling units. The
Fourier profile and correlators are supplied in GMTH17 physical
coordinates. Their identification with the cutoff limits is a
separate analytic step. -/
@[expose] noncomputable def gmth17DensityReadout_of_GMT20
    (P : GMT20WardTorusParameters) (Z₁ : ℝ)
    (vHat : SchwartzMap ReferenceDensityGreenPlane ℂ) (hv₀ : vHat 0 = 1)
    (same mixed : Bool → ReferenceDensityGreenPlane → ℂ) : GMTH17DensityReadout where
  coupling := 2 * P.bareQuartic / P.discriminant.val
  Z := ⟨P.wavefunction.val * Real.sqrt (P.discriminant.val / 2),
    mul_pos P.wavefunction.property (Real.sqrt_pos.2 (div_pos P.discriminant.property (by norm_num)))⟩
  Z₁ := Z₁
  vHat := vHat
  vHat_zero := hv₀
  same := same
  mixed := mixed

/-- GMTH17's candidate transported to GMT20 coupling and field
units, with the common physical chart kept explicit. -/
theorem gmth17DensityReadout_ward_of_GMT20
    (P : GMT20WardTorusParameters) (Z₁ : ℝ)
    (vHat : SchwartzMap ReferenceDensityGreenPlane ℂ) (hv₀ : vHat 0 = 1)
    (same mixed : Bool → ReferenceDensityGreenPlane → ℂ) (hSmall)
    (h : GMTH17MixedDensityWardCandidate
      (gmth17DensityReadout_of_GMT20 P Z₁ vHat hv₀ same mixed) hSmall) :
    ReferenceDensityWardSystem gmth17DensityDispersion same mixed
      (fun p => (referenceTwoEdgeTau P : ℂ) * vHat p)
      ((Z₁ ^ 2 / (4 * Real.pi * P.discriminant.val * P.wavefunction.val ^ 2) : ℝ) : ℂ) := by
  obtain ⟨_, hτ, hc⟩ := gmth17Density_prefactors_eq_GMT20 P Z₁
  unfold GMTH17MixedDensityWardCandidate gmth17DensityReadout_of_GMT20 at h
  dsimp only at hτ hc h
  rw [hτ, hc] at h
  exact h

/-- The nonzero-momentum Ward equations survive the change from
physical momenta to cycles per unit length. For Mathlib's Fourier
transform take `scale = 2 * π`. -/
theorem gmth17MixedDensityWardCandidate_comp_scale
    {coupling Z Z₁ : ℝ} {vHat : ReferenceDensityGreenPlane → ℂ}
    {S mixed : Bool → ReferenceDensityGreenPlane → ℂ}
    (hWard : ReferenceDensityWardSystem gmth17DensityDispersion S mixed
      (fun p => ((-coupling / (8 * Real.pi) : ℝ) : ℂ) * vHat p)
      ((Z₁ ^ 2 / (8 * Real.pi * Z ^ 2) : ℝ) : ℂ))
    (scale : ℝ) (hscale : scale ≠ 0) :
    ReferenceDensityWardSystem gmth17DensityDispersion
      (fun ω p => S ω (scale • p)) (fun ω p => mixed ω (scale • p))
      (fun p => ((-coupling / (8 * Real.pi) : ℝ) : ℂ) * vHat (scale • p))
      ((Z₁ ^ 2 / (8 * Real.pi * Z ^ 2) : ℝ) : ℂ) := by
  have hD (ω : Bool) (p : ReferenceDensityGreenPlane) :
      gmth17DensityDispersion ω (scale • p) = (scale : ℂ) * gmth17DensityDispersion ω p := by
    simp only [gmth17DensityDispersion, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  intro ω p hp
  obtain ⟨hSame, hMix⟩ := hWard ω (scale • p) (smul_ne_zero hscale hp)
  rw [hD, hD] at hSame hMix
  constructor
  · apply (mul_eq_zero.mp ?_).resolve_left (Complex.ofReal_ne_zero.mpr hscale)
    linear_combination hSame
  · apply (mul_eq_zero.mp ?_).resolve_left (Complex.ofReal_ne_zero.mpr hscale)
    linear_combination hMix

/-- GMTH17 (5.8) in Mathlib's cycles-per-length chart: evaluate all
multipliers at p = 2πξ. The Jacobian cancels the inverse measure
factor in (5.8). This transports the Ward equations at ξ ≠ 0. -/
theorem gmth17DensityReadout_ward_cycles (Q : GMTH17DensityReadout) (hSmall)
    (hWard : GMTH17MixedDensityWardCandidate Q hSmall) :
    ReferenceDensityWardSystem gmth17DensityDispersion
      (fun ω ξ => Q.same ω ((2 * Real.pi) • ξ))
      (fun ω ξ => Q.mixed ω ((2 * Real.pi) • ξ))
      (fun ξ => ((-Q.coupling / (8 * Real.pi) : ℝ) : ℂ) * Q.vHat ((2 * Real.pi) • ξ))
      ((Q.Z₁ ^ 2 / (8 * Real.pi * Q.Z.val ^ 2) : ℝ) : ℂ) :=
  gmth17MixedDensityWardCandidate_comp_scale hWard _ (by positivity)

/-- A spatial majorant that is eventually uniform in each cutoff
passes to the separated-point reference covariance in the iterated-limit order. -/
theorem referenceTwoEdgeCutoffLimit_norm_le_of_eventually
    {P : GMT20WardTorusParameters} {mass a b : Bool} {x : ℝ × ℝ} {S : ℂ}
    (hCut : ReferenceTwoEdgeCutoffLimit P mass a b x S) (bound : ℝ)
    (hBound : ∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
      ∀ hL : 0 < L.val, ∀ᶠ N : ℕ in atTop,
        ‖referenceTwoEdgeCovariance P L.val hL N mass a b x‖ ≤ bound) :
    ‖S‖ ≤ bound := by
  obtain ⟨U, hU, hLim⟩ := hCut
  apply le_of_tendsto hLim.norm
  filter_upwards [hU, hBound] with L hUL hBL
  obtain ⟨hL, _, hUV⟩ := hUL
  exact le_of_tendsto hUV.norm (hBL hL)

/-- A decaying majorant along a separated ray survives UV removal
and the thermodynamic limit. The two cutoff thresholds may depend on
the point on the ray. -/
theorem referenceMixedDensity_rayDecay_of_cutoffBound
    (P : GMT20WardTorusParameters) (ω : Bool)
    (x : ReferenceDensityGreenPlane) (hx : x ≠ 0)
    (cov : ReferenceDensityGreenPlane → ℂ)
    (hCut : ∀ y : ReferenceDensityGreenPlane, y ≠ 0 →
      ReferenceTwoEdgeCutoffLimit P false (!ω) ω (y 0, y 1) (cov y))
    (bound : ℝ → ℝ) (hDecay : Tendsto bound atTop (𝓝 0))
    (hBound : ∀ᶠ t : ℝ in atTop, ∀ᶠ L : Set.Ici (1 : ℝ) in atTop,
      ∀ hL : 0 < L.val, ∀ᶠ N : ℕ in atTop,
        ‖referenceTwoEdgeCovariance P L.val hL N false (!ω) ω
            ((t • x) 0, (t • x) 1)‖ ≤ bound t) :
    Tendsto (fun t : ℝ => cov (t • x)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hDecay
  filter_upwards [eventually_gt_atTop (0 : ℝ), hBound] with t ht hBt
  exact referenceTwoEdgeCutoffLimit_norm_le_of_eventually
    (hCut _ (smul_ne_zero ht.ne' hx)) _ hBt

/-- Transfer the Ward multiplier to the same separated-point mixed
covariance used by the normalized GMT20 two-edge readout. The supplied
multipliers are in cycles per unit length, as in the scaling lemma
above. The cutoff
identification and residual representation are kept explicit. -/
theorem referenceMixedDensity_cutoffLimit_of_GMTH17_of_rayDecay
    (P : GMT20WardTorusParameters)
    (coupling Z Z₁ : ℝ) (vHat : SchwartzMap ReferenceDensityGreenPlane ℂ)
    (S mixed : Bool → ReferenceDensityGreenPlane → ℂ)
    (hWard : ReferenceDensityWardSystem gmth17DensityDispersion S mixed
      (fun p => ((-coupling / (8 * Real.pi) : ℝ) : ℂ) * vHat p)
      ((Z₁ ^ 2 / (8 * Real.pi * Z ^ 2) : ℝ) : ℂ))
    (hτ : |(-coupling / (8 * Real.pi) : ℝ)| < 1) (hv : ∀ p, ‖vHat p‖ ≤ 1)
    (cov : Bool → ReferenceDensityGreenPlane → ℂ)
    (hCut : ∀ ω x, x ≠ 0 →
      ReferenceTwoEdgeCutoffLimit P false (!ω) ω (x 0, x 1) (cov ω x))
    (hDecay : ∀ ω x, x ≠ 0 → Tendsto (fun t : ℝ => cov ω (t • x)) atTop (𝓝 0))
    (hResidual : ∀ (A : SchwartzMap ReferenceDensityGreenPlane ℂ),
      (∀ ω p, p ≠ 0 → mixed ω p = A p) →
      ∀ ω (x : ReferenceDensityGreenPlane), x ≠ 0 →
        ∃ Q : Polynomial ℂ, ∀ t : ℝ, t ≠ 0 →
          cov ω (t • x) - (𝓕⁻ A : SchwartzMap ReferenceDensityGreenPlane ℂ) (t • x) =
            Q.eval (t : ℂ)) :
    ∃ A : SchwartzMap ReferenceDensityGreenPlane ℂ,
      (∀ ω p, p ≠ 0 → mixed ω p = A p) ∧
      ∀ ω x, x ≠ 0 →
        ReferenceTwoEdgeCutoffLimit P false (!ω) ω (x 0, x 1)
          ((𝓕⁻ A : SchwartzMap ReferenceDensityGreenPlane ℂ) x) := by
  obtain ⟨A, _, hA⟩ := referenceMixedDensity_schwartz_of_GMTH17 coupling Z Z₁ vHat S mixed hWard hτ hv
  refine ⟨A, hA, fun ω x hx => ?_⟩
  rw [← referenceMixedDensity_eq_inverseFourier_of_rayDecay A (cov ω)
    (hDecay ω) (hResidual A hA ω) x hx]
  exact hCut ω x hx

end TiltedIsing.Impl.RG
