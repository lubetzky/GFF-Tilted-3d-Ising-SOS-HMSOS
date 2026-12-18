-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedCutoff
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceDisplacementPath
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedAxis
import TiltedIsing.Impl.RG.JetKernelOneStepWeightGluing
import TiltedIsing.Impl.RG.JetKernelTrimGeometry
import TiltedIsing.Impl.RG.InfraredCovarianceSpatialScaling
import TiltedIsing.Impl.RG.RenormalizedTreeCutoffMatching
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic

/-! # Uniform sampling envelope on the adapted cutoff charts -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators ContDiff FourierTransform

private theorem sampledAdaptedCutoff_compact (D : AdaptedInfraredCutoffData) (j : ℕ) :
    HasCompactSupport (jetAdaptedExternalCutoff D j) := by
  let R := ‖D.A.symm.toContinuousLinearMap‖ * (4 * infraredScale D.shell j)
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) R)
  intro q hq
  have hcut : renormalizedExternalCutoff D.shell j (D.A q) ≠ 0 := hq
  rw [Metric.mem_closedBall, dist_zero_right]
  calc
    ‖q‖ = ‖D.A.symm (D.A q)‖ := by rw [D.A.symm_apply_apply]
    _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ :=
      D.A.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ R := mul_le_mul_of_nonneg_left
      ((momentumProductNorm_le _).trans
        (renormalizedExternalCutoff_euclidean_support D.shell j _ hcut).le) (norm_nonneg _)

/-- The Gevrey profile is fixed across the sampled adapted charts.
Upper bounds for the coordinate map and its inverse choose a common
support radius, Gevrey constant and sampling decay rate before the
member, shell and marked edge (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem jetAdaptedExternalCutoff_inverse_firstPartials_decay_uniform
    {M J : ℝ} (hM : 0 ≤ M) (_hJ : 0 ≤ J) :
    ∃ P c : ℝ, 0 < P ∧ 0 < c ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
        ‖D.A.symm.toContinuousLinearMap‖ ≤ J →
      ∀ (j : ℕ) (a b : ℕ), a + b = 1 → ∀ x : ℝ × ℝ,
        let s := infraredScale D.shell j
        ‖shellMultiPartial (shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j))
          (a, b) x‖ ≤ P * s ^ 3 * Real.exp (-c * Real.sqrt (s * momentumNorm x)) := by
  obtain ⟨hχ, A, B, hA, hB, hjet⟩ := isGevreyTwo_ofReal infraredExternalCutoffProfile_gevreyTwo
  let χ : ℝ × ℝ → ℂ := fun q => infraredExternalCutoffProfile q
  let R := 4 * max J 1
  have hR : 0 < R := by dsimp only [R]; positivity
  let B' := B * (M + 1)
  have hB' : 0 < B' := by dsimp only [B']; positivity
  let Q := Real.sqrt (2 * Real.pi * Real.sqrt 2)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  obtain ⟨Cx, cx, hCx, hcx, hx⟩ :=
    shellRescaled_momentumPower_uniform_fourier_decay R A B' hR hA hB' 1 0
  obtain ⟨Cy, cy, hCy, hcy, hy⟩ :=
    shellRescaled_momentumPower_uniform_fourier_decay R A B' hR hA hB' 0 1
  let P := ((2 * Real.pi) ^ 2)⁻¹ * max Cx Cy
  let c := min cx cy / Q
  have hP : 0 < P := mul_pos (by positivity) (lt_of_lt_of_le hCx (le_max_left _ _))
  have hc : 0 < c := div_pos (lt_min hcx hcy) hQ
  refine ⟨P, c, hP, hc, ?_⟩
  intro D hDM hDJ j a b hab x s
  let L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ := (1 / 2 : ℝ) • D.A.toContinuousLinearMap
  let f : ℝ × ℝ → ℂ := fun q => infraredExternalCutoffProfile (L q)
  have hf : ContDiff ℝ ∞ f := hχ.comp L.contDiff
  have hsupport : Function.support f ⊆ Metric.closedBall (0 : ℝ × ℝ) R := by
    intro q hq
    have hχq : L q ∈ Function.support χ := by
      exact hq
    have hL : ‖L q‖ ≤ 2 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using infraredExternalCutoffProfile_support hχq
    have he : D.A.symm (L q) = (1 / 2 : ℝ) • q := by
      change D.A.symm ((1 / 2 : ℝ) • D.A q) = _
      rw [map_smul, D.A.symm_apply_apply]
    have hn := D.A.symm.toContinuousLinearMap.le_opNorm (L q)
    change ‖D.A.symm (L q)‖ ≤ _ at hn
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hn
    rw [Metric.mem_closedBall, dist_zero_right]
    have hb := hn.trans (mul_le_mul_of_nonneg_left hL
      (norm_nonneg D.A.symm.toContinuousLinearMap))
    have hm := hDJ.trans (le_max_left J (1 : ℝ))
    dsimp [R]
    linarith
  have hj (q : ℝ × ℝ) (a b : ℕ) :
      ‖shellMultiPartial f (a, b) q‖ ≤ A * B' ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
    refine (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hf.contDiffOn q
      (Set.mem_univ q) a b).trans ?_
    change ‖iteratedFDeriv ℝ (a + b) (χ ∘ L) q‖ ≤ _
    rw [L.iteratedFDeriv_comp_right hχ q (by simp)]
    calc
      _ ≤ ‖iteratedFDeriv ℝ (a + b) χ (L q)‖ * ‖L‖ ^ (a + b) := by
        simpa using (iteratedFDeriv ℝ (a + b) χ (L q)).norm_compContinuousLinearMap_le
          (fun _ : Fin (a + b) => L)
      _ ≤ (A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) * ‖L‖ ^ (a + b) :=
        mul_le_mul_of_nonneg_right (hjet _ _) (by positivity)
      _ = A * (B * ‖L‖) ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
        rw [mul_pow]
        ring
      _ ≤ _ := by
        have hL : ‖L‖ ≤ M + 1 := by
          change ‖(1 / 2 : ℝ) • D.A.toContinuousLinearMap‖ ≤ M + 1
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith
        dsimp only [B']
        gcongr
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let g := jetAdaptedExternalCutoff D j
  have hg : ContDiff ℝ ∞ g :=
    (renormalizedExternalCutoff_contDiff D.shell j).comp D.A.toContinuousLinearMap.contDiff
  have hgf (q : ℝ × ℝ) : g (s • q) = f q := by
    change (infraredExternalCutoffProfile ((2 * s)⁻¹ • D.A (s • q)) : ℂ) =
      (infraredExternalCutoffProfile (L q) : ℂ)
    rw [map_smul, smul_smul]
    change (infraredExternalCutoffProfile (((2 * s)⁻¹ * s) • D.A q) : ℂ) = _
    rw [show (2 * s)⁻¹ * s = 1 / 2 by field_simp]
    rfl
  have hcomp : HasCompactSupport g := sampledAdaptedCutoff_compact D j
  change ‖shellMultiPartial (shellInverseFourierInterpolation g) (a, b) x‖ ≤ _
  rw [shellInverseFourierInterpolation_multiPartial hg hcomp,
    shellInverseFourierInterpolation_momentum_rescale _ s hs]
  simp_rw [hgf]
  rw [hab]
  have cmp (C d : ℝ) (hC : C ≤ max Cx Cy) (hd : min cx cy ≤ d) :
      (((2 * Real.pi) ^ 2)⁻¹ * C) * s ^ 3 *
        Real.exp (-(d / Q) * Real.sqrt (s * momentumNorm x)) ≤
        P * s ^ 3 * Real.exp (-c * Real.sqrt (s * momentumNorm x)) := by
    apply mul_le_mul _ _ (Real.exp_nonneg _) (by positivity)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by positivity)) (by positivity)
    · apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (neg_le_neg (div_le_div_of_nonneg_right hd hQ.le))
        (Real.sqrt_nonneg _)
  rcases (show a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (infrared_scaledInverse_bound hCx hcx (hx f hf hsupport hj) s hs 3 x).trans
      (cmp Cx cx (le_max_left _ _) (min_le_left _ _))
  · exact (infrared_scaledInverse_bound hCy hcy (hy f hf hsupport hj) s hs 3 x).trans
      (cmp Cy cy (le_max_right _ _) (min_le_right _ _))

/-- The complete weighted lattice sampling difference has a common
constant and a common positive spatial reserve. The common upper bound
on the outer scale is one, and both operator norm bounds are chosen
before the adapted member (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem jetAdaptedExternalCutoff_inverse_weightedDifference_uniform
    {M J : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
        ‖D.A.symm.toContinuousLinearMap‖ ≤ J → (D.shell.dStar : ℝ) ≤ 1 →
      ∀ (j : ℕ) (u : ℤ × ℤ),
      let s := infraredScale D.shell j
      let K := shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j)
      let F (x : ℤ × ℤ) := K (rgIntegerDisplacement (x + u)) - K (rgIntegerDisplacement x)
      Summable (fun x : ℤ × ℤ =>
        Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (rgIntegerDisplacement x))) * ‖F x‖) ∧
      infraredWeightedL1 s c F ≤ C * s * ‖jetShellSite u‖ *
        Real.exp (c * Real.sqrt (s * ‖jetShellSite u‖)) := by
  obtain ⟨P, c, hP, hc, hpoint⟩ := jetAdaptedExternalCutoff_inverse_firstPartials_decay_uniform hM hJ
  obtain ⟨B, hB, hsum⟩ := sourceShellRow_weightedDifference_of_fderiv c 1 hc zero_lt_one
  refine ⟨2 * B * P, c, by positivity, hc, ?_⟩
  intro D hDM hDJ hcut j u s K F
  let g := jetAdaptedExternalCutoff D j
  let e := Complex.equivRealProdCLM
  let f : ℂ → ℂ := K ∘ e
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hg : ContDiff ℝ ∞ g :=
    (renormalizedExternalCutoff_contDiff D.shell j).comp D.A.toContinuousLinearMap.contDiff
  have hcomp := sampledAdaptedCutoff_compact D j
  have hK : Differentiable ℝ K := by
    let FT := VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
      momentumPairingCLM.toLinearMap₁₂ g
    have hFT : Differentiable ℝ FT := VectorFourier.differentiable_fourierIntegral momentumPairingCLM
      (hg.continuous.integrable_of_hasCompactSupport hcomp)
      (infrared_compact_first_moment hg.continuous hcomp)
    have heq : K = fun z : ℝ × ℝ =>
        (((2 * Real.pi) ^ 2 : ℝ)⁻¹) • FT (-z.1 / (2 * Real.pi), -z.2 / (2 * Real.pi)) := by
      funext z
      exact shellInverseFourierInterpolation_eq_scaledFourierIntegral g z
    rw [heq]
    have hmap : Differentiable ℝ (fun z : ℝ × ℝ =>
        (-z.1 / (2 * Real.pi), -z.2 / (2 * Real.pi))) := by fun_prop
    exact (hFT.comp hmap).const_smul (((2 * Real.pi) ^ 2 : ℝ)⁻¹)
  have hderiv (z : ℂ) :
      ‖fderiv ℝ f z‖ ≤ (2 * P * s ^ 3) * Real.exp (-c * Real.sqrt (s * ‖z‖)) := by
    let M := P * s ^ 3 * Real.exp (-c * Real.sqrt (s * ‖z‖))
    have hCoord (a b : ℕ) (hab : a + b = 1) :
        ‖shellMultiPartial K (a, b) (e z)‖ ≤ M := by
      have h := hpoint D hDM hDJ j a b hab (z.re, z.im)
      change ‖shellMultiPartial K (a, b) (z.re, z.im)‖ ≤
        P * s ^ 3 * Real.exp (-c * Real.sqrt (s * momentumNorm (z.re, z.im))) at h
      rwa [jetKernelOneStep_momentumNorm] at h
    have hop : ‖fderiv ℝ f z‖ ≤ 2 * M := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      dsimp only [f]
      rw [fderiv_comp z (hK (e z)) (e.differentiable z)]
      simp only [ContinuousLinearEquiv.fderiv, ContinuousLinearMap.comp_apply]
      have he := shellInverseFourierInterpolation_jet_fderiv_apply hg hcomp 0 0 (e z) (e v)
      change fderiv ℝ K (e z) (e v) = _ at he
      change ‖fderiv ℝ K (e z) (e v)‖ ≤ _
      rw [he]
      change ‖v.re • shellMultiPartial K (1, 0) (e z) +
        v.im • shellMultiPartial K (0, 1) (e z)‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (add_le_add
        (mul_le_mul (Complex.abs_re_le_norm v) (hCoord 1 0 rfl) (norm_nonneg _) (norm_nonneg v))
        (mul_le_mul (Complex.abs_im_le_norm v) (hCoord 0 1 rfl) (norm_nonneg _) (norm_nonneg v))).trans_eq
        (by ring)
    exact hop.trans_eq (by dsimp [M]; ring)
  have h := hsum s (2 * P * s ^ 3) hs ((infraredScale_le_dStar D.shell j).trans hcut) (by positivity)
    f (hK.comp e.differentiable) hderiv u
  have hF (x : ℤ × ℤ) : f (jetShellSite x + jetShellSite u) - f (jetShellSite x) = F x := by
    have he : e (jetShellSite x + jetShellSite u) = rgIntegerDisplacement (x + u) := by
      rw [map_add]
      change rgIntegerDisplacement x + rgIntegerDisplacement u = _
      ext <;> simp [rgIntegerDisplacement, Int.cast_add]
    change K (e (jetShellSite x + jetShellSite u)) - K (e (jetShellSite x)) = F x
    rw [he]
    rfl
  dsimp only at h
  simp only [hF] at h
  refine ⟨h.1, h.2.trans_eq ?_⟩
  field_simp

private theorem sampledAxisStep_site_norm_le (z : ℤ) :
    ‖jetShellSite (z.sign, 0)‖ ≤ 1 ∧ ‖jetShellSite (0, z.sign)‖ ≤ 1 := by
  have h : |(z.sign : ℝ)| ≤ 1 := by
    rcases lt_trichotomy z 0 with h | rfl | h
    · simp [Int.sign_eq_neg_one_of_neg h]
    · simp [Int.sign]
    · simp [Int.sign_eq_one_of_pos h]
  constructor
  · have he : jetShellSite (z.sign, 0) = ((z.sign : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [jetShellSite]
    simpa only [he, Complex.norm_real, Real.norm_eq_abs] using h
  · have he : jetShellSite (0, z.sign) = Complex.I * ((z.sign : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [jetShellSite, Complex.mul_re, Complex.mul_im]
    simpa only [he, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] using h

/-- A cutoff sampling step, with the spatial weight at its own starting
position, has weighted lattice cost of order (s) for unit displacement.
The starting position may have any lattice offset (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem jetAdaptedExternalCutoff_inverse_unitRow_uniform
    {M J : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
        ‖D.A.symm.toContinuousLinearMap‖ ≤ J → (D.shell.dStar : ℝ) ≤ 1 →
      ∀ κ, 0 ≤ κ → κ ≤ κ₀ → ∀ (j : ℕ) (base step : ℤ × ℤ), ‖jetShellSite step‖ ≤ 1 →
        let s := infraredScale D.shell j
        let K (x : ℤ × ℤ) :=
          shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement x)
        let F (x : ℤ × ℤ) :=
          jetKernelOneStepLineWeight κ s (base - x) *
            ‖K (base - x + step) - K (base - x)‖
        Summable F ∧ ∑' x, F x ≤ C * s := by
  obtain ⟨A, c, hA, hc, hbound⟩ := jetAdaptedExternalCutoff_inverse_weightedDifference_uniform hM hJ
  let E := Real.exp (c * Real.sqrt 1)
  refine ⟨A * E, c / 2, by dsimp [E]; positivity, by positivity, ?_⟩
  intro D hDM hDJ hcut κ hκ hκc j base step hstep s K F
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hcost : Real.exp (c * Real.sqrt (s * ‖jetShellSite step‖)) ≤ E := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply Real.sqrt_le_sqrt
    exact (mul_le_of_le_one_right hs.le hstep).trans ((infraredScale_le_dStar D.shell j).trans hcut)
  let U (x : ℤ × ℤ) :=
    Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (rgIntegerDisplacement x))) *
      ‖K (x + step) - K x‖
  let V (x : ℤ × ℤ) :=
    jetKernelOneStepLineWeight κ s x * ‖K (x + step) - K x‖
  obtain ⟨hU, hm⟩ := hbound D hDM hDJ hcut j step
  have hm' : ∑' x, U x ≤ A * s * ‖jetShellSite step‖ *
      Real.exp (c * Real.sqrt (s * ‖jetShellSite step‖)) := hm
  have hpoint (x : ℤ × ℤ) : V x ≤ U x := by
    unfold V U jetKernelOneStepLineWeight
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul hκc
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (momentumProductNorm_le _) hs.le))
        (Real.sqrt_nonneg _) (by positivity))) (norm_nonneg _)
  have hVs := hU.of_nonneg_of_le (fun x => by unfold V jetKernelOneStepLineWeight; positivity) hpoint
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    { toFun := fun x => base - x
      invFun := fun x => base - x
      left_inv := fun x => sub_sub_cancel _ _
      right_inv := fun x => sub_sub_cancel _ _ }
  refine ⟨e.summable_iff.mpr hVs, ?_⟩
  change ∑' x, V (e x) ≤ _
  rw [e.tsum_eq V]
  calc
    _ ≤ ∑' x, U x := hVs.tsum_le_tsum hpoint hU
    _ ≤ _ := hm'
    _ ≤ (A * s) * E :=
      mul_le_mul (mul_le_of_le_one_right (by positivity) hstep)
        hcost (Real.exp_nonneg _) (by positivity)
    _ = _ := by ring

set_option backward.isDefEq.respectTransparency false in
/-- The axis path majorant for one displaced retained leg is summable with
one dimensionless first moment. Each summand is evaluated at its own
distance from the sampled site, permitting diameter gluing at the
input weight (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem jetAdaptedExternalCutoff_inverse_axisRow_uniform
    {M J : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
        ‖D.A.symm.toContinuousLinearMap‖ ≤ J → (D.shell.dStar : ℝ) ≤ 1 →
      ∀ κ, 0 ≤ κ → κ ≤ κ₀ → ∀ (j : ℕ) (anchor displacement : ℤ × ℤ),
        let s := infraredScale D.shell j
        let K (x : ℤ × ℤ) :=
          shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement x)
        let line (base step x : ℤ × ℤ) :=
          jetKernelOneStepLineWeight κ s (anchor + base - x) *
            ‖K (anchor + base - x + step) - K (anchor + base - x)‖
        let row (x : ℤ × ℤ) :=
          (∑ k ∈ Finset.range displacement.1.natAbs,
            line (sourceDisplacementHorizontal displacement k) (displacement.1.sign, 0) x) +
            ∑ k ∈ Finset.range displacement.2.natAbs,
              line (sourceDisplacementVertical displacement k) (0, displacement.2.sign) x
        Summable row ∧ (∑' x, row x) ≤ C * (s * ‖rgIntegerDisplacement displacement‖) := by
  obtain ⟨A, κ₀, hA, hκ₀, hbound⟩ := jetAdaptedExternalCutoff_inverse_unitRow_uniform hM hJ
  refine ⟨2 * A, κ₀, by positivity, hκ₀, ?_⟩
  intro D hDM hDJ hcut κ hκ hκle j anchor u s K line row
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hH (k : ℕ) := hbound D hDM hDJ hcut κ hκ hκle j (anchor + sourceDisplacementHorizontal u k)
    (u.1.sign, 0) (sampledAxisStep_site_norm_le u.1).1
  have hV (k : ℕ) := hbound D hDM hDJ hcut κ hκ hκle j (anchor + sourceDisplacementVertical u k)
    (0, u.2.sign) (sampledAxisStep_site_norm_le u.2).2
  have hHs := summable_sum (s := Finset.range u.1.natAbs) (fun k _ => (hH k).1)
  have hVs := summable_sum (s := Finset.range u.2.natAbs) (fun k _ => (hV k).1)
  refine ⟨hHs.add hVs, ?_⟩
  dsimp only [row]
  rw [hHs.tsum_add hVs, Summable.tsum_finsetSum (fun k _ => (hH k).1),
    Summable.tsum_finsetSum (fun k _ => (hV k).1)]
  calc
    _ ≤ (∑ _ ∈ Finset.range u.1.natAbs, A * s) +
        ∑ _ ∈ Finset.range u.2.natAbs, A * s :=
      add_le_add (Finset.sum_le_sum fun k _ => (hH k).2)
        (Finset.sum_le_sum fun k _ => (hV k).2)
    _ = ((u.1.natAbs + u.2.natAbs : ℕ) : ℝ) * (A * s) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add]
      ring
    _ ≤ (2 * ‖rgIntegerDisplacement u‖) * (A * s) :=
      mul_le_mul_of_nonneg_right (sourceDisplacementAxis_length_le u) (by positivity)
    _ = _ := by ring

private theorem sampledRetainedAxis_base_in_box (u d b : ℤ × ℤ)
    (hb : b ∈ Set.uIcc 0 d.1 ×ˢ Set.uIcc 0 d.2) :
    rgIntegerDisplacement (u + b) ∈
      Set.uIcc (rgIntegerDisplacement u).1 (rgIntegerDisplacement (u + d)).1 ×ˢ
      Set.uIcc (rgIntegerDisplacement u).2 (rgIntegerDisplacement (u + d)).2 := by
  have h (v t x : ℤ) (hx : x ∈ Set.uIcc 0 t) :
      ((v + x : ℤ) : ℝ) ∈ Set.uIcc (v : ℝ) ((v + t : ℤ) : ℝ) := by
    have hm : Monotone (fun b : ℤ => ((v + b : ℤ) : ℝ)) :=
      fun _ _ hab => Int.cast_mono (add_le_add_right hab v)
    simpa using hm.mapsTo_uIcc hx
  exact ⟨h _ _ _ hb.1, h _ _ _ hb.2⟩

private theorem sampledRetainedAxis_weight_le {n : ℕ}
    {S : Set (ℝ × ℝ)} (hS : Bornology.IsBounded S)
    (y : Fin n → ℤ × ℤ) (i : Fin n) (u d b : ℤ × ℤ)
    (hu : rgIntegerDisplacement u ∈ S) (hud : rgIntegerDisplacement (u + d) ∈ S)
    (hb : b ∈ Set.uIcc 0 d.1 ×ˢ Set.uIcc 0 d.2)
    (hy : ∀ l, l ≠ i → rgIntegerDisplacement (y l) ∈ S)
    {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    jetPositionWeight κ s y ≤
      Real.exp (κ * Real.sqrt (s * Metric.diam S)) *
        jetKernelOneStepLineWeight κ s (u + b - y i) := by
  let z := rgIntegerDisplacement (u + b)
  let T := insert z S
  have hdiam : Metric.diam T = Metric.diam S :=
    sourceDisplacementBox_diam_insert hS hu hud (sampledRetainedAxis_base_in_box u d b hb)
  have hT : Bornology.IsBounded T := hS.insert _
  let R : NNReal := ⟨Metric.diam S, Metric.diam_nonneg⟩
  have hpair (l m : Fin n) (hl : l ≠ i) (hm : m ≠ i) :
      ‖rgIntegerDisplacement (y l - y m)‖₊ ≤ R := by
    change ‖rgIntegerDisplacement (y l - y m)‖ ≤ Metric.diam S
    rw [jetIntegerDisplacement_sub, ← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hS (hy l hl) (hy m hm)
  have hcenter (l : Fin n) (hl : l ≠ i) : ‖z - rgIntegerDisplacement (y l)‖₊ ≤ R := by
    change ‖z - rgIntegerDisplacement (y l)‖ ≤ Metric.diam S
    rw [← dist_eq_norm, ← hdiam]
    exact Metric.dist_le_diam_of_mem hT (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (hy l hl))
  have hD := jetPositionDiameter_sampledLeg_le y i z R hpair hcenter
  have hd : (jetPositionDiameter y : ℝ) ≤ Metric.diam S + ‖rgIntegerDisplacement (y i) - z‖ := hD
  calc
    _ ≤ Real.exp (κ * Real.sqrt (s * (Metric.diam S + ‖rgIntegerDisplacement (y i) - z‖))) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hs)) hκ)
    _ ≤ Real.exp (κ * Real.sqrt (s * Metric.diam S)) *
        Real.exp (κ * Real.sqrt (s * ‖rgIntegerDisplacement (y i) - z‖)) :=
      jetStretchedWeight_add κ s _ _ hκ hs Metric.diam_nonneg (norm_nonneg _)
    _ = _ := by rw [jetKernelOneStepLineWeight, jetIntegerDisplacement_sub, norm_sub_rev]

/-- Uniformly on the adapted charts, replacing one retained position by a sampled
site costs at most the original diameter weight times a single
dimensionless first moment. Both original positions and every other
retained site are in the set whose diameter is charged. Intermediate
lattice positions stay in the same diameter bound (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem jetAdaptedExternalCutoff_retainedDifference_sum_uniform
    {M J : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
        ‖D.A.symm.toContinuousLinearMap‖ ≤ J → (D.shell.dStar : ℝ) ≤ 1 →
      ∀ κ, 0 ≤ κ → κ ≤ κ₀ → ∀ (j : ℕ) {n : ℕ}
      (y : Fin n → ℤ × ℤ) (i : Fin n) (u d : ℤ × ℤ)
      (S : Set (ℝ × ℝ)), Bornology.IsBounded S →
      rgIntegerDisplacement u ∈ S → rgIntegerDisplacement (u + d) ∈ S →
      (∀ l, l ≠ i → rgIntegerDisplacement (y l) ∈ S) →
      let s := infraredScale D.shell j
      let K (x : ℤ × ℤ) :=
        shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement x)
      let F (x : ℤ × ℤ) :=
        jetPositionWeight κ s (Function.update y i x) *
          ‖K (u + d - x) - K (u - x)‖
      Summable F ∧ ∑' x, F x ≤
        Real.exp (κ * Real.sqrt (s * Metric.diam S)) * (C * (s * ‖rgIntegerDisplacement d‖)) := by
  classical
  obtain ⟨C, κ₀, hC, hκ₀, hrow⟩ := jetAdaptedExternalCutoff_inverse_axisRow_uniform hM hJ
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro D hDM hDJ hcut κ hκ hκle j n y i u d S hS hu hud hy s K F
  let A := Real.exp (κ * Real.sqrt (s * Metric.diam S))
  let line (base step x : ℤ × ℤ) :=
    jetKernelOneStepLineWeight κ s (u + base - x) *
      ‖K (u + base - x + step) - K (u + base - x)‖
  let row (x : ℤ × ℤ) :=
    (∑ k ∈ Finset.range d.1.natAbs, line (sourceDisplacementHorizontal d k) (d.1.sign, 0) x) +
      ∑ k ∈ Finset.range d.2.natAbs, line (sourceDisplacementVertical d k) (0, d.2.sign) x
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hrow' : Summable row ∧ ∑' x, row x ≤ C * (s * ‖rgIntegerDisplacement d‖) :=
    hrow D hDM hDJ hcut κ hκ hκle j u d
  have hpoint (x : ℤ × ℤ) : F x ≤ A * row x := by
    let W := jetPositionWeight κ s (Function.update y i x)
    have hW : 0 ≤ W := by unfold W jetPositionWeight; positivity
    have hline (base step : ℤ × ℤ) (hb : base ∈ Set.uIcc 0 d.1 ×ˢ Set.uIcc 0 d.2) :
        W * ‖K (u + base - x + step) - K (u + base - x)‖ ≤ A * line base step x := by
      have h := sampledRetainedAxis_weight_le hS (Function.update y i x) i u d base hu hud hb
        (fun l hl => by simpa only [Function.update_of_ne hl] using hy l hl) hκ hs.le
      simp only [Function.update_self] at h
      exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (by unfold A line; ring)
    have hpath := sourceShellLine_sub_eq_axis_sum K (u - x) d
    have hH (k : ℕ) :
        sourceDisplacementHorizontal d (k + 1) =
          sourceDisplacementHorizontal d k + (d.1.sign, 0) := by
      ext <;> simp [sourceDisplacementHorizontal, Nat.cast_add, mul_add]
    have hV (k : ℕ) :
        sourceDisplacementVertical d (k + 1) =
          sourceDisplacementVertical d k + (0, d.2.sign) := by
      ext <;> simp [sourceDisplacementVertical, Nat.cast_add, mul_add]
    have hr (b : ℤ × ℤ) : u - x + b = u + b - x := by abel
    simp_rw [hH, hV, ← add_assoc (u - x), hr] at hpath
    change W * ‖K (u + d - x) - K (u - x)‖ ≤ _
    rw [hpath]
    dsimp only [row]
    rw [mul_add A, Finset.mul_sum, Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hW).trans ?_
    rw [mul_add]
    apply add_le_add
    · refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hW).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => hline _ _
        ((sourceDisplacementAxis_mem_box d).1 k (Nat.le_of_lt (Finset.mem_range.mp hk)))
    · refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hW).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => hline _ _
        ((sourceDisplacementAxis_mem_box d).2 k (Nat.le_of_lt (Finset.mem_range.mp hk)))
  have hm := hrow'.1.mul_left A
  have hf := hm.of_nonneg_of_le (fun x => by unfold F jetPositionWeight; positivity) hpoint
  refine ⟨hf, (hf.tsum_le_tsum hpoint hm).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hrow'.2 (Real.exp_nonneg _)

end TiltedIsing.Impl.RG
