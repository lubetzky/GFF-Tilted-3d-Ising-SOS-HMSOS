-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticeTrimReconstruction
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceWeightedDifference
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceContinuousShell
import TiltedIsing.Impl.RG.RenormalizedTreeRealShiftShell
import TiltedIsing.Impl.RG.InfraredCovarianceSpatialScaling
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkBounds
import Mathlib.Tactic

/-! # Real-shift difference of the sampling row -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal ContDiff FourierTransform Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem circularSampling_symbol_support (d : ℝ) (hd : 0 < d) :
    HasCompactSupport (jetCircularSamplingCutoff d) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2*d))
  intro q hq
  have h := infraredExternalCutoffProfile_support (show
    d⁻¹ • q ∈ Function.support (fun u => (infraredExternalCutoffProfile u : ℂ)) from hq)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hd)] at h
  rw [Metric.mem_closedBall, dist_zero_right]
  simpa only [mul_comm] using (inv_mul_le_iff₀ hd).mp h

private theorem circularSampling_symbol_contDiff (d : ℝ) :
    ContDiff ℝ ∞ (jetCircularSamplingCutoff d) :=
  (Complex.ofRealCLM.contDiff.comp infraredExternalCutoffProfile_contDiff).comp
    (by fun_prop : ContDiff ℝ ∞ (fun q : ℝ × ℝ => d⁻¹ • q))

/-- The first spatial derivatives of the circular sampler have the
same Gevrey decay and gain one full power of its plateau radius. -/
theorem nativeJetF54_sampling_firstPartials_decay :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ d : ℝ, 0 < d → ∀ a b : ℕ, a+b = 1 → ∀ x : ℝ × ℝ,
        ‖shellMultiPartial (shellInverseFourierInterpolation (jetCircularSamplingCutoff d))
          (a,b) x‖ ≤ C*d^3 * Real.exp (-c * Real.sqrt (d * momentumNorm x)) := by
  let f : ℝ × ℝ → ℂ := fun q => infraredExternalCutoffProfile q
  obtain ⟨hf, A, B, hA, hB, hj⟩ := isGevreyTwo_ofReal infraredExternalCutoffProfile_gevreyTwo
  have hsupport : Function.support f ⊆ Metric.closedBall (0 : ℝ × ℝ) 2 :=
    infraredExternalCutoffProfile_support
  have hjet (q : ℝ × ℝ) (a b : ℕ) :
      ‖shellMultiPartial f (a,b) q‖ ≤ A*B^(a+b)*(Nat.factorial (a+b) : ℝ)^2 :=
    (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hf.contDiffOn q (Set.mem_univ q)
      a b).trans (hj (a+b) q)
  obtain ⟨Cx, cx, hCx, hcx, hx⟩ :=
    shellRescaled_momentumPower_uniform_fourier_decay 2 A B (by norm_num) hA hB 1 0
  obtain ⟨Cy, cy, hCy, hcy, hy⟩ :=
    shellRescaled_momentumPower_uniform_fourier_decay 2 A B (by norm_num) hA hB 0 1
  let Q := Real.sqrt (2 * Real.pi * Real.sqrt 2)
  let C := ((2 * Real.pi)^2)⁻¹ * max Cx Cy
  let c := min cx cy / Q
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hC : 0 < C := mul_pos (by positivity) (hCx.trans_le (le_max_left _ _))
  refine ⟨C, c, hC, div_pos (lt_min hcx hcy) hQ, ?_⟩
  intro d hd a b hab x
  rw [shellInverseFourierInterpolation_multiPartial (circularSampling_symbol_contDiff d)
    (circularSampling_symbol_support d hd), shellInverseFourierInterpolation_momentum_rescale _ d hd]
  have he (q : ℝ × ℝ) : jetCircularSamplingCutoff d (d • q) = f q := by
    unfold jetCircularSamplingCutoff f
    rw [inv_smul_smul₀ hd.ne']
  simp_rw [he]
  rw [hab]
  have hCmp (C' c' : ℝ) (hC' : C' ≤ max Cx Cy) (hc' : min cx cy ≤ c') :
      (((2 * Real.pi)^2)⁻¹ * C') * d^3 * Real.exp (-(c'/Q) * Real.sqrt (d * momentumNorm x)) ≤
        C*d^3 * Real.exp (-c * Real.sqrt (d * momentumNorm x)) := by
    apply mul_le_mul _ _ (Real.exp_nonneg _) (mul_nonneg hC.le (by positivity))
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC' (by positivity)) (by positivity)
    · apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (neg_le_neg (div_le_div_of_nonneg_right hc' hQ.le))
        (Real.sqrt_nonneg _)
  rcases (show a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (infrared_scaledInverse_bound hCx hcx (hx f hf hsupport hjet) d hd 3 x).trans
      (hCmp Cx cx (le_max_left _ _) (min_le_left _ _))
  · exact (infrared_scaledInverse_bound hCy hcy (hy f hf hsupport hjet) d hd 3 x).trans
      (hCmp Cy cy (le_max_right _ _) (min_le_right _ _))

/-- A bounded real displacement of the sampler gains one power of
the plateau scale before the translated lattice sum. -/
theorem nativeJetF54_sampling_realDifference_decay :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (d : ℝ), 0 < d → ∀ (x u : ℝ × ℝ),
        let k := shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
        ‖k (x+u) - k x‖ ≤
          (C*d^3 * momentumNorm u * Real.exp (c * Real.sqrt (d * momentumNorm u))) *
            Real.exp (-c * Real.sqrt (d * momentumNorm x)) := by
  obtain ⟨C, c, hC, hc, H⟩ := nativeJetF54_sampling_firstPartials_decay
  refine ⟨2*C, c, by positivity, hc, ?_⟩
  intro d hd x u k
  let e := Complex.equivRealProdCLM
  let f : ℂ → ℂ := k ∘ e
  let g := jetCircularSamplingCutoff d
  have hg := circularSampling_symbol_contDiff d
  have hcomp := circularSampling_symbol_support d hd
  have hK : Differentiable ℝ k := by
    let FT := VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
      momentumPairingCLM.toLinearMap₁₂ g
    have hFT : Differentiable ℝ FT := VectorFourier.differentiable_fourierIntegral momentumPairingCLM
      (hg.continuous.integrable_of_hasCompactSupport hcomp)
      (infrared_compact_first_moment hg.continuous hcomp)
    have heq : k = fun z : ℝ × ℝ =>
        (((2 * Real.pi) ^ 2 : ℝ)⁻¹) • FT (-z.1 / (2 * Real.pi), -z.2 / (2 * Real.pi)) :=
      funext (shellInverseFourierInterpolation_eq_scaledFourierIntegral g)
    rw [heq]
    have hmap : Differentiable ℝ (fun z : ℝ × ℝ =>
        (-z.1 / (2 * Real.pi), -z.2 / (2 * Real.pi))) := by fun_prop
    exact (hFT.comp hmap).const_smul (((2 * Real.pi) ^ 2 : ℝ)⁻¹)
  have hderiv (z : ℂ) :
      ‖fderiv ℝ f z‖ ≤ (2 * C * d^3) * Real.exp (-c * Real.sqrt (d * ‖z‖)) := by
    let M := C * d^3 * Real.exp (-c * Real.sqrt (d * ‖z‖))
    have hCoord (a b : ℕ) (hab : a+b = 1) : ‖shellMultiPartial k (a,b) (e z)‖ ≤ M := by
      have h := H d hd a b hab (z.re, z.im)
      rwa [jetKernelOneStep_momentumNorm] at h
    have hop : ‖fderiv ℝ f z‖ ≤ 2*M := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      dsimp only [f]
      rw [fderiv_comp z (hK (e z)) (e.differentiable z)]
      simp only [ContinuousLinearEquiv.fderiv, ContinuousLinearMap.comp_apply]
      have he := shellInverseFourierInterpolation_jet_fderiv_apply hg hcomp 0 0 (e z) (e v)
      change fderiv ℝ k (e z) (e v) = _ at he
      change ‖fderiv ℝ k (e z) (e v)‖ ≤ _
      rw [he]
      change ‖v.re • shellMultiPartial k (1,0) (e z) +
        v.im • shellMultiPartial k (0,1) (e z)‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (add_le_add
        (mul_le_mul (Complex.abs_re_le_norm v) (hCoord 1 0 rfl) (norm_nonneg _) (norm_nonneg v))
        (mul_le_mul (Complex.abs_im_le_norm v) (hCoord 0 1 rfl) (norm_nonneg _) (norm_nonneg v))).trans_eq
        (by ring)
    exact hop.trans_eq (by dsimp [M]; ring)
  let z : ℂ := ⟨x.1,x.2⟩
  let v : ℂ := ⟨u.1,u.2⟩
  have hz : e z = x := rfl
  have hv : e v = u := rfl
  have hzNorm : ‖z‖ = momentumNorm x := (jetKernelOneStep_momentumNorm z).symm
  have hvNorm : ‖v‖ = momentumNorm u := (jetKernelOneStep_momentumNorm v).symm
  have h := norm_sourceShellRow_sub_le_of_fderiv hd.le hc.le (by positivity)
    (hK.comp e.differentiable) hderiv z v
  simpa only [f, Function.comp_apply, map_add, hz, hv, hzNorm, hvNorm] using h

/-- Uniform weighted mass of an difference about a real offset.
The radius (r) remains the spatial scale of the input, and the right
side gains one plateau radius (d). -/
theorem nativeJetF54_sampling_realDifference_weight_le :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
      ∀ (d r κ : ℝ), 0 < d → d ≤ Real.pi/2 → 0 ≤ r → r ≤ d → 0 ≤ κ → κ ≤ κ₀ →
      ∀ (x u : ℝ × ℝ), momentumNorm u ≤ 2 →
        let k := shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
        (∑' z, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
          (r • x) (r • rgIntegerDisplacement z)) *
          ‖k (x - rgIntegerDisplacement z) - k (x - rgIntegerDisplacement z + u)‖ₑ) ≤
          ENNReal.ofReal (C*d) := by
  obtain ⟨A,c,hA,hc,hK⟩ := nativeJetF54_sampling_realDifference_decay
  obtain ⟨B,hB,hcount⟩ := renormalizedRealShift_decay_sum (c/2) (Real.pi/2) (by positivity) (by positivity)
  obtain ⟨P,hP,hpoly⟩ := shortMemory_polynomial_le_stretched_exp (c/4) (by positivity)
  let C := (A*2*Real.exp (c*Real.sqrt Real.pi))*P*B
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,c/8,hC,by positivity,?_⟩
  intro d r κ hd hdπ hr hrd hκ hκcap x u hu k
  let F (z : ℤ × ℤ) := Real.exp (-(c/2) * Real.sqrt (d * momentumNorm
    (x - rgIntegerDisplacement z)))
  let H := (A*2*Real.exp (c*Real.sqrt Real.pi))*P*d^3
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hF : Summable F ∧ (∑' z, F z) ≤ B/d^2 := by
    have h := hcount d hd hdπ x
    have hneg (z : ℤ × ℤ) : F (-z) = Real.exp (-(c/2) * Real.sqrt (d *
        momentumNorm (((z.1 : ℝ), (z.2 : ℝ)) + x))) := by
      have he : x - rgIntegerDisplacement (-z) = rgIntegerDisplacement z + x := by
        ext <;> simp [rgIntegerDisplacement] <;> ring
      dsimp only [F]
      rw [he]
      rfl
    refine ⟨(Equiv.neg (ℤ × ℤ)).summable_iff.mp ?_, ?_⟩
    · change Summable (fun z : ℤ × ℤ => F (-z))
      simp_rw [hneg]
      exact h.1
    · refine ((Equiv.neg (ℤ × ℤ)).tsum_eq F).symm.trans_le ?_
      change (∑' z : ℤ × ℤ, F (-z)) ≤ _
      simp_rw [hneg]
      exact h.2
  have hpoint (z : ℤ × ℤ) :
      referenceUV_steinerEdgeWeight κ (r • x) (r • rgIntegerDisplacement z) *
        ‖k (x - rgIntegerDisplacement z) - k (x - rgIntegerDisplacement z+u)‖ ≤ H * F z := by
    let y := x - rgIntegerDisplacement z
    let v := d * momentumNorm y
    have hv : 0 ≤ v := mul_nonneg hd.le (momentumNorm_nonneg _)
    have hdist : dist (r • x) (r • rgIntegerDisplacement z) ≤ v := by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
      exact (mul_le_mul_of_nonneg_left (momentumProductNorm_le y) hr).trans
        (mul_le_mul_of_nonneg_right hrd (momentumNorm_nonneg _))
    have hweight : referenceUV_steinerEdgeWeight κ (r • x) (r • rgIntegerDisplacement z) ≤
        P * Real.exp ((c/2)*Real.sqrt v) := by
      unfold referenceUV_steinerEdgeWeight
      have hp := (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + dist
        (r • x) (r • rgIntegerDisplacement z)) (add_le_add_right hdist 1) 2).trans (hpoly v hv)
      have he : Real.exp (2*κ*Real.sqrt (dist (r • x) (r • rgIntegerDisplacement z))) ≤
          Real.exp ((c/4) * Real.sqrt v) := by
        apply Real.exp_le_exp.mpr
        exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdist) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
      refine (mul_le_mul hp he (Real.exp_nonneg _) (by positivity)).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have hu' : d * momentumNorm u ≤ Real.pi := calc
      _ ≤ (Real.pi/2) * 2 := mul_le_mul hdπ hu (momentumNorm_nonneg _) (by positivity)
      _ = _ := by ring
    have hdiff : ‖k y - k (y+u)‖ ≤
        (A*d^3 * 2 * Real.exp (c * Real.sqrt Real.pi))*Real.exp (-c*Real.sqrt v) := by
      rw [norm_sub_rev]
      refine (hK d hd y u).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity))
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu') hc.le))
        (Real.exp_nonneg _) (by positivity)
    refine (mul_le_mul hweight hdiff (norm_nonneg _) (by positivity)).trans_eq ?_
    dsimp only [H, F, v, y]
    rw [show P * Real.exp (c / 2 * Real.sqrt (d * momentumNorm (x - rgIntegerDisplacement z))) *
        (A*d^3*2*Real.exp (c*Real.sqrt Real.pi) *
          Real.exp (-c*Real.sqrt (d*momentumNorm (x - rgIntegerDisplacement z)))) =
        ((A*2*Real.exp (c*Real.sqrt Real.pi))*P*d^3) *
          (Real.exp (c/2*Real.sqrt (d*momentumNorm (x - rgIntegerDisplacement z))) *
            Real.exp (-c*Real.sqrt (d*momentumNorm (x - rgIntegerDisplacement z)))) by ring,
      ← Real.exp_add]
    congr 2
    ring
  calc
    _ ≤ ∑' z, ENNReal.ofReal (H * F z) := by
      apply ENNReal.tsum_le_tsum
      intro z
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by unfold referenceUV_steinerEdgeWeight; positivity)]
      exact ENNReal.ofReal_le_ofReal (hpoint z)
    _ = ENNReal.ofReal (H * ∑' z, F z) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg hH (Real.exp_nonneg _))
        (hF.1.mul_left H), tsum_mul_left]
    _ ≤ ENNReal.ofReal (H*(B/d^2)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hF.2 hH)
    _ = _ := by
      congr 1
      dsimp only [H,C]
      field_simp
  

/-- Choose a lattice site in the unit square containing the position. -/
@[expose] noncomputable def nativeJetFloorSite (x : ℝ × ℝ) : ℤ × ℤ :=
  (⌊x.1⌋, ⌊x.2⌋)

theorem nativeJetFloorSite_measurable : Measurable nativeJetFloorSite :=
  (Int.measurable_floor.comp measurable_fst).prodMk
    (Int.measurable_floor.comp measurable_snd)

private theorem nativeJetFloorSite_dist_le (x : ℝ × ℝ) :
    ‖x - rgIntegerDisplacement (nativeJetFloorSite x)‖ ≤ 1 := by
  rw [Prod.norm_def, max_le_iff]
  exact ⟨by
      change ‖x.1 - (⌊x.1⌋ : ℝ)‖ ≤ 1
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      linarith [Int.lt_floor_add_one x.1], by
      change ‖x.2 - (⌊x.2⌋ : ℝ)‖ ≤ 1
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      linarith [Int.lt_floor_add_one x.2]⟩

/-- The exact site-corrected sampler admits a common per-leg constant
below the connected-order threshold at sufficiently small plateaux.
Both the two diameter moments and the spatial exponential are kept. -/
theorem exists_nativeJetSiteCorrectedSampler_small_weight :
    ∃ κ₀ δ : ℝ, 0 < κ₀ ∧ 0 < δ ∧
      ∀ (G : AdaptedInfraredCutoffData) (j : ℕ),
        let d := jetEnlargedSamplingRadius G j
        d ≤ δ →
        ∀ (r κ : ℝ), 0 ≤ r → r ≤ d → 0 ≤ κ → κ ≤ κ₀ →
        ∀ x : ℝ × ℝ,
          (∑' z, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
            (r • x) (r • rgIntegerDisplacement z)) *
            ‖nativeJetSiteCorrectedSampler G j nativeJetFloorSite x z‖ₑ) ≤ 4/3 := by
  obtain ⟨C,κ₀,hC,hκ₀,H⟩ := nativeJetF54_sampling_realDifference_weight_le
  let E (t : ℝ) := (1+t)^2*Real.exp (2*κ₀*Real.sqrt t) + C*t
  have hE : Continuous E := by unfold E; fun_prop
  have hlim : Filter.Tendsto E (nhds (0 : ℝ)) (nhds (1 : ℝ)) := by
    have he : E 0 = 1 := by norm_num [E]
    rw [← he]
    exact hE.continuousAt
  have hevent : ∀ᶠ t : ℝ in nhds 0, E t < 4/3 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 4/3))
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp hevent
  refine ⟨κ₀,δ/2,hκ₀,half_pos hδ,?_⟩
  intro G j d hdδ r κ hr hrd hκ hκcap x
  obtain ⟨hd, hdπ⟩ := jetEnlargedSamplingRadius_valid_of_adaptedCutoff G j
  let v := rgIntegerDisplacement (nativeJetFloorSite x)
  have hu : momentumNorm (v-x) ≤ 2 := calc
    _ ≤ Real.sqrt 2 * ‖v-x‖ := momentumNorm_le_sqrt_two_mul_productNorm _
    _ ≤ Real.sqrt 2 * 1 := mul_le_mul_of_nonneg_left
      (by rw [norm_sub_rev]; exact nativeJetFloorSite_dist_le x) (Real.sqrt_nonneg _)
    _ ≤ 2 := by rw [mul_one]; exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hdist : dist (r • x) (r • v) ≤ d := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    exact (mul_le_of_le_one_right hr (nativeJetFloorSite_dist_le x)).trans hrd
  have hEdge : referenceUV_steinerEdgeWeight κ (r • x) (r • v) ≤
      (1+d)^2 * Real.exp (2*κ₀*Real.sqrt d) := by
    unfold referenceUV_steinerEdgeWeight
    apply mul_le_mul _ _ (Real.exp_nonneg _) (by positivity)
    · exact pow_le_pow_left₀ (by positivity) (add_le_add_right hdist 1) _
    · apply Real.exp_le_exp.mpr
      gcongr
  have hF := H d r κ hd (by dsimp [d]; linarith) hr hrd hκ hκcap x (v-x) hu
  have hdiff : (let k := (jetF54SamplingKernel G).kernel G.shell j
      ∑' z, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
        (r • x) (r • rgIntegerDisplacement z)) *
        ‖k (x - rgIntegerDisplacement z) - k (v - rgIntegerDisplacement z)‖ₑ) ≤
      ENNReal.ofReal (C*d) := by
    have he (z : ℤ × ℤ) : x - rgIntegerDisplacement z + (v-x) = v - rgIntegerDisplacement z := by abel
    simpa only [he, o4Ward_f54Sampling_kernel_apply G j] using hF
  have hbound := nativeJetSiteCorrectedSampler_weight_le_of_difference G j nativeJetFloorSite
    x r κ (ENNReal.ofReal (C*d)) hdiff
  refine hbound.trans ((add_le_add (ENNReal.ofReal_le_ofReal hEdge) le_rfl).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), show (4/3 : ℝ≥0∞) =
    ENNReal.ofReal (4/3) by norm_num [ENNReal.ofReal_div_of_pos]]
  apply ENNReal.ofReal_le_ofReal
  exact (hsmall (show dist d 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos hd]; linarith)).le

/-- The plateau constraint of the site-corrected sampler holds past one
depth chosen uniformly over the admissible adapted charts. -/
theorem exists_nativeJetSiteCorrectedSampler_uniformDepth :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ J : ℕ, ∀ (G : AdaptedInfraredCutoffData) (j : ℕ), J ≤ j →
      ∀ (r κ : ℝ), 0 ≤ r → r ≤ jetEnlargedSamplingRadius G j →
        0 ≤ κ → κ ≤ κ₀ → ∀ x : ℝ × ℝ,
        (∑' z, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
          (r • x) (r • rgIntegerDisplacement z)) *
          ‖nativeJetSiteCorrectedSampler G j nativeJetFloorSite x z‖ₑ) ≤ 4/3 := by
  obtain ⟨κ₀, δ, hκ₀, hδ, H⟩ := exists_nativeJetSiteCorrectedSampler_small_weight
  have ht : Filter.Tendsto (fun j : ℕ => (Real.pi/2) * (1/2 : ℝ)^j) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).const_mul
        (Real.pi/2)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
  refine ⟨κ₀, hκ₀, J, fun G j hj => H G j ?_⟩
  have hplateau : jetEnlargedSamplingRadius G j =
      jetEnlargedSamplingRadius G 0 * (1/2 : ℝ)^j := by
    unfold jetEnlargedSamplingRadius infraredScale
    rw [pow_zero, div_one, div_pow, one_pow]
    ring
  rw [hplateau]
  have hzero := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff G 0).2
  exact (mul_le_mul_of_nonneg_right (show jetEnlargedSamplingRadius G 0 ≤ Real.pi/2 by linarith)
    (by positivity)).trans (hJ j hj).le

/-- The corrected sampler's explicit row cost fits the connected-order
reserve at the field-divisor guard used by the lattice carry estimate. -/
theorem exists_nativeJetSiteCorrectedSampler_degree (Γ : ℝ) :
    ∃ ρ > (0 : ℝ), ∀ ζ : ℂ, ‖ζ‖ ≤ 17/16 →
      (4/3 : ℝ) * (ρ * Real.sqrt (‖ζ‖/2)) + 4 * Real.sqrt Γ ≤ ρ := by
  apply exists_nativeJetConnected_degree_of_reconstruction (by norm_num)
  have hs : Real.sqrt ((17/16 : ℝ)/2) < 3/4 := by
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

/-- In the mapped square chart only the difference part of the
site-corrected sampler pays for the chart distortion. At the chosen
lattice site the edge weight tends uniformly to one. -/
theorem exists_nativeJetSiteCorrectedSampler_chartWeight
    (A : ℝ) (hA : 1 ≤ A) :
    ∃ κ₀ δ : ℝ, 0 < κ₀ ∧ 0 < δ ∧
      ∀ (G : AdaptedInfraredCutoffData) (j : ℕ),
        let d := jetEnlargedSamplingRadius G j
        d ≤ δ →
        ∀ (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (r κ : ℝ),
          (∀ x, ‖r • e x‖ ≤ A * ‖d • x‖) → 0 ≤ κ → κ ≤ κ₀ →
          ∀ x : ℝ × ℝ,
            (∑' z, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
              (r • e x) (r • e (rgIntegerDisplacement z))) *
              ‖nativeJetSiteCorrectedSampler G j nativeJetFloorSite x z‖ₑ) ≤ 4/3 := by
  obtain ⟨C,κ₁,hC,hκ₁,H⟩ := nativeJetF54_sampling_realDifference_weight_le
  let κ₀ := κ₁ / Real.sqrt A
  have hAs : 0 < Real.sqrt A := Real.sqrt_pos.mpr (zero_lt_one.trans_le hA)
  have hκ₀ : 0 < κ₀ := div_pos hκ₁ hAs
  let E (t : ℝ) := (1+A*t)^2*Real.exp (2*κ₀*Real.sqrt (A*t)) + A^2*(C*t)
  have hE : Continuous E := by unfold E; fun_prop
  have hlim : Filter.Tendsto E (nhds (0 : ℝ)) (nhds (1 : ℝ)) := by
    have he : E 0 = 1 := by norm_num [E]
    rw [← he]
    exact hE.continuousAt
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp
    (hlim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 4/3)))
  refine ⟨κ₀,δ/2,hκ₀,half_pos hδ,?_⟩
  intro G j d hdδ e r κ hScale hκ hκcap x
  obtain ⟨hd, hdπ⟩ := jetEnlargedSamplingRadius_valid_of_adaptedCutoff G j
  let v := nativeJetFloorSite x
  let y := rgIntegerDisplacement v
  let k := (jetF54SamplingKernel G).kernel G.shell j
  let W (z : ℤ × ℤ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
    (r • e x) (r • e (rgIntegerDisplacement z)))
  let D (z : ℤ × ℤ) := k (x - rgIntegerDisplacement z) - k (y - rgIntegerDisplacement z)
  have hDist (w : ℝ × ℝ) : dist (r • e x) (r • e w) ≤ A * dist (d • x) (d • w) := by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, ← map_sub, ← smul_sub]
    exact hScale _
  have hExp (t a : ℝ) (h : a ≤ A*t) :
      Real.exp (2*κ*Real.sqrt a) ≤ Real.exp (2*(Real.sqrt A*κ)*Real.sqrt t) := by
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (show 0 ≤ 2*κ by positivity)
    rw [Real.sqrt_mul (zero_le_one.trans hA)] at hh
    linarith only [hh, show 2*κ*(Real.sqrt A*Real.sqrt t) =
      2*(Real.sqrt A*κ)*Real.sqrt t by ring]
  have hEw (w : ℝ × ℝ) : referenceUV_steinerEdgeWeight κ (r • e x) (r • e w) ≤
      A^2 * referenceUV_steinerEdgeWeight (Real.sqrt A * κ) (d • x) (d • w) := by
    let t := dist (d • x) (d • w)
    have hs := hDist w
    unfold referenceUV_steinerEdgeWeight
    change _ ≤ A^2*((1+t)^2 * Real.exp (2*(Real.sqrt A*κ)*Real.sqrt t))
    have hpoly := pow_le_pow_left₀ (show 0 ≤ 1 + dist (r • e x) (r • e w) by positivity)
      (show 1 + dist (r • e x) (r • e w) ≤ A*(1+t) by linarith) 2
    exact (mul_le_mul hpoly (hExp _ _ hs) (Real.exp_nonneg _) (by positivity)).trans_eq (by ring)
  have hκ' : Real.sqrt A * κ ≤ κ₁ := by
    calc
      _ ≤ Real.sqrt A * κ₀ := mul_le_mul_of_nonneg_left hκcap hAs.le
      _ = _ := by rw [mul_comm]; exact div_mul_cancel₀ _ hAs.ne'
  have hu : momentumNorm (y-x) ≤ 2 := calc
    _ ≤ Real.sqrt 2 * ‖y-x‖ := momentumNorm_le_sqrt_two_mul_productNorm _
    _ ≤ Real.sqrt 2 * 1 := mul_le_mul_of_nonneg_left
      (by rw [norm_sub_rev]; exact nativeJetFloorSite_dist_le x) (Real.sqrt_nonneg _)
    _ ≤ 2 := by rw [mul_one]; exact (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hF := H d d (Real.sqrt A * κ) hd (by dsimp [d]; linarith) hd.le le_rfl
    (by positivity) hκ' x (y-x) hu
  have hdiff : (∑' z, W z * ‖D z‖ₑ) ≤ ENNReal.ofReal (A^2*(C*d)) := by
    have he (z : ℤ × ℤ) : x - rgIntegerDisplacement z + (y-x) = y - rgIntegerDisplacement z := by abel
    simp_rw [he] at hF
    calc
      _ ≤ ∑' z, ENNReal.ofReal (A^2) *
          (ENNReal.ofReal (referenceUV_steinerEdgeWeight (Real.sqrt A*κ)
            (d • x) (d • rgIntegerDisplacement z)) * ‖D z‖ₑ) := by
        apply ENNReal.tsum_le_tsum
        intro z
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hEw _)) le_rfl
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (by positivity)]
        apply mul_le_mul' le_rfl
        simpa only [D, k, o4Ward_f54Sampling_kernel_apply G j] using hF
  have hDiag : W v ≤ ENNReal.ofReal ((1+A*d)^2*Real.exp (2*κ₀*Real.sqrt (A*d))) := by
    have hd' : dist (d • x) (d • y) ≤ d := by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
      exact mul_le_of_le_one_right hd.le (nativeJetFloorSite_dist_le x)
    have hw := (hDist y).trans (mul_le_mul_of_nonneg_left hd' (zero_le_one.trans hA))
    apply ENNReal.ofReal_le_ofReal
    unfold referenceUV_steinerEdgeWeight
    apply mul_le_mul _ _ (Real.exp_nonneg _) (by positivity)
    · exact pow_le_pow_left₀ (by positivity) (add_le_add_right hw 1) _
    · apply Real.exp_le_exp.mpr
      gcongr
  classical
  change (∑' z, W z * ‖nativeJetSiteCorrectedSampler G j nativeJetFloorSite x z‖ₑ) ≤ _
  calc
    _ ≤ (∑' z : ℤ × ℤ, ((if z = v then W v else 0) + W z * ‖D z‖ₑ)) := by
      apply ENNReal.tsum_le_tsum
      intro z
      refine (mul_le_mul' le_rfl (enorm_add_le (if z = v then 1 else 0) (D z))).trans_eq ?_
      rw [mul_add]
      by_cases hz : z = v
      · subst z
        simp
      · simp [hz]
    _ ≤ ENNReal.ofReal ((1+A*d)^2*Real.exp (2*κ₀*Real.sqrt (A*d))) +
        ENNReal.ofReal (A^2*(C*d)) := by
      rw [ENNReal.tsum_add, tsum_ite_eq]
      exact add_le_add hDiag hdiff
    _ ≤ 4/3 := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), show (4/3 : ℝ≥0∞) =
        ENNReal.ofReal (4/3) by norm_num [ENNReal.ofReal_div_of_pos]]
      apply ENNReal.ofReal_le_ofReal
      exact (hsmall (show dist d 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos hd]; linarith)).le

private theorem siteCorrectedSampler_measurable
    (G : AdaptedInfraredCutoffData) (j : ℕ)
    (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (z : ℤ × ℤ) :
    Measurable (fun x => nativeJetSiteCorrectedSampler G j nativeJetFloorSite (e.symm x) z) := by
  have hk := (jetF54SamplingKernel G).continuous G.shell j
  have he := e.symm.continuous.measurable
  have hs := nativeJetFloorSite_measurable.comp he
  have hAtom : Measurable (fun x : ℝ × ℝ => if z = nativeJetFloorSite (e.symm x) then (1 : ℂ) else 0) :=
    measurable_const.ite
      (by
        have heq : {x : ℝ × ℝ | z = nativeJetFloorSite (e.symm x)} =
            (nativeJetFloorSite ∘ e.symm) ⁻¹' {z} := by
          ext x
          simp [eq_comm]
        rw [heq]
        exact (measurableSet_singleton z).preimage hs) measurable_const
  unfold nativeJetSiteCorrectedSampler
  exact hAtom.add ((hk.measurable.comp (he.sub_const _)).sub
    (hk.measurable.comp (((measurable_of_countable rgIntegerDisplacement).comp hs).sub_const _)))

/-- The same corrected lattice row preserves the product of all
outgoing plane waves in the square chart. Derivative multipliers can
be taken outside these position tests. -/
theorem nativeJetSiteCorrectedSampler_chartPair_of_row_le {I : Type*} [Fintype I]
    (G : AdaptedInfraredCutoffData) (j : ℕ) (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (B : ℝ≥0) (hrow : ∀ x, (∑' z,
      ‖nativeJetSiteCorrectedSampler G j nativeJetFloorSite x z‖ₑ) ≤ B)
    (q : I → ℝ × ℝ) (hq : ∀ i, ‖q i‖ ≤ jetEnlargedSamplingRadius G j)
    (U : VectorMeasure (I → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    let V := nativeJetReconstructRow (e ∘ rgIntegerDisplacement)
      (fun _ x z => nativeJetSiteCorrectedSampler G j nativeJetFloorSite (e.symm x) z) U
    let F (x : I → ℝ × ℝ) := ∏ i, o4WardSamplingPhase (q i) (e.symm (x i))
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; V]) =
      ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  intro V F
  refine nativeJetReconstructRow_pair_of_productTests _ _
    (fun _ => siteCorrectedSampler_measurable G j e) (fun _ => B) (fun _ x => hrow (e.symm x))
    (fun i x => o4WardSamplingPhase (q i) (e.symm x))
    (fun i => (o4WardSamplingPhase_continuous (q i)).measurable.comp e.symm.continuous.measurable)
    (fun i x => o4WardSamplingPhase_norm (q i) (e.symm x)) ?_ U
  intro i x
  simpa only [Function.comp_apply, e.symm_apply_apply] using
    hasSum_nativeJetSiteCorrectedSampler_planeWave G j nativeJetFloorSite (e.symm x) (q i) (hq i)

/-- In a chart with a small outgoing plateau, reconstruct every signed
connected coefficient in one step. The degree and spatial weights in
the estimate are the same for every row of the family. -/
theorem exists_nativeJetLatticeConnected_pretrim_of_envelope
    (A Γ : ℝ) (hA : 1 ≤ A) :
    ∃ κ₀ δ ρ : ℝ, 0 < κ₀ ∧ 0 < δ ∧ 0 < ρ ∧
      (∀ ζ : ℂ, ‖ζ‖ ≤ 17/16 →
        (4/3 : ℝ) * (ρ * Real.sqrt (‖ζ‖/2)) + 4 * Real.sqrt Γ ≤ ρ) ∧
      ∀ (G : AdaptedInfraredCutoffData) (j : ℕ),
        let d := jetEnlargedSamplingRadius G j
        d ≤ δ →
        ∀ (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (R T κ : ℝ) [Fact (0 < R*T)], 0 < R →
          (∀ x, ‖R • e x‖ ≤ A * ‖d • x‖) → 0 ≤ κ → κ ≤ κ₀ →
          ∀ {I : Type} {m : ℕ} (f : I → ℕ),
            (∀ l, Even (f l)) → (∀ l, Nonempty (Fin (f l) ⊕ Fin m)) →
            ∀ (dirs : ∀ l, Fin (f l) → List (Fin 2)) (ζ : ℂ)
              (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ) (D : ℝ≥0∞),
              let a := (4/3 : ℝ) * (ρ * Real.sqrt (‖ζ‖/2))
              let site := e ∘ rgIntegerDisplacement
              let V l := ζ^(f l/2) • nativeJetReconstructRow site
                (fun _ x z => nativeJetSiteCorrectedSampler G j nativeJetFloorSite (e.symm x) z) (U l)
              (∑' l, ENNReal.ofReal ((a*Real.sqrt R)^(f l) *
                R^(ordinaryJetOrder (dirs l)+m)) *
                  ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U l).variation) ≤
                    ENNReal.ofReal (R^2) * D →
              (∑' l, nativeJetMass T κ ρ (R/2) R (dirs l) (V l)) ≤ 4 * (4/3 : ℝ≥0∞)^m * D ∧
              ∀ l E, MeasurableSet E →
                Disjoint E (Set.range (fun z : (Fin (f l) ⊕ Fin m) → ℤ × ℤ => site ∘ z)) →
                V l E = 0 := by
  obtain ⟨κ₀,δ,hκ₀,hδ,H⟩ := exists_nativeJetSiteCorrectedSampler_chartWeight A hA
  obtain ⟨ρ,hρ,hReserve⟩ := exists_nativeJetSiteCorrectedSampler_degree Γ
  refine ⟨κ₀,δ,ρ,hκ₀,hδ,hρ,hReserve,?_⟩
  intro G j d hd e R T κ _ hR hScale hκ hκcap I m f hf hSlots dirs ζ U D a site V hBudget
  let B : ℝ≥0 := 4/3
  have hBreal : (B : ℝ) = 4/3 := by norm_num [B]
  have hBenn : (B : ℝ≥0∞) = 4/3 := by norm_num [B, ENNReal.coe_div]
  let P (x : ℝ × ℝ) (z : ℤ × ℤ) :=
    nativeJetSiteCorrectedSampler G j nativeJetFloorSite (e.symm x) z
  have hm (z) : Measurable (fun x => P x z) := siteCorrectedSampler_measurable G j e z
  have hrow (x : ℝ × ℝ) : (∑' z, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
      (R • x) (R • site z)) * ‖P x z‖ₑ) ≤ B := by
    rw [hBenn]
    simpa only [e.apply_symm_apply, site, P, Function.comp_apply] using H G j hd e R κ hScale hκ hκcap (e.symm x)
  let V₀ (l : I) := nativeJetReconstructRow site (fun _ => P) (U l)
  have hWeight (l : I) :
      (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(V₀ l).variation) ≤
        (B : ℝ≥0∞)^(f l) * (B : ℝ≥0∞)^m *
          ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U l).variation := by
    letI := hSlots l
    have H := nativeJetReconstructRow_weight_le T κ R hκ site (fun _ => P)
      (fun _ => hm) (fun _ => B) (fun _ => hrow) (U l)
    simpa only [V₀, Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, pow_add] using H
  constructor
  · simpa only [V, V₀, P, hBreal, hBenn] using
      nativeJetMass_pretrim_family_le_of_reconstruction f hf T κ ρ R hρ.le hR ζ B B dirs U V₀
        hWeight D (by simpa only [hBreal] using hBudget)
  · intro l E hE hdisj
    change (ζ^(f l/2) • V₀ l) E = 0
    rw [smul_apply, nativeJetReconstructRow_apply_eq_zero_of_disjoint _ _ _ E hE hdisj, smul_zero]

/-- Transfer the connected-series estimate for an aligned signed
difference through the same one-step lattice reconstruction on both
families. Fields keep their original degree weight, and the spatial
weight stays at the incoming radius on both sides of the estimate. -/
theorem exists_nativeJetLatticeConnected_pretrim_sub_of_envelope
    (A Γ : ℝ) (hA : 1 ≤ A) :
    ∃ κ₀ δ ρ : ℝ, 0 < κ₀ ∧ 0 < δ ∧ 0 < ρ ∧
      (∀ ζ : ℂ, ‖ζ‖ ≤ 17/16 →
        (4/3 : ℝ) * (ρ * Real.sqrt (‖ζ‖/2)) + 4 * Real.sqrt Γ ≤ ρ) ∧
      ∀ (G : AdaptedInfraredCutoffData) (j : ℕ),
        let d := jetEnlargedSamplingRadius G j
        d ≤ δ →
        ∀ (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (R T κ : ℝ) [Fact (0 < R*T)], 0 < R →
          (∀ x, ‖R • e x‖ ≤ A * ‖d • x‖) → 0 ≤ κ → κ ≤ κ₀ →
          ∀ {I : Type} {m : ℕ} (f : I → ℕ),
          (∀ l, Even (f l)) → (∀ l, Nonempty (Fin (f l) ⊕ Fin m)) →
          ∀ (dirs : ∀ l, Fin (f l) → List (Fin 2)) (ζ : ℂ)
            (U V : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ)
            [∀ l, IsFiniteMeasure (U l).variation] [∀ l, IsFiniteMeasure (V l).variation],
            (∀ l, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U l).variation) < ⊤) →
            (∀ l, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(V l).variation) < ⊤) →
            ∀ D : ℝ≥0∞,
              let a := (4/3 : ℝ) * (ρ * Real.sqrt (‖ζ‖/2))
              let lift (W : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ) l :=
                ζ^(f l/2) • nativeJetReconstructRow (e ∘ rgIntegerDisplacement)
                  (fun _ x z => nativeJetSiteCorrectedSampler G j nativeJetFloorSite (e.symm x) z) (W l)
              (∑' l, ENNReal.ofReal ((a*Real.sqrt R)^(f l) *
                R^(ordinaryJetOrder (dirs l)+m)) *
                  ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U l - V l).variation) ≤
                    ENNReal.ofReal (R^2) * D →
              (∑' l, nativeJetMass T κ ρ (R/2) R (dirs l) (lift U l - lift V l)) ≤
                4 * (4/3 : ℝ≥0∞)^m * D := by
  obtain ⟨κ₁, δ₁, ρ, hκ₁, hδ₁, hρ, hReserve, H⟩ :=
    exists_nativeJetLatticeConnected_pretrim_of_envelope A Γ hA
  obtain ⟨κ₂, δ₂, hκ₂, hδ₂, hRow⟩ := exists_nativeJetSiteCorrectedSampler_chartWeight A hA
  refine ⟨min κ₁ κ₂, min δ₁ δ₂, ρ, lt_min hκ₁ hκ₂, lt_min hδ₁ hδ₂, hρ, hReserve, ?_⟩
  intro G j d hd e R T κ _ hR hScale hκ hκcap I m f hEven hSlots dirs ζ U V _ _
    hU hV D a lift hBudget
  let P (x : ℝ × ℝ) (z : ℤ × ℤ) :=
    nativeJetSiteCorrectedSampler G j nativeJetFloorSite (e.symm x) z
  let B : ℝ≥0 := 4/3
  have hB : (B : ℝ≥0∞) = 4/3 := by norm_num [B, ENNReal.coe_div]
  have hrow (x : ℝ × ℝ) : (∑' z, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
      (R • x) (R • e (rgIntegerDisplacement z))) * ‖P x z‖ₑ) ≤ B := by
    rw [hB]
    simpa only [P, e.apply_symm_apply] using
      hRow G j (hd.trans (min_le_right _ _)) e R κ hScale hκ
        (hκcap.trans (min_le_right _ _)) (e.symm x)
  have hSub (l : I) : lift U l - lift V l = lift (fun l => U l - V l) l := by
    letI := hSlots l
    change ζ^(f l/2) • nativeJetReconstructRow _ (fun _ => P) (U l) -
      ζ^(f l/2) • nativeJetReconstructRow _ (fun _ => P) (V l) = _
    rw [← smul_sub, nativeJetReconstructRow_sub_of_weightedMass T κ R hκ
      (e ∘ rgIntegerDisplacement) (fun _ => P)
      (fun _ => siteCorrectedSampler_measurable G j e) (fun _ => B) (fun _ => hrow)
      (U l) (V l) (hU l) (hV l)]
  simp_rw [hSub]
  exact (H G j (hd.trans (min_le_left _ _)) e R T κ hR hScale hκ
    (hκcap.trans (min_le_left _ _)) f hEven hSlots dirs ζ (fun l => U l - V l) D hBudget).1

end TiltedIsing.Impl.Reference.Packet7R1
