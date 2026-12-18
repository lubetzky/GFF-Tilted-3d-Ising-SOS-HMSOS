-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShortImage
import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSamplingBound
import TiltedIsing.Impl.RG.JetKernelTaylorJetAddition
import TiltedIsing.Impl.RG.JetKernelSymbolContinuity
import TiltedIsing.Impl.RG.FirstIntegrationFastMajorant
import Mathlib.Tactic

/-! # Pointwise shell decay from the existing weighted line control

The differentiated shell is already band limited. Reproducing it with
the Gevrey sampling kernel converts the weighted lattice L¹ cost
into the pointwise bound at the correct scale power.
-/

public section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- The pointwise evaluation costs the weighted input mass times the
square of the sampling radius. This estimate also holds between sites. -/
theorem JetLowFunction.norm_value_le_weighted_lattice
    {R : ℝ} {α : Fin 4} (φ : JetLowFunction R α)
    (d s κ c C a : ℝ) (hd : 0 < d) (hs : 0 < s) (hsd : s ≤ d)
    (hR : R ≤ d) (hchart : 2 * d < Real.pi)
    (hc : 0 ≤ c) (hκ : 2 * c ≤ κ) (hca : c ≤ a) (hC : 0 ≤ C)
    (hdec : ∀ x : ℝ × ℝ, ‖shellInverseFourierInterpolation (jetCircularSamplingCutoff d) x‖ ≤
      C * d ^ 2 * Real.exp (-a * Real.sqrt (d * momentumNorm x)))
    (hφ : Summable (fun x : ℤ × ℤ => ‖φ.value (jetShellSite x)‖ *
      jetKernelOneStepLineWeight κ s x)) (z : ℂ) :
    ‖φ.value z‖ ≤ C * d ^ 2 * Real.exp (-c * Real.sqrt (s * ‖z‖)) *
      ∑' x : ℤ × ℤ, ‖φ.value (jetShellSite x)‖ * jetKernelOneStepLineWeight κ s x := by
  have hh := φ.jet_sampling_circularRadius hd hR hchart JetMultiIndex.zero z
  rw [φ.jet_zero] at hh
  let K (x : ℤ × ℤ) := shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
    ((z.re, z.im) - rgIntegerDisplacement x)
  have hsum : HasSum (fun x : ℤ × ℤ => K x * φ.value (jetShellSite x)) (φ.value z) := by
    apply (finTwoArrowEquiv ℤ).hasSum_iff.mp
    convert hh using 1 <;> rfl
  let M := C * d ^ 2 * Real.exp (-c * Real.sqrt (s * ‖z‖))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hpoint (x : ℤ × ℤ) :
      ‖K x * φ.value (jetShellSite x)‖ ≤
        M * (‖φ.value (jetShellSite x)‖ * jetKernelOneStepLineWeight κ s x) := by
    let y := rgIntegerDisplacement x
    let u := (z.re, z.im) - y
    have hz : ‖z‖ ≤ momentumNorm u + momentumNorm y := by
      rw [← jetKernelOneStep_momentumNorm]
      exact (show (z.re, z.im) = u + y by dsimp [u]; abel) ▸
        firstIntegration_momentumNorm_add_le u y
    have hy : Real.sqrt (s * momentumNorm y) ≤ 2 * Real.sqrt (s * ‖y‖) := by
      have htwo : Real.sqrt 2 ≤ (2 : ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
      have hle : momentumNorm y ≤ 4 * ‖y‖ :=
        (momentumNorm_le_sqrt_two_mul_productNorm y).trans
          (mul_le_mul_of_nonneg_right (htwo.trans (by norm_num)) (norm_nonneg _))
      have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hle hs.le)
      rw [show s * (4 * ‖y‖) = 4 * (s * ‖y‖) by ring, Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)),
        show Real.sqrt 4 = 2 by norm_num] at h
      exact h
    have hroot : Real.sqrt (s * ‖z‖) ≤
        Real.sqrt (d * momentumNorm u) + 2 * Real.sqrt (s * ‖y‖) := by
      calc
        _ ≤ Real.sqrt (s * (momentumNorm u + momentumNorm y)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hz hs.le)
        _ ≤ Real.sqrt (s * momentumNorm u) + Real.sqrt (s * momentumNorm y) := by
          rw [mul_add]
          have hu0 := mul_nonneg hs.le (momentumNorm_nonneg u)
          have hy0 := mul_nonneg hs.le (momentumNorm_nonneg y)
          apply (Real.sqrt_le_left (by positivity)).mpr
          nlinarith only [Real.sq_sqrt hu0, Real.sq_sqrt hy0,
            mul_nonneg (Real.sqrt_nonneg (s * momentumNorm u))
              (Real.sqrt_nonneg (s * momentumNorm y))]
        _ ≤ _ := add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hsd
          (momentumNorm_nonneg _))) hy
    have he : Real.exp (-a * Real.sqrt (d * momentumNorm u)) ≤
        Real.exp (-c * Real.sqrt (s * ‖z‖)) * jetKernelOneStepLineWeight κ s x := by
      rw [jetKernelOneStepLineWeight, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul_of_nonneg_left hroot hc
      have h2 := mul_le_mul_of_nonneg_right hca (Real.sqrt_nonneg (d * momentumNorm u))
      have h3 := mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg (s * ‖y‖))
      dsimp only [y] at *
      nlinarith
    rw [norm_mul]
    calc
      _ ≤ (C * d ^ 2 * Real.exp (-a * Real.sqrt (d * momentumNorm u))) *
          ‖φ.value (jetShellSite x)‖ :=
        mul_le_mul_of_nonneg_right (hdec u) (norm_nonneg _)
      _ ≤ M * (‖φ.value (jetShellSite x)‖ * jetKernelOneStepLineWeight κ s x) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
          (norm_nonneg _)).trans_eq (by dsimp [M]; ring)
  have h := hφ.mul_left M
  have habs := h.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  rw [← hsum.tsum_eq]
  exact (norm_tsum_le_tsum_norm habs).trans
    ((habs.tsum_le_tsum hpoint h).trans_eq tsum_mul_left)

/-- A compact supported angular symbol gives a low function equal to
its actual continuous inverse Fourier interpolation. -/
theorem jetShell_symbol_lowFunction
    (R : ℝ) (m : ℝ × ℝ → ℂ) (hm : Continuous m)
    (hsupp : ∀ q : ℂ, m (q.re, q.im) ≠ 0 → ‖q‖ ≤ R) :
    ∃ φ : JetLowFunction R 0,
      ∀ x : ℝ × ℝ, φ.value ⟨x.1, x.2⟩ = shellInverseFourierInterpolation m x := by
  let S := Metric.closedBall (0 : ℂ) R
  let f := jetShellInverseDensity 1 m
  have hS : IsCompact S := isCompact_closedBall _ _
  have hf : Continuous f := by
    unfold f jetShellInverseDensity
    fun_prop
  let φ : JetLowFunction R 0 :=
    { spectralMeasure := volume.restrict S
      finite := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
      density := f
      density_integrable := hf.continuousOn.integrableOn_compact hS
      support := by
        filter_upwards [ae_restrict_mem hS.measurableSet] with q hq
        simpa only [S, Metric.mem_closedBall, dist_zero_right] using hq }
  refine ⟨φ, fun x => ?_⟩
  rw [φ.value_eq_integral_phase]
  change (∫ q in S, _) = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · unfold shellInverseFourierInterpolation
    rw [← Measure.volume_eq_prod, ← Complex.volume_preserving_equiv_real_prod.integral_comp
      Complex.measurableEquivRealProd.measurableEmbedding, ← integral_smul]
    apply integral_congr_ae
    filter_upwards with q
    simp only [jetLabelSign, Fin.val_zero, Nat.zero_mod, ite_true, one_mul,
      Complex.inner, Complex.measurableEquivRealProd_apply, momentumPairing, φ, f,
      jetShellInverseDensity, Complex.real_smul, Complex.ofReal_inv]
    simp [Complex.mul_re]
    ring
  · intro q hq
    have hzero : m (q.re, q.im) = 0 := by
      by_contra h
      exact hq (by simpa [S, Metric.mem_closedBall, dist_zero_right] using hsupp q h)
    simp [φ, f, jetShellInverseDensity, hzero]

/-- The source (G1) differentiated line control gives the correct
pointwise decay for every shell under the same chart margin. -/
theorem sourceRGShellBounds_pointwise_of_sampling
    (D : AdaptedInfraredCutoffData) (κ : ℝ) (hκ : 0 < κ) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
    ∀ (k : ℕ) (c₁ cΓ : ℝ) (g : Fin 2 → (ℝ × ℝ) → ℂ),
      ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
      SourceRGShellBounds D k κ c₁ cΓ g →
      ∀ (w : Fin 2) (m m' : JetMultiIndex) (x : ℝ × ℝ),
      let s := infraredScale D.shell k
      ‖shellInverseFourierInterpolation (jetShellJetSymbol w (g w) m m') x‖ ≤
        (A * c₁) * s ^ (1 + m.order + m'.order) *
          Real.exp (-a * Real.sqrt (s * momentumNorm x)) := by
  obtain ⟨C, c, hC, hc, hdec⟩ := jetCircularSampling_decay
  let L := max 1 ‖jetAdaptedMomentumInverse D‖
  have hL : 1 ≤ L := le_max_left _ _
  have hp : 0 < L := by linarith
  let a := min (κ / 2) c
  have ha : 0 < a := lt_min (by positivity) hc
  have haκ : 2 * a ≤ κ := by linarith [min_le_left (κ / 2) c]
  refine ⟨C * (2 * L) ^ 2, a, by positivity, ha, ?_⟩
  intro k c₁ cΓ g hmargin hg w m m' x s
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hc₁ : 0 < c₁ := S.line_pos
  let d := jetEnlargedSamplingRadius D k
  obtain ⟨hd, hchart⟩ := jetEnlargedSamplingRadius_chart D k hmargin
  have he : d = 2 * L * s := by dsimp [d, L, s, jetEnlargedSamplingRadius]; ring
  have hsd : s ≤ d := by
    rw [he]
    exact le_mul_of_one_le_left hs.le (by linarith)
  let f := jetShellJetSymbol w (g w) m m'
  have hf : Continuous f := (((jetLegMultiplier_contDiff _ _).mul
    (jetLegMultiplier_contDiff _ _)).mul (contDiff_infty.mpr (hg.2 w))).continuous
  have hsupport (q : ℂ) (hq : f (q.re, q.im) ≠ 0) : ‖q‖ ≤ d := by
    have hqg : g w (q.re, q.im) ≠ 0 := by
      intro hz
      exact hq (by simp [f, jetShellJetSymbol, hz])
    exact (jetShell_adaptedAnnulus_le_lowRadius D le_rfl q (hg.1.1 w hqg)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨φ, hφ⟩ := jetShell_symbol_lowFunction d f hf hsupport
  have hl (y : ℤ × ℤ) :
      (sourceRGShellPairing D g).value ((jetBlackLabel w, m), y) ((jetWhiteLabel w, m'), 0) =
        φ.value (jetShellSite y) := by
    have hf' : (sourceRGShellPairing D g).value ((jetBlackLabel w, m), y)
        ((jetWhiteLabel w, m'), 0) =
        jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (g u)) m m' w y := by
      fin_cases w <;> simp [sourceRGShellPairing, jetKernelOneStepShellPairingData,
        jetKernelOneStepShellPairing, jetBlackLabel, jetWhiteLabel, infraredLabelFlavor]
    rw [hf', jetShellJetSymbol_inverse]
    exact (hφ (y.1, y.2)).symm
  have hsum := S.line_summable (jetBlackLabel w, m) (jetWhiteLabel w, m')
  have hbound : (∑' y : ℤ × ℤ, ‖φ.value (jetShellSite y)‖ *
      jetKernelOneStepLineWeight κ s y) ≤ c₁ * s ^ (m.order + m'.order) / s := by
    simpa only [hl] using S.line_bound (jetBlackLabel w, m) (jetWhiteLabel w, m')
  simp_rw [hl] at hsum
  let z : ℂ := ⟨x.1, x.2⟩
  have h := φ.norm_value_le_weighted_lattice d s κ a C c hd hs hsd le_rfl hchart
    ha.le haκ (min_le_right _ _) hC.le (hdec d hd) hsum z
  rw [show φ.value z = shellInverseFourierInterpolation f x from hφ x] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_)
  rw [he, ← jetKernelOneStep_momentumNorm z]
  rw [show 1 + m.order + m'.order = (m.order + m'.order) + 1 by omega, pow_succ]
  field_simp
  ring

/-- The actual differentiated running shell has a short-lift image
defect with the original scale prefactor and uniform positive reserve. -/
theorem sourceRGShellBounds_shortImage_le
    (D : AdaptedInfraredCutoffData) (κ b cstar : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hc : 0 < cstar) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
    ∀ (Γ : AddSubgroup (ℤ × ℤ)) (P : InfraredTorusPeriodBasis Γ) (N : ℝ), 0 < N →
      (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
      ∀ (τ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖τ z‖ = 1) →
      ∀ (k : ℕ) (c₁ cΓ : ℝ) (g : Fin 2 → (ℝ × ℝ) → ℂ),
        ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
        SourceRGShellBounds D k κ c₁ cΓ g →
        cstar ≤ N * infraredScale D.shell k →
        ∀ (w : Fin 2) (m m' : JetMultiIndex) (x : ℤ × ℤ),
          momentumNorm (x.1, x.2) ≤ b * N / 4 →
          let s := infraredScale D.shell k
          let f := jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (g u)) m m' w
          ‖infraredTorusImageCovariance Γ τ f x - f x‖ ≤
            A * c₁ * s ^ (1 + m.order + m'.order) * Real.exp (-a * Real.sqrt (N * s)) := by
  obtain ⟨C, c, hC, hc', hdec⟩ := sourceRGShellBounds_pointwise_of_sampling D κ hκ
  obtain ⟨K, hK, himage⟩ := infraredTorus_short_image_difference_le c b cstar hc' hb hc
  refine ⟨K * C, c / 2 * Real.sqrt (3 * b / 4), mul_pos hK hC, by positivity, ?_⟩
  intro Γ P N hN hlower τ hτ k c₁ cΓ g hm hg hstop w m m' x hx s f
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hc₁ : 0 < c₁ := S.line_pos
  let F := shellInverseFourierInterpolation (jetShellJetSymbol w (g w) m m')
  have hf : f = fun z => F (z.1, z.2) := funext (jetShellJetSymbol_inverse g w m m')
  rw [hf]
  exact (himage Γ P N s ((C * c₁) * s ^ (1 + m.order + m'.order))
    hN hs (by positivity) hstop hlower τ hτ F (hdec k c₁ cΓ g hm hg w m m') x hx).trans_eq
    (by ring)

end TiltedIsing.Impl.RG
