-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellGram
public import TiltedIsing.Impl.RG.CoefficientRgShellControlGevrey
import all TiltedIsing.Impl.RG.InfraredAdaptedCutoffCovariance
import TiltedIsing.Impl.RG.FirstIntegrationFastMajorant
import TiltedIsing.Impl.RG.InfraredExternalCutoffProfile
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellLineBound
import TiltedIsing.Impl.RG.InfraredTorusImageTranslation
import Mathlib.Tactic

/-! # A Taylor difference on an internal contraction line -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped ContDiff

private theorem sampledLine_shiftedDecay (s c : ℝ) (hs : 0 < s) (hc : 0 ≤ c)
    (x v : ℝ × ℝ) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Real.exp (-c * Real.sqrt (s * momentumNorm (x + t • v))) ≤
      Real.exp (c * Real.sqrt (s * momentumNorm v)) *
        Real.exp (-c * Real.sqrt (s * momentumNorm x)) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hv : momentumNorm (-(t • v)) ≤ momentumNorm v := by
    have he : momentumNorm (-(t • v)) = t * momentumNorm v := by
      unfold momentumNorm
      simp only [Prod.fst_neg, Prod.snd_neg, neg_sq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [show (t * v.1) ^ 2 + (t * v.2) ^ 2 = t ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.1]
    exact he.trans_le (mul_le_of_le_one_left (momentumNorm_nonneg _) ht.2)
  have htri := firstIntegration_momentumNorm_add_le (x + t • v) (-(t • v))
  rw [add_neg_cancel_right] at htri
  have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (htri.trans (add_le_add_right hv _)) hs.le)
  let u := s * momentumNorm (x + t • v)
  let w := s * momentumNorm v
  have hu : 0 ≤ u := mul_nonneg hs.le (momentumNorm_nonneg _)
  have hw : 0 ≤ w := mul_nonneg hs.le (momentumNorm_nonneg _)
  have hroot : Real.sqrt (u + w) ≤ Real.sqrt u + Real.sqrt w := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    nlinarith [Real.sq_sqrt (add_nonneg hu hw), Real.sq_sqrt hu, Real.sq_sqrt hw,
      mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg w)]
  rw [mul_add] at h
  have hscale := mul_le_mul_of_nonneg_left (h.trans hroot) hc
  dsimp only [u, w] at hscale
  linarith

private theorem sampledLine_spatialDifference_le
    {f : ℝ × ℝ → ℂ} (hf : Differentiable ℝ f)
    (s A c : ℝ) (hs : 0 < s) (hA : 0 ≤ A) (hc : 0 ≤ c)
    (hX : ∀ x, ‖shellPartialX f x‖ ≤ A * Real.exp (-c * Real.sqrt (s * momentumNorm x)))
    (hY : ∀ x, ‖shellPartialY f x‖ ≤ A * Real.exp (-c * Real.sqrt (s * momentumNorm x)))
    (x v : ℝ × ℝ) :
    ‖f (x + v) - f x‖ ≤
      (2 * A * momentumNorm v * Real.exp (c * Real.sqrt (s * momentumNorm v))) *
        Real.exp (-c * Real.sqrt (s * momentumNorm x)) := by
  let z (t : ℝ) := x + t • v
  have hz (t : ℝ) : HasDerivAt z v t := by
    simpa only [z, id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have hdf (t : ℝ) : HasDerivAt (fun t => f (z t)) (fderiv ℝ f (z t) v) t :=
    ((hf (z t)).hasFDerivAt.comp_hasDerivAt t (hz t))
  have hbound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖fderiv ℝ f (z t) v‖ ≤
        (2 * A * momentumNorm v * Real.exp (c * Real.sqrt (s * momentumNorm v))) *
          Real.exp (-c * Real.sqrt (s * momentumNorm x)) := by
    have he : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
    have hnorm : ‖v‖ ≤ momentumNorm v := infraredExternal_productNorm_le_momentumNorm v
    have h₁ : ‖v.1‖ ≤ momentumNorm v := (norm_fst_le v).trans hnorm
    have h₂ : ‖v.2‖ ≤ momentumNorm v := (norm_snd_le v).trans hnorm
    have hsplit : fderiv ℝ f (z t) v =
        v.1 • shellPartialX f (z t) + v.2 • shellPartialY f (z t) := by
      change _ = v.1 • fderiv ℝ f (z t) (1, 0) + v.2 • fderiv ℝ f (z t) (0, 1)
      conv_lhs => rw [he]
      simp only [map_add, map_smul]
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    calc
      _ ≤ momentumNorm v * (A * Real.exp (-c * Real.sqrt (s * momentumNorm (z t)))) +
          momentumNorm v * (A * Real.exp (-c * Real.sqrt (s * momentumNorm (z t)))) :=
        add_le_add (mul_le_mul h₁ (hX _) (norm_nonneg _) (momentumNorm_nonneg _))
          (mul_le_mul h₂ (hY _) (norm_nonneg _) (momentumNorm_nonneg _))
      _ = 2 * A * momentumNorm v * Real.exp (-c * Real.sqrt (s * momentumNorm (z t))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (sampledLine_shiftedDecay s c hs hc x v t ht)
        (mul_nonneg (by positivity : 0 ≤ 2 * A) (momentumNorm_nonneg _))).trans_eq (by ring)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t => f (z t))
    (fun t _ => (hdf t).hasDerivWithinAt) (fun t ht => hbound t ⟨ht.1, ht.2.le⟩)
  simpa [z] using h

private theorem sampledLine_spatialDerivative
    {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (a b : ℕ) :
    let f := shellMultiPartial (shellInverseFourierInterpolation g) (a, b)
    Differentiable ℝ f ∧
      shellPartialX f = shellMultiPartial (shellInverseFourierInterpolation g) (a + 1, b) ∧
      shellPartialY f = shellMultiPartial (shellInverseFourierInterpolation g) (a, b + 1) := by
  intro f
  have he : f = shellInverseFourierInterpolation (fun q => infraredMomentumPower a b q * g q) :=
    shellInverseFourierInterpolation_multiPartial hg hc a b
  have hd := (infraredMomentumPower_contDiff a b).mul hg
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    exact (shellInverseFourierInterpolation_contDiff_of_smooth_compact _ hd hc.mul_left).differentiable
      (by simp)
  · rw [he, shellInverseFourierInterpolation_multiPartial hg hc]
    funext x
    unfold shellPartialX
    rw [shellInverseFourierInterpolation_directional hd.continuous hc.mul_left]
    congr 1
    funext q
    simp only [infraredMomentumPower, momentumPairing, mul_one, mul_zero, add_zero, pow_succ]
    ring
  · rw [he, shellInverseFourierInterpolation_multiPartial hg hc]
    funext x
    unfold shellPartialY
    rw [shellInverseFourierInterpolation_directional hd.continuous hc.mul_left]
    congr 1
    funext q
    simp only [infraredMomentumPower, momentumPairing, mul_one, mul_zero, zero_add, pow_succ]
    ring

private theorem sampledLine_pointwiseDerivative_of_jets
    (R A B : ℝ) (hR : 0 < R) (hA : 0 < A) (hB : 0 < B) (a b : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (D : AdaptedInfraredCutoffData), adaptedRescaledSupportRadius D ≤ R →
      ∀ (j : ℕ) (g : ℝ × ℝ → ℂ), ContDiff ℝ ∞ g →
        Function.support g ⊆ adaptedInfraredMomentumAnnulus D j →
        let s := infraredScale D.shell j
        ShellRescaledGevreyJets g s A B →
        ∀ x, ‖shellMultiPartial (shellInverseFourierInterpolation g) (a, b) x‖ ≤
          C * s ^ (1 + (a + b)) * Real.exp (-c * Real.sqrt (s * momentumNorm x)) := by
  obtain ⟨C, c, hC, hc, hdec⟩ := shellRescaled_momentumPower_uniform_fourier_decay
    R A B hR hA hB a b
  refine ⟨((2 * Real.pi) ^ 2)⁻¹ * C, c / Real.sqrt (2 * Real.pi * Real.sqrt 2),
    by positivity, by positivity, ?_⟩
  intro D hR' j g hg hsupp s hjets x
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  rw [shellInverseFourierInterpolation_multiPartial_rescaled hg
    (hasCompactSupport_of_support_adaptedAnnulus D j hsupp) s hs]
  exact infrared_scaledInverse_bound hC hc
    (hdec (shellRescaledMultiplier g s) (shellRescaledMultiplier_contDiff hg s)
      ((shellRescaledMultiplier_support_ball D j hsupp).trans (Metric.closedBall_subset_closedBall hR'))
      hjets) s hs _ x

private theorem sampledLine_imageDifference
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (f : ℤ × ℤ → ℂ) (hf : Summable (fun x => ‖f x‖))
    (x v : ℤ × ℤ) :
    infraredTorusImageCovariance Γ τ f (x + v) - infraredTorusImageCovariance Γ τ f x =
      infraredTorusImageCovariance Γ τ (fun z => f (z + v) - f z) x := by
  simp only [infraredTorusImageCovariance_eq_image_sum, mul_sub]
  rw [Summable.tsum_sub]
  · congr 1
    apply tsum_congr
    intro γ
    rw [add_right_comm x γ.val v]
  · apply Summable.of_norm
    simp only [norm_mul, hτ, one_mul]
    exact hf.comp_injective (fun a b h => Subtype.ext (add_left_cancel (add_right_cancel h)))
  · apply Summable.of_norm
    simp only [norm_mul, hτ, one_mul]
    exact hf.comp_injective (fun a b h => Subtype.ext (add_left_cancel h))

/-- See the proof of Lemma 5.47 [`lem:one-insertion-rg`]. The actual shifted-grid contraction of the
Taylor difference of an insertion leg has one first-moment gain.
The factor `(τ v)⁻¹` removes the change of periodic gauge along the
displacement. The spatial weight of that displacement is available
from the incoming anchored row. Common upper bounds on the rescaled
support radius and the initial scale, together with the rescaled Gevrey
bounds, fix the constants before the adapted chart, shell, torus, twist
and displacement. -/
theorem witnessEndpoint_sampledInternalLineDifference_le_of_uniformRescaledJets
    (R S A B : ℝ) (hR : 0 < R) (hS : 0 < S) (hA : 0 < A) (hB : 0 < B)
    (m m' : JetMultiIndex) (cMax : ℝ) (hcMax : 0 < cMax) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c ≤ cMax ∧
      ∀ (D : AdaptedInfraredCutoffData), adaptedRescaledSupportRadius D ≤ R → D.shell.dStar.val ≤ S →
      ∀ (j : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ) (κ c₁ cΓ : ℝ),
        SourceRGShellBounds D j κ c₁ cΓ g →
        jetWickAdaptedRadius D j < Real.pi →
        ∀ w : Fin 2, ContDiff ℝ ∞ (g w) →
          Function.support (g w) ⊆ adaptedInfraredMomentumAnnulus D j →
          let s := infraredScale D.shell j
          ShellRescaledGevreyJets (g w) s A B →
          ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
            (τ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖τ x‖ = 1) →
            ∀ v : ℤ × ℤ,
              let G := finiteVolumeJetGaugeShell Γ τ (g w) w m m'
              let d := momentumNorm (rgIntegerDisplacement v)
              (∑ q : (ℤ × ℤ) ⧸ Γ, ‖(τ v)⁻¹ * G (q + (v : (ℤ × ℤ) ⧸ Γ)) - G q‖ *
                Real.exp ((c / 2) * Real.sqrt (s * finiteVolumeJetDistance Γ q))) ≤
                C * s ^ (m.order + m'.order) * d * Real.exp (c * Real.sqrt (s * d)) := by
  classical
  let a := m.val 0 + m'.val 0
  let b := m.val 1 + m'.val 1
  obtain ⟨C₁, c₁', hC₁, hc₁, hX⟩ := sampledLine_pointwiseDerivative_of_jets R A B hR hA hB (a + 1) b
  obtain ⟨C₂, c₂', hC₂, hc₂, hY⟩ := sampledLine_pointwiseDerivative_of_jets R A B hR hA hB a (b + 1)
  let c := min cMax (min c₁' c₂')
  have hc : 0 < c := lt_min hcMax (lt_min hc₁ hc₂)
  have hcX : c ≤ c₁' := (min_le_right _ _).trans (min_le_left _ _)
  have hcY : c ≤ c₂' := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨K, hK, hlat⟩ := infraredWeightedL1_le_of_decay c S hc hS
  refine ⟨K * (2 * max C₁ C₂), c, by positivity, hc, min_le_left _ _, ?_⟩
  intro D hR' hS' j g κ c₁ cΓ hg hm w hw hsupp s hj Γ _ τ hτ v G d
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let F := shellMultiPartial (shellInverseFourierInterpolation (g w)) (a, b)
  let f := jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (g u)) m m' w
  have hcompact := hasCompactSupport_of_support_adaptedAnnulus D j hsupp
  obtain ⟨hF, hFx, hFy⟩ := sampledLine_spatialDerivative hw hcompact a b
  change Differentiable ℝ F at hF
  have hab : a + b = m.order + m'.order := by
    simp only [a, b, JetMultiIndex.order, Fin.sum_univ_two]
    omega
  let M := max C₁ C₂ * s ^ (2 + (a + b))
  have hM : 0 ≤ M := mul_nonneg (hC₁.le.trans (le_max_left _ _)) (by positivity)
  have hmono (ci Ci : ℝ) (hci : c ≤ ci) (hCi : Ci ≤ max C₁ C₂) (x : ℝ × ℝ) :
      Ci * s ^ (2 + (a + b)) * Real.exp (-ci * Real.sqrt (s * momentumNorm x)) ≤
        M * Real.exp (-c * Real.sqrt (s * momentumNorm x)) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_right hCi (by positivity)) _ (Real.exp_pos _).le hM
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hci) (Real.sqrt_nonneg _))
  have hDX (x : ℝ × ℝ) : ‖shellPartialX F x‖ ≤ M * Real.exp (-c * Real.sqrt (s * momentumNorm x)) := by
    rw [hFx]
    exact (hX D hR' j (g w) hw hsupp hj x).trans (by
      rw [show 1 + (a + 1 + b) = 2 + (a + b) by omega]
      exact hmono _ _ hcX (le_max_left _ _) x)
  have hDY (x : ℝ × ℝ) : ‖shellPartialY F x‖ ≤ M * Real.exp (-c * Real.sqrt (s * momentumNorm x)) := by
    rw [hFy]
    exact (hY D hR' j (g w) hw hsupp hj x).trans (by
      rw [show 1 + (a + (b + 1)) = 2 + (a + b) by omega]
      exact hmono _ _ hcY (le_max_right _ _) x)
  let Δf (x : ℤ × ℤ) := f (x + v) - f x
  let amp := 2 * M * d * Real.exp (c * Real.sqrt (s * d))
  have hpoint (x : ℤ × ℤ) : ‖Δf x‖ ≤
      amp * Real.exp (-c * Real.sqrt (s * momentumNorm (x.1, x.2))) := by
    have he (z : ℤ × ℤ) : f z = (-1 : ℂ) ^ m'.order * F (rgIntegerDisplacement z) := by
      simpa only [one_mul] using jetShellMultiplierJets_eq_multiPartial g 1 w hw hcompact m m' z
    have ha : rgIntegerDisplacement (x + v) = rgIntegerDisplacement x + rgIntegerDisplacement v := by
      ext <;> simp [rgIntegerDisplacement, Int.cast_add]
    dsimp only [Δf]
    rw [he, he, ha, ← mul_sub, norm_mul]
    simp only [norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact sampledLine_spatialDifference_le hF s M c hs hM hc.le hDX hDY
      (rgIntegerDisplacement x) (rgIntegerDisplacement v)
  have hamp : 0 ≤ amp := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * M)
    (momentumNorm_nonneg _)) (Real.exp_pos _).le
  have hweighted := hlat s amp hs ((infraredScale_le_dStar D.shell j).trans hS') hamp Δf hpoint
  let W := jetKernelOneStepLineWeight (c / 2) s
  have hW (x : ℤ × ℤ) : W x ≤ Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) := by
    unfold W jetKernelOneStepLineWeight
    gcongr
    exact infraredExternal_productNorm_le_momentumNorm (rgIntegerDisplacement x)
  obtain ⟨S⟩ := hg.1.2
  have hsum := S.line_summable (jetBlackLabel w, m) (jetWhiteLabel w, m')
  have hfPair (x : ℤ × ℤ) :
      (sourceRGShellPairing D g).value ((jetBlackLabel w, m), x) ((jetWhiteLabel w, m'), 0) = f x := by
    fin_cases w <;> simp [sourceRGShellPairing, jetKernelOneStepShellPairingData,
      jetKernelOneStepShellPairing, jetBlackLabel, jetWhiteLabel, infraredLabelFlavor, f]
  simp_rw [hfPair] at hsum
  have hf : Summable (fun x => ‖f x‖) :=
    hsum.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg S.kappa_nonneg (Real.sqrt_nonneg _))))
  let Δτ (x : ℤ × ℤ) := τ x * Δf x
  have hnorm (x : ℤ × ℤ) : ‖Δτ x‖ = ‖Δf x‖ := by simp [Δτ, hτ]
  have hle (x : ℤ × ℤ) : ‖Δτ x‖ * W x ≤
      Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) * ‖Δf x‖ := by
    rw [hnorm, mul_comm]
    exact mul_le_mul_of_nonneg_right (hW x) (norm_nonneg _)
  have hΔτ : Summable fun x => ‖Δτ x‖ * W x :=
    hweighted.1.of_nonneg_of_le (fun _ => by unfold W jetKernelOneStepLineWeight; positivity) hle
  have hGauge (x : ℤ × ℤ) :
      G (x : (ℤ × ℤ) ⧸ Γ) = τ x * infraredTorusImageCovariance Γ τ f x := by
    unfold G finiteVolumeJetGaugeShell
    rw [sourceRGShellBounds_grid_eq_periodization Γ τ hτ D j κ c₁ cΓ g w m m' hm hg,
      ← infraredTorusImageCovariance_lift Γ τ]
    simp only [f, infraredTorusImageCovariance, ← mul_assoc, mul_inv_cancel₀ (τ.val_isUnit _).ne_zero,
      one_mul, infraredTorusImageEquiv_quotient]
  have hdiff (q : (ℤ × ℤ) ⧸ Γ) :
      (τ v)⁻¹ * G (q + (v : (ℤ × ℤ) ⧸ Γ)) - G q =
        infraredTwistedPeriodization Γ (fun _ => 1) Δτ q := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    rw [← QuotientAddGroup.mk_add, hGauge, hGauge, AddChar.map_add_eq_mul]
    rw [show (τ v)⁻¹ * ((τ x * τ v) * infraredTorusImageCovariance Γ τ f (x + v)) =
      τ x * infraredTorusImageCovariance Γ τ f (x + v) by
      field_simp [(τ.val_isUnit v).ne_zero]]
    rw [← mul_sub, sampledLine_imageDifference Γ τ hτ f hf x v, infraredTorusImageCovariance,
      ← mul_assoc, mul_inv_cancel₀ (τ.val_isUnit x).ne_zero, one_mul]
  simp_rw [hdiff]
  calc
    _ ≤ ∑' x, ‖Δτ x‖ * W x :=
      finiteVolumeJet_periodization_line_le Γ 1 (by simp) Δτ (c / 2) s (by positivity) hs.le hΔτ
    _ ≤ infraredWeightedL1 s c Δf := hΔτ.tsum_le_tsum hle hweighted.1
    _ ≤ K * amp / s ^ 2 := hweighted.2
    _ = _ := by
      dsimp only [amp, M]
      rw [pow_add, ← hab]
      field_simp

/-- Fixed-chart form of the weighted contraction estimate. The space
reserve remains selectable independently of the shell and the torus. -/
theorem witnessEndpoint_sampledInternalLineDifference_le_of_rescaledJets
    (D : AdaptedInfraredCutoffData) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (m m' : JetMultiIndex) (cMax : ℝ) (hcMax : 0 < cMax) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c ≤ cMax ∧
      ∀ (j : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ) (κ c₁ cΓ : ℝ),
        SourceRGShellBounds D j κ c₁ cΓ g →
        jetWickAdaptedRadius D j < Real.pi →
        ∀ w : Fin 2, ContDiff ℝ ∞ (g w) →
          Function.support (g w) ⊆ adaptedInfraredMomentumAnnulus D j →
          let s := infraredScale D.shell j
          ShellRescaledGevreyJets (g w) s A B →
          ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
            (τ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖τ x‖ = 1) →
            ∀ v : ℤ × ℤ,
              let G := finiteVolumeJetGaugeShell Γ τ (g w) w m m'
              let d := momentumNorm (rgIntegerDisplacement v)
              (∑ q : (ℤ × ℤ) ⧸ Γ, ‖(τ v)⁻¹ * G (q + (v : (ℤ × ℤ) ⧸ Γ)) - G q‖ *
                Real.exp ((c / 2) * Real.sqrt (s * finiteVolumeJetDistance Γ q))) ≤
                C * s ^ (m.order + m'.order) * d * Real.exp (c * Real.sqrt (s * d)) := by
  obtain ⟨C, c, hC, hc, hcMax', h⟩ := witnessEndpoint_sampledInternalLineDifference_le_of_uniformRescaledJets
    (adaptedRescaledSupportRadius D) D.shell.dStar.val A B
    (adaptedRescaledSupportRadius_pos D) D.shell.dStar.property hA hB m m' cMax hcMax
  exact ⟨C, c, hC, hc, hcMax', h D le_rfl le_rfl⟩

/-- The initial anchored exponential absorbs the internal line's
first moment and its change of spatial weight with one common constant
before the shell and displacement (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledInternalLine_displacement_le
    (a c S : ℝ) (ha : 0 < a) (hc : 0 ≤ c) (hS : 0 ≤ S) :
    ∀ (s d : ℝ), 0 ≤ s → s ≤ S → 0 ≤ d →
      d * Real.exp (c * Real.sqrt (s * d)) ≤
        ((2 / a) * Real.exp (c ^ 2 * S / (2 * a))) * Real.exp (a * d) := by
  intro s d hs hSs hd
  have hleft : d ≤ (2 / a) * Real.exp (a * d / 2) := by
    have h := Real.add_one_le_exp (a * d / 2)
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ ha).mpr (by linarith)
  have hsquare : c * Real.sqrt (s * d) ≤ a * d / 2 + c ^ 2 * S / (2 * a) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hs hd)]
    let U := a * d / 2
    let V := c ^ 2 * S / (2 * a)
    have hprod : 4 * U * V = c ^ 2 * (S * d) := by
      dsimp only [U, V]
      field_simp
      ring
    change c ^ 2 * (s * d) ≤ (U + V) ^ 2
    calc
      _ ≤ c ^ 2 * (S * d) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSs hd) (sq_nonneg _)
      _ = 4 * U * V := hprod.symm
      _ ≤ (U + V) ^ 2 := by nlinarith [sq_nonneg (U - V)]
  calc
    _ ≤ ((2 / a) * Real.exp (a * d / 2)) *
        Real.exp (a * d / 2 + c ^ 2 * S / (2 * a)) :=
      mul_le_mul hleft (Real.exp_le_exp.mpr hsquare) (Real.exp_pos _).le (by positivity)
    _ = _ := by
      simp only [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- A displacement created at scale `s₀` pays the relative scale
`s / s₀` when it is first contracted at the later scale `s`. The reserve
between the two spatial exponents absorbs the length without using the
size of the support (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledInternalLine_scaleRatio_le
    {c κ s s₀ d : ℝ} (hc : 0 ≤ c) (hcκ : c < κ) (hs : 0 ≤ s) (hs₀ : 0 < s₀)
    (hscale : s ≤ s₀) (hd : 0 ≤ d) :
    s * d * Real.exp (c * Real.sqrt (s * d)) ≤
      (2 / (κ - c) ^ 2) * (s / s₀) * Real.exp (κ * Real.sqrt (s₀ * d)) := by
  let r := Real.sqrt (s₀ * d)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hgap : 0 < κ - c := sub_pos.mpr hcκ
  have hmoment : s₀ * d ≤ (2 / (κ - c) ^ 2) * Real.exp ((κ - c) * r) := by
    have h := Real.pow_div_factorial_le_exp ((κ - c) * r) (mul_nonneg hgap.le hr) 2
    norm_num [Nat.factorial, mul_pow, r, Real.sq_sqrt (mul_nonneg hs₀.le hd)] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hgap)]
    linarith only [h]
  have hexp : Real.exp (c * Real.sqrt (s * d)) ≤ Real.exp (c * r) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hscale hd)) hc)
  calc
    _ = (s / s₀) * ((s₀ * d) * Real.exp (c * Real.sqrt (s * d))) := by field_simp
    _ ≤ (s / s₀) * (((2 / (κ - c) ^ 2) * Real.exp ((κ - c) * r)) * Real.exp (c * r)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hmoment hexp (Real.exp_pos _).le (by positivity))
        (div_nonneg hs hs₀.le)
    _ = _ := by
      rw [mul_assoc (2 / (κ - c) ^ 2), ← Real.exp_add]
      rw [show (κ - c) * r + c * r = κ * r by ring]
      ring

end TiltedIsing.Impl.Transfer
