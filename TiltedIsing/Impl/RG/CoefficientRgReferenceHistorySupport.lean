-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceShellSupport
public import TiltedIsing.Impl.RG.CriticalFlowComplexShellInterpolation
import TiltedIsing.Impl.RG.CoefficientRgCurvaturePathInput
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryFinite
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import Mathlib.Tactic

/-! # Exact momentum conservation along the sampled reference history -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- At a common activity radius, the actual reference input at
every prefix and its unrescaled Gaussian output both have exact
momentum support on that prefix's enlarged carrier. Each previous
output is normalized and trimmed with its own shell and history.
The local counterterm and the remainder preserve support on
the closed plateau (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; §5.4.1 [`sec:infrared-scales`]). -/
theorem coefficientRgComplexReferenceMomentumSupport_uniform_of_shellBounds
    {κ₀ c₁ cΓ : ℝ} (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ r > 0, ∀ (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j : ℕ) (e : ℝ),
      let g := criticalComplexShells D z true
      let _ : JetSamplingKernel := jetF54SamplingKernel D
      let G := sourceRGIntegration D g
      let H := criticalComplexCurvatureHistory l z j
      let I := JetKernel.zero D.shell.p
      0 ≤ e → e ≤ r → (∀ k ≤ j, ‖l k‖ ≤ e) → (∀ k ≤ j, ‖z k‖ ≤ 1 / 96) →
      (∀ k ≤ j, SourceRGShellBounds D k κ₀ c₁ cΓ (g k)) →
      (∀ k ≤ j, (G.flowInput D.shell H I k).ExactMomentumSupport
        (jetEnlargedSamplingRadius D k)) ∧
      (criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l) I z true j).ExactMomentumSupport
        (jetEnlargedSamplingRadius D j) := by
  obtain ⟨κ, ρ, r₀, M, hκ, hκ₀', hρ, hr₀, hM, hreserve, hbudget⟩ :=
    coefficientRgSampledQuarticInput_normAt_le_of_shellControl hκ₀ hc₁ hcΓ
  refine ⟨min r₀ (cΓ / (c₁ * M)), lt_min hr₀ (div_pos hcΓ (mul_pos hc₁ hM)), ?_⟩
  intro D l z j e g sampling G H I he her hl hz hS
  let _ : JetSamplingKernel := sampling
  let s := infraredScale D.shell
  let R := jetEnlargedSamplingRadius D
  let Q k := sourceRGShellPairing D (g k)
  let V k := G.flowInput D.shell H I k
  let L k := JetKernel.localize D.shell.p (s k) (H.localCoefficients k)
  have hρ' := zero_lt_one.trans_le hρ
  have hs (k : ℕ) : 0 < s k := div_pos D.shell.dStar.property (by positivity)
  have hsmall : c₁ / cΓ * (M * e) ≤ 1 := by
    calc
      _ ≤ c₁ / cΓ * (M * (cΓ / (c₁ * M))) := by
        gcongr
        exact her.trans (min_le_right _ _)
      _ = 1 := by field_simp
  have hres (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) :
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    refine le_trans ?_ (hreserve ζ hζ)
    gcongr
    linarith
  have hζ (k : ℕ) (hk : k < j) : ‖H.normalization k - 1‖ ≤ 1 / 96 := by
    simpa [H, criticalComplexCurvatureHistory, hk] using hz (k + 1) (Nat.succ_le_of_lt hk)
  have hcontrol (k : ℕ) (hk : k ≤ j) :
      Nonempty (JetKernelTreeShellControl (Q k) κ (s k) c₁ cΓ) := by
    obtain ⟨T⟩ := (hS k hk).1.2
    exact coefficientRgReferenceTreeControl_of_smallerWeight T hκ.le hκ₀'
  have hV (k : ℕ) (hk : k ≤ j) : (V k).normAt κ ρ (s k) ≤ ENNReal.ofReal (M * e) := by
    let P := criticalComplexCurvatureHistory l z k
    have hnormal (i : ℕ) (hi : i < k) : H.normalization i = P.normalization i := by
      simp [H, P, criticalComplexCurvatureHistory, hi, hi.trans_le hk]
    have hp := canonicalIrrelevantFlow_congr_prefix D.shell I (g := Q) (g' := Q)
      (H := H) (H' := P) k (fun _ _ => rfl) (fun _ _ => rfl) hnormal
    change (((jetKernelCanonicalIntegration Q).flowInput D.shell H I k).normAt κ ρ (s k)) ≤ _
    rw [JetKernelIntegration.flowInput, hp]
    exact hbudget D l z k Q e he (her.trans (min_le_left _ _))
      (fun i hi => hl i (hi.trans hk)) (fun i hi => hz i (hi.trans hk))
      (fun i hi => (hS i (hi.le.trans hk)).1.2)
  have hL (k : ℕ) : (L k).ExactMomentumSupport (R k) :=
    JetKernel.localize_exactMomentumSupport D k (s k) (H.localCoefficients k)
  have hLF (k : ℕ) : (L k).FiniteAt κ ρ (s k) :=
    JetKernel.localize_finiteAt D.shell.p κ ρ (s k) (H.localCoefficients k)
  have hstep (k : ℕ) (hk : k ≤ j) (hVsupp : (V k).ExactMomentumSupport (R k)) :
      (sourceRGGaussianStep D g k (V k)).ExactMomentumSupport (R k) := by
    obtain ⟨T⟩ := hcontrol k hk
    exact sourceRGGaussianStep_reference_exactMomentumSupport_of_shellControl D z k
      ((hz k hk).trans_lt (by norm_num)) hκ hρ' T (hres 1 (by simp))
      (V k) (mul_nonneg hM.le he) hsmall (hV k hk) hVsupp
  have hVs (k : ℕ) (hk : k ≤ j) : (V k).ExactMomentumSupport (R k) := by
    induction k with
    | zero =>
      have hzero : I.trim D.shell 0 = JetKernel.zero D.shell.p :=
        I.trim_eq_zero_of_onsite_quadratic_zeroJets (fun _ _ _ _ => rfl)
          (fun _ _ _ h => absurd rfl h) D.shell 0
      have heq : V 0 = L 0 := by
        apply JetKernel.ext_value
        funext n a y
        change (L 0).value n a y + (I.trim D.shell 0).value n a y = (L 0).value n a y
        rw [hzero]
        exact add_zero _
      rw [heq]
      exact hL 0
    | succ k ih =>
      have hk' : k ≤ j := Nat.le_trans (Nat.le_succ k) hk
      have hkj := Nat.lt_of_succ_le hk
      let U := (sourceRGGaussianStep D g k (V k)).normalize (H.normalization k)
      let T := U.trim D.shell (k + 1)
      have hTU : V (k + 1) = (L (k + 1)).add T := rfl
      have hTF : T.FiniteAt κ ρ (s (k + 1)) := by
        have hVf : (V (k + 1)).FiniteAt κ ρ (s (k + 1)) :=
          (hV (k + 1) hk).trans_lt ENNReal.ofReal_lt_top
        have h := hVf.add ((hLF (k + 1)).smul (-1)) (hs (k + 1)).le
        suffices T = (V (k + 1)).add ((L (k + 1)).smul (-1)) by rwa [this]
        apply JetKernel.ext_value
        funext n a y
        rw [hTU]
        change T.value n a y = (L (k + 1)).value n a y + T.value n a y +
          -1 * (L (k + 1)).value n a y
        ring
      have hUF : U.FiniteAt κ ρ (s (k + 1)) := by
        obtain ⟨S⟩ := hcontrol k hk'
        exact sourceRGGaussianStep_normalize_finiteAt_of_shellControl D g k hρ' S _
          (hζ k hkj) (hres _ (hζ k hkj)) _ (mul_nonneg hM.le he) hsmall (hV k hk')
      have hUs : U.ExactMomentumSupport (R (k + 1)) :=
        ((hstep k hk' (ih hk')).normalize _).mono
          (coefficientRgReferenceEnlargedSamplingRadius_succ_lt D k).le
      have hTs : T.ExactMomentumSupport (R (k + 1)) :=
        hUs.sampledTrim_of_finiteAt D (k + 1) hκ hρ' hUF hTF
      rw [hTU]
      exact (hL (k + 1)).add hTs (hLF (k + 1)) hTF hκ.le hρ' (hs (k + 1))
  exact ⟨hVs, hstep j le_rfl (hVs j le_rfl)⟩

end TiltedIsing.Impl.RG
