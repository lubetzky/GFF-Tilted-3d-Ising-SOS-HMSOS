-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalTrimPhases
public import TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalRealChart
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryFinite
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory
import TiltedIsing.Impl.RG.CoefficientRgReferenceHistorySupport
import TiltedIsing.Impl.RG.CoefficientRgReferenceQuarticSymbolPhase
import TiltedIsing.Impl.RG.CoefficientRgCurvaturePathInput
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import Mathlib.Tactic

/-! # Adapted phase symmetry along the canonical reference histories -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

private theorem referenceSymbolPhaseAt_normalize
    {Q : ReferenceShellSymmetry} {D : AdaptedInfraredCutoffData} {j : ℕ}
    {K : JetKernel D.shell.p} (h : K.ReferenceSymbolPhaseAt Q D j) (a : ℂ) :
    (K.normalize a).ReferenceSymbolPhaseAt Q D j := by
  intro n α u hu hret
  simp only [JetKernel.symbol_normalize, h n α u hu hret]
  exact mul_left_comm _ _ _

private theorem referenceSymbolPhaseAt_mono
    {Q : ReferenceShellSymmetry} {D : AdaptedInfraredCutoffData} {j k : ℕ}
    {K : JetKernel D.shell.p} (hjk : j ≤ k) (h : K.ReferenceSymbolPhaseAt Q D j) :
    K.ReferenceSymbolPhaseAt Q D k := by
  intro n α u hu hret
  exact h n α u (fun i => (hu i).trans_le (mul_le_mul_of_nonneg_left
    (jetKernelOneStep_scale_antitone D.shell hjk) (by norm_num))) hret

private theorem referenceSymbolPhaseAt_localQuartic
    (D : AdaptedInfraredCutoffData) (j : ℕ) (c : ℂ) :
    let L := JetKernel.localize D.shell.p (infraredScale D.shell j) ⟨0, 0, c⟩
    L.ReferenceSymbolPhaseAt .quarterTurn D j ∧ L.ReferenceSymbolPhaseAt .reflection D j := by
  have hlocal : JetKernel.localize D.shell.p (infraredScale D.shell j) ⟨0, 0, c⟩ =
      jetLocalQuartic D.shell.p c := by
    apply JetKernel.ext_value
    funext N a x
    simp [JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic, JetKernel.onsite]
  dsimp only
  rw [hlocal]
  constructor
  · intro n α u _ _
    exact (jetLocalQuartic_symbol_adaptedPhases D.shell.p c (n + 1) α u _).1
  · intro n α u _ _
    exact (jetLocalQuartic_symbol_adaptedPhases D.shell.p c (n + 1) α u _).2

/-- Both adapted phases hold through every actual reference 
prefix, including the inherited kernels, at a common activity
radius. The output is the canonical unrescaled interaction before
the next Taylor subtraction (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]; §5.4.1 [`sec:infrared-scales`]). -/
theorem criticalComplexCanonicalUnrescaled_referenceSymbolPhases
    {κ₀ c₁ cΓ : ℝ} (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ (κ ρ r : ℝ), 0 < κ ∧ 0 < ρ ∧ 0 < r ∧
      ∀ (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j : ℕ) (e : ℝ),
        let g := criticalComplexShells D z true
        let U := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
          (JetKernel.zero D.shell.p) z true j
        0 ≤ e → e ≤ r → (∀ k ≤ j, ‖l k‖ ≤ e) → (∀ k ≤ j, ‖z k‖ ≤ 1 / 96) →
        (∀ k ≤ j, SourceRGShellBounds D k κ₀ c₁ cΓ (g k)) →
        U.FiniteAt κ ρ (infraredScale D.shell (j + 1)) ∧
          U.ReferenceSymbolPhaseAt .quarterTurn D j ∧ U.ReferenceSymbolPhaseAt .reflection D j := by
  obtain ⟨rE, hrE, hexact⟩ :=
    coefficientRgComplexReferenceMomentumSupport_uniform_of_shellBounds hκ₀ hc₁ hcΓ
  obtain ⟨κ, ρ, r, M, hκ, hκ₀', hρ, hr, hM, hreserve, hbudget⟩ :=
    coefficientRgSampledQuarticInput_normAt_le_of_shellControl hκ₀ hc₁ hcΓ
  refine ⟨κ, ρ, min rE (min r (cΓ / (c₁ * M))), hκ, zero_lt_one.trans_le hρ,
    lt_min hrE (lt_min hr (div_pos hcΓ (mul_pos hc₁ hM))), ?_⟩
  intro D l z j e g U he her hl hz hS
  let G := sourceRGIntegration D g
  let H := criticalComplexCurvatureHistory l z j
  let V k := @JetKernelIntegration.flowInput (jetF54SamplingKernel D) _ G D.shell H
    (JetKernel.zero D.shell.p) k
  let s := infraredScale D.shell
  have hpos k : 0 < s k := div_pos D.shell.dStar.property (by positivity)
  have hρ' := zero_lt_one.trans_le hρ
  have hres (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) :
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    refine le_trans ?_ (hreserve ζ hζ)
    gcongr
    linarith
  have hsmall : c₁ / cΓ * (M * e) ≤ 1 := by
    calc
      _ ≤ c₁ / cΓ * (M * (cΓ / (c₁ * M))) := by
        gcongr
        exact (her.trans (min_le_right _ _)).trans (min_le_right _ _)
      _ = 1 := by field_simp
  have hV (k : ℕ) (hk : k ≤ j) : (V k).normAt κ ρ (s k) ≤ ENNReal.ofReal (M * e) := by
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    let P i := sourceRGShellPairing D (g i)
    let H' := criticalComplexCurvatureHistory l z k
    have hp := canonicalIrrelevantFlow_congr_prefix D.shell (JetKernel.zero D.shell.p) k
      (g := P) (g' := P) (H := H) (H' := H') (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i hi => by simp [H, H', criticalComplexCurvatureHistory, hi, hi.trans_le hk])
    change (((jetKernelCanonicalIntegration P).flowInput D.shell H (JetKernel.zero D.shell.p) k).normAt
      κ ρ (s k)) ≤ _
    rw [JetKernelIntegration.flowInput, hp]
    exact hbudget D l z k P e he ((her.trans (min_le_right _ _)).trans (min_le_left _ _))
      (fun i hi => hl i (hi.trans hk)) (fun i hi => hz i (hi.trans hk))
      (fun i hi => (hS i (hi.le.trans hk)).1.2)
  have hE := (hexact D l z j e he (her.trans (min_le_left _ _)) hl hz hS).1
  have hF := (coefficientRgComplexReferenceFlavorNeutral D l z j).1
  have hT (k : ℕ) (hk : k ≤ j) :
      Nonempty (JetKernelTreeShellControl (sourceRGShellPairing D (g k)) κ (s k) c₁ cΓ) := by
    obtain ⟨T⟩ := (hS k hk).1.2
    exact coefficientRgReferenceTreeControl_of_smallerWeight T hκ.le hκ₀'
  have hstep (Q : ReferenceShellSymmetry) (k : ℕ) (hk : k ≤ j)
      (hp : (V k).ReferenceSymbolPhaseAt Q D k) :
      (sourceRGGaussianStep D g k (V k)).ReferenceSymbolPhaseAt Q D k := by
    obtain ⟨T⟩ := hT k hk
    exact sourceRGGaussianStep_referenceSymbolPhaseAt_of_shellControl Q D z k
      ((hz k hk).trans_lt (by norm_num)) hκ hρ' T (hres 1 (by simp)) _
      (mul_nonneg hM.le he) hsmall (hV k hk) (hE k hk) (hF k) hp
  have hfinite (k : ℕ) (hk : k ≤ j) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) :
      ((sourceRGGaussianStep D g k (V k)).normalize ζ).FiniteAt κ ρ (s (k + 1)) := by
    obtain ⟨T⟩ := hT k hk
    exact sourceRGGaussianStep_normalize_finiteAt_of_shellControl D g k hρ' T ζ hζ (hres ζ hζ)
      _ (mul_nonneg hM.le he) hsmall (hV k hk)
  have hlocal (k : ℕ) :
      let L := JetKernel.localize D.shell.p (s k) (H.localCoefficients k)
      L.ReferenceSymbolPhaseAt .quarterTurn D k ∧ L.ReferenceSymbolPhaseAt .reflection D k := by
    have hc : H.localCoefficients k = (⟨0, 0, l k⟩ : JetLocalCoefficients) := by
      simp [H, criticalComplexCurvatureHistory, criticalComplexPureHistory]
      rfl
    simp only [hc]
    exact referenceSymbolPhaseAt_localQuartic D k (l k)
  have hflow (k : ℕ) (hk : k ≤ j) :
      (V k).ReferenceSymbolPhaseAt .quarterTurn D k ∧
        (V k).ReferenceSymbolPhaseAt .reflection D k := by
    induction k with
    | zero =>
      have hzero : V 0 = JetKernel.localize D.shell.p (s 0) (H.localCoefficients 0) := by
        let _ : JetSamplingKernel := jetF54SamplingKernel D
        have hz := (JetKernel.zero D.shell.p).trim_eq_zero_of_onsite_quadratic_zeroJets
          (fun _ _ _ _ => rfl) (fun _ _ _ h => absurd rfl h) D.shell 0
        dsimp only [V, JetKernelIntegration.flowInput, JetKernelIntegration.irrelevantFlow]
        rw [hz]
        apply JetKernel.ext_value
        funext n a x
        exact add_zero _
      rw [hzero]
      exact hlocal 0
    | succ k ih =>
      have hk' := (Nat.le_succ k).trans hk
      let ζ : ℂ := 1 + z (k + 1)
      have hζ : ‖ζ - 1‖ ≤ 1 / 96 := by simpa [ζ] using hz (k + 1) hk
      have hnormEq : H.normalization k = ζ := by
        simp [H, ζ, criticalComplexCurvatureHistory, Nat.lt_of_succ_le hk]
      let W := (sourceRGGaussianStep D g k (V k)).normalize ζ
      let L := JetKernel.localize D.shell.p (s (k + 1)) (H.localCoefficients (k + 1))
      let I := @JetKernel.trim (jetF54SamplingKernel D) _ W D.shell (k + 1)
      have heq : V (k + 1) = L.add I := by
        dsimp only [V, JetKernelIntegration.flowInput, JetKernelIntegration.irrelevantFlow, L, I, W]
        rw [hnormEq]
        rfl
      have hLf : L.FiniteAt κ ρ (s (k + 1)) := JetKernel.localize_finiteAt _ _ _ _ _
      have hi : I = (V (k + 1)).add (L.smul (-1)) := by
        apply JetKernel.ext_value
        funext N b x
        rw [heq]
        change I.value N b x = L.value N b x + I.value N b x + -1 * L.value N b x
        ring
      have hIf : I.FiniteAt κ ρ (s (k + 1)) := by
        rw [hi]
        have hVf : (V (k + 1)).FiniteAt κ ρ (s (k + 1)) :=
          (hV (k + 1) hk).trans_lt ENNReal.ofReal_lt_top
        exact hVf.add (hLf.smul (-1)) (hpos _).le
      have hWf : W.FiniteAt κ ρ (s (k + 1)) := hfinite k hk' ζ hζ
      have hWfla : W.ReferenceFlavorNeutral := by
        intro n a x ha
        change ζ⁻¹ ^ (n / 2) * (sourceRGGaussianStep D g k (V k)).value n a x = 0
        rw [sourceRGGaussianStep_referenceFlavorNeutral D g k (hF k) n a x ha, mul_zero]
      have hpass (Q : ReferenceShellSymmetry) (hLp : L.ReferenceSymbolPhaseAt Q D (k + 1))
          (hVp : (V k).ReferenceSymbolPhaseAt Q D k) :
          (V (k + 1)).ReferenceSymbolPhaseAt Q D (k + 1) := by
        have hWp := referenceSymbolPhaseAt_mono (Nat.le_succ k)
          (referenceSymbolPhaseAt_normalize (hstep Q k hk' hVp) ζ)
        have hIp := hWp.trim hWfla hκ hρ' hWf hIf
        rw [heq]
        exact JetKernel.ReferenceSymbolPhaseAt.add hκ.le hρ' (hpos _) hLf hIf hLp hIp
      exact ⟨hpass _ (hlocal _).1 (ih hk').1, hpass _ (hlocal _).2 (ih hk').2⟩
  have hnorm : (sourceRGGaussianStep D g j (V j)).normalize 1 =
      sourceRGGaussianStep D g j (V j) := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize]
  have hf := hfinite j le_rfl 1 (by simp)
  rw [hnorm] at hf
  exact ⟨hf, hstep _ j le_rfl (hflow j le_rfl).1, hstep _ j le_rfl (hflow j le_rfl).2⟩

end TiltedIsing.Impl.RG
