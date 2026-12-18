-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalTrimScaling
public import TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalRealChart
import all TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalScaling
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryFinite
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory
import TiltedIsing.Impl.RG.CoefficientRgReferenceHistorySupport
import TiltedIsing.Impl.RG.CoefficientRgCurvaturePathInput
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import Mathlib.Tactic

/-! # Determinant scaling along the actual reference prefixes -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

private theorem referenceSymbolScalingAt_normalize
    {D D₀ : AdaptedInfraredCutoffData} {j : ℕ}
    {K : JetKernel D.shell.p} {K₀ : JetKernel D₀.shell.p}
    (h : JetKernel.ReferenceSymbolScalingAt D D₀ j K K₀) (a : ℂ) :
    JetKernel.ReferenceSymbolScalingAt D D₀ j (K.normalize a) (K₀.normalize a) := by
  intro n α u hu hret
  simp only [JetKernel.symbol_normalize, h n α u hu hret]
  exact mul_left_comm _ _ _

private theorem referenceSymbolScalingAt_mono
    {D D₀ : AdaptedInfraredCutoffData} {j k : ℕ} (hjk : j ≤ k)
    {K : JetKernel D.shell.p} {K₀ : JetKernel D₀.shell.p}
    (h : JetKernel.ReferenceSymbolScalingAt D D₀ j K K₀) :
    JetKernel.ReferenceSymbolScalingAt D D₀ k K K₀ := by
  intro n α u hu hret
  exact h n α u (fun i => (hu i).trans_le (mul_le_mul_of_nonneg_left
    (jetKernelOneStep_scale_antitone D₀.shell hjk) (by norm_num))) hret

private theorem referenceSymbolScalingAt_localQuartic
    (D D₀ : AdaptedInfraredCutoffData) (j : ℕ) (c : ℂ) :
    let Δ : ℂ := ((|LinearMap.det D.A.toLinearEquiv.toLinearMap| /
      |LinearMap.det D₀.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)
    JetKernel.ReferenceSymbolScalingAt D D₀ j
      (JetKernel.localize D.shell.p (infraredScale D.shell j) ⟨0, 0, Δ * c⟩)
      (JetKernel.localize D₀.shell.p (infraredScale D₀.shell j) ⟨0, 0, c⟩) := by
  intro Δ n α u _ _
  have hlocal (p : Fin 2 → ℝ × ℝ) (s : ℝ) (l : ℂ) :
      JetKernel.localize p s ⟨0, 0, l⟩ = jetLocalQuartic p l := by
    apply JetKernel.ext_value
    funext N a x
    simp [JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic, JetKernel.onsite]
  rw [hlocal, hlocal]
  by_cases hn : n = 2
  · subst n
    change (jetLocalQuartic D.shell.p (Δ * c)).symbol 3 α
        (D₀.A.trans D.A.symm ∘ u) =
      Δ ^ (1 : ℕ) * (jetLocalQuartic D₀.shell.p c).symbol 3 α u
    rw [pow_one]
    exact jetLocalQuartic_symbol_scaling D.shell.p D₀.shell.p Δ c α _ u
  · have hdegree : n + 1 + 1 ≠ 4 := by omega
    rw [jetLocalQuartic, jetLocalQuartic, JetKernel.onsite_symbol_of_degree_ne _ _ _ _ _ _ _ _ _ hdegree,
      JetKernel.onsite_symbol_of_degree_ne _ _ _ _ _ _ _ _ _ hdegree, mul_zero]

/-- At a common reference activity radius, the real or complex
prescribed prefixes scale in every positive field degree. The
comparison holds on the actual unrescaled canonical output. The
quartic coupling is scaled, and the absorbed field ratios agree at
each step (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem criticalComplexCanonicalUnrescaled_referenceSymbolScalingAt
    {κ₀ c₁ cΓ : ℝ} (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ r > 0, ∀ (D D₀ : AdaptedInfraredCutoffData)
      (_ : D.shell.dStar = D₀.shell.dStar) (_ : D.shell.chi = D₀.shell.chi)
      (l z : ℕ → ℂ) (j : ℕ) (e : ℝ),
      let Δ : ℂ := ((|LinearMap.det D.A.toLinearEquiv.toLinearMap| /
        |LinearMap.det D₀.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)
      let g := criticalComplexShells D z true
      let g₀ := criticalComplexShells D₀ z true
      0 ≤ e → e ≤ r → (∀ k ≤ j, ‖l k‖ ≤ e) → (∀ k ≤ j, ‖Δ * l k‖ ≤ e) →
      (∀ k ≤ j, ‖z k‖ ≤ 1 / 96) →
      (∀ k ≤ j, SourceRGShellBounds D k κ₀ c₁ cΓ (g k)) →
      (∀ k ≤ j, SourceRGShellBounds D₀ k κ₀ c₁ cΓ (g₀ k)) →
      JetKernel.ReferenceSymbolScalingAt D D₀ j
        (criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory (fun k => Δ * l k))
          (JetKernel.zero D.shell.p) z true j)
        (criticalComplexCanonicalUnrescaled D₀ (criticalComplexPureHistory l)
          (JetKernel.zero D₀.shell.p) z true j) := by
  obtain ⟨rE, hrE, hexact⟩ :=
    coefficientRgComplexReferenceMomentumSupport_uniform_of_shellBounds hκ₀ hc₁ hcΓ
  obtain ⟨κ, ρ, r, M, hκ, hκ₀', hρ, hr, hM, hreserve, hbudget⟩ :=
    coefficientRgSampledQuarticInput_normAt_le_of_shellControl hκ₀ hc₁ hcΓ
  refine ⟨min rE (min r (cΓ / (c₁ * M))),
    lt_min hrE (lt_min hr (div_pos hcΓ (mul_pos hc₁ hM))), ?_⟩
  intro D D₀ hs hχ l z j e Δ g g₀ he her hl hl' hz hS hS₀
  let p := fun k => Δ * l k
  let G := sourceRGIntegration D g
  let G₀ := sourceRGIntegration D₀ g₀
  let H := criticalComplexCurvatureHistory p z j
  let H₀ := criticalComplexCurvatureHistory l z j
  let V k := @JetKernelIntegration.flowInput (jetF54SamplingKernel D) _ G D.shell H (JetKernel.zero D.shell.p) k
  let V₀ k := @JetKernelIntegration.flowInput (jetF54SamplingKernel D₀) _ G₀ D₀.shell H₀ (JetKernel.zero D₀.shell.p) k
  let s := infraredScale D.shell
  have hs₀ : infraredScale D₀.shell = s := by
    funext k
    simp only [s, infraredScale, hs]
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
  have hnorm (A : AdaptedInfraredCutoffData) (m : ℕ → ℂ) (hm : ∀ k ≤ j, ‖m k‖ ≤ e)
      (hA : ∀ k ≤ j, SourceRGShellBounds A k κ₀ c₁ cΓ (criticalComplexShells A z true k))
      (k : ℕ) (hk : k ≤ j) :
      letI : JetSamplingKernel := jetF54SamplingKernel A
      let f := criticalComplexShells A z true
      let P := criticalComplexCurvatureHistory m z j
      ((sourceRGIntegration A f).flowInput A.shell P (JetKernel.zero A.shell.p) k).normAt
        κ ρ (infraredScale A.shell k) ≤ ENNReal.ofReal (M * e) := by
    intro f P
    let _ : JetSamplingKernel := jetF54SamplingKernel A
    let Q i := sourceRGShellPairing A (f i)
    let P' := criticalComplexCurvatureHistory m z k
    have hp := canonicalIrrelevantFlow_congr_prefix A.shell (JetKernel.zero A.shell.p) k
      (g := Q) (g' := Q) (H := P) (H' := P') (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i hi => by simp [P, P', criticalComplexCurvatureHistory, hi, hi.trans_le hk])
    change (((jetKernelCanonicalIntegration Q).flowInput A.shell P (JetKernel.zero A.shell.p) k).normAt
      κ ρ (infraredScale A.shell k)) ≤ _
    rw [JetKernelIntegration.flowInput, hp]
    exact hbudget A m z k Q e he ((her.trans (min_le_right _ _)).trans (min_le_left _ _))
      (fun i hi => hm i (hi.trans hk)) (fun i hi => hz i (hi.trans hk))
      (fun i hi => (hA i (hi.le.trans hk)).1.2)
  have hV (k : ℕ) (hk : k ≤ j) : (V k).normAt κ ρ (s k) ≤ ENNReal.ofReal (M * e) :=
    hnorm D p hl' hS k hk
  have hV₀ (k : ℕ) (hk : k ≤ j) : (V₀ k).normAt κ ρ (s k) ≤ ENNReal.ofReal (M * e) := by
    simpa only [hs₀] using hnorm D₀ l hl hS₀ k hk
  have hE := (hexact D p z j e he (her.trans (min_le_left _ _)) hl' hz hS).1
  have hE₀ := (hexact D₀ l z j e he (her.trans (min_le_left _ _)) hl hz hS₀).1
  have hF := (coefficientRgComplexReferenceFlavorNeutral D p z j).1
  have hF₀ := (coefficientRgComplexReferenceFlavorNeutral D₀ l z j).1
  have hT (A : AdaptedInfraredCutoffData) (k : ℕ)
      (hA : SourceRGShellBounds A k κ₀ c₁ cΓ (criticalComplexShells A z true k)) :
      Nonempty (JetKernelTreeShellControl (sourceRGShellPairing A (criticalComplexShells A z true k))
        κ (infraredScale A.shell k) c₁ cΓ) := by
    obtain ⟨T⟩ := hA.1.2
    exact coefficientRgReferenceTreeControl_of_smallerWeight T hκ.le hκ₀'
  have hstep (k : ℕ) (hk : k ≤ j)
      (hVscale : JetKernel.ReferenceSymbolScalingAt D D₀ k (V k) (V₀ k)) :
      JetKernel.ReferenceSymbolScalingAt D D₀ k
        (sourceRGGaussianStep D g k (V k)) (sourceRGGaussianStep D₀ g₀ k (V₀ k)) := by
    obtain ⟨T⟩ := hT D k (hS k hk)
    obtain ⟨T₀⟩ := hT D₀ k (hS₀ k hk)
    rw [hs₀] at T₀
    exact sourceRGGaussianStep_referenceSymbolScalingAt_of_shellControl D D₀ hs hχ z k
      ((hz k hk).trans_lt (by norm_num)) hκ hρ' T T₀ (hres 1 (by simp)) _ _
      (mul_nonneg hM.le he) hsmall (hV k hk) (hV₀ k hk)
      (hE k hk) (hE₀ k hk) (hF k) (hF₀ k) hVscale
  have htrimfinite {a : Fin 2 → ℝ × ℝ} {U L I : JetKernel a} {t : ℝ} (ht : 0 ≤ t)
      (hU : U.FiniteAt κ ρ t) (hL : L.FiniteAt κ ρ t) (heq : U = L.add I) :
      I.FiniteAt κ ρ t := by
    have hi : I = U.add (L.smul (-1)) := by
      apply JetKernel.ext_value
      funext N b x
      rw [heq]
      change I.value N b x = L.value N b x + I.value N b x + -1 * L.value N b x
      ring
    rw [hi]
    exact hU.add (hL.smul (-1)) ht
  have hlocal (k : ℕ) : JetKernel.ReferenceSymbolScalingAt D D₀ k
      (JetKernel.localize D.shell.p (s k) (H.localCoefficients k))
      (JetKernel.localize D₀.shell.p (infraredScale D₀.shell k) (H₀.localCoefficients k)) := by
    have hc (u : ℕ → ℂ) : (criticalComplexCurvatureHistory u z j).localCoefficients k =
        (⟨0, 0, u k⟩ : JetLocalCoefficients) := by
      simp [criticalComplexCurvatureHistory, criticalComplexPureHistory]
      rfl
    rw [show H.localCoefficients k = ⟨0, 0, p k⟩ from hc p,
      show H₀.localCoefficients k = ⟨0, 0, l k⟩ from hc l]
    exact referenceSymbolScalingAt_localQuartic D D₀ k (l k)
  have hflow (k : ℕ) (hk : k ≤ j) :
      JetKernel.ReferenceSymbolScalingAt D D₀ k (V k) (V₀ k) := by
    induction k with
    | zero =>
      have hzero (A : AdaptedInfraredCutoffData) (P : JetKernelPrescribedHistory)
          (J : JetKernelIntegration A.shell.p) :
          @JetKernelIntegration.flowInput (jetF54SamplingKernel A) _ J A.shell P
            (JetKernel.zero A.shell.p) 0 =
              JetKernel.localize A.shell.p (infraredScale A.shell 0) (P.localCoefficients 0) := by
        let _ : JetSamplingKernel := jetF54SamplingKernel A
        have hz := (JetKernel.zero A.shell.p).trim_eq_zero_of_onsite_quadratic_zeroJets
          (fun _ _ _ _ => rfl) (fun _ _ _ h => absurd rfl h) A.shell 0
        rw [JetKernelIntegration.flowInput, JetKernelIntegration.irrelevantFlow, hz]
        apply JetKernel.ext_value
        funext n a x
        exact add_zero _
      change JetKernel.ReferenceSymbolScalingAt D D₀ 0
        (@JetKernelIntegration.flowInput (jetF54SamplingKernel D) _ G D.shell H _ 0)
        (@JetKernelIntegration.flowInput (jetF54SamplingKernel D₀) _ G₀ D₀.shell H₀ _ 0)
      rw [hzero, hzero]
      exact hlocal 0
    | succ k ih =>
      have hk' := (Nat.le_succ k).trans hk
      let ζ : ℂ := 1 + z (k + 1)
      have hζ : ‖ζ - 1‖ ≤ 1 / 96 := by simpa [ζ] using hz (k + 1) hk
      have hnormEq : H.normalization k = ζ := by
        simp [H, ζ, criticalComplexCurvatureHistory, Nat.lt_of_succ_le hk]
      have hnormEq₀ : H₀.normalization k = ζ := hnormEq
      let U := (sourceRGGaussianStep D g k (V k)).normalize ζ
      let U₀ := (sourceRGGaussianStep D₀ g₀ k (V₀ k)).normalize ζ
      let L := JetKernel.localize D.shell.p (s (k + 1)) (H.localCoefficients (k + 1))
      let L₀ := JetKernel.localize D₀.shell.p (infraredScale D₀.shell (k + 1)) (H₀.localCoefficients (k + 1))
      let I := @JetKernel.trim (jetF54SamplingKernel D) _ U D.shell (k + 1)
      let I₀ := @JetKernel.trim (jetF54SamplingKernel D₀) _ U₀ D₀.shell (k + 1)
      have heq : V (k + 1) = L.add I := by
        dsimp only [V, JetKernelIntegration.flowInput, JetKernelIntegration.irrelevantFlow, L, I, U]
        rw [hnormEq]
        rfl
      have heq₀ : V₀ (k + 1) = L₀.add I₀ := by
        dsimp only [V₀, JetKernelIntegration.flowInput, JetKernelIntegration.irrelevantFlow, L₀, I₀, U₀]
        rw [hnormEq₀]
        rfl
      have hLf : L.FiniteAt κ ρ (s (k + 1)) := JetKernel.localize_finiteAt _ _ _ _ _
      have hL₀f : L₀.FiniteAt κ ρ (s (k + 1)) := by
        rw [← hs₀]
        exact JetKernel.localize_finiteAt _ _ _ _ _
      have hIf := htrimfinite (hpos (k + 1)).le ((hV (k + 1) hk).trans_lt ENNReal.ofReal_lt_top) hLf heq
      have hI₀f := htrimfinite (hpos (k + 1)).le ((hV₀ (k + 1) hk).trans_lt ENNReal.ofReal_lt_top) hL₀f heq₀
      obtain ⟨T⟩ := hT D k (hS k hk')
      obtain ⟨T₀⟩ := hT D₀ k (hS₀ k hk')
      have hUf : U.FiniteAt κ ρ (s (k + 1)) :=
        sourceRGGaussianStep_normalize_finiteAt_of_shellControl D g k hρ' T ζ hζ (hres _ hζ)
          _ (mul_nonneg hM.le he) hsmall (hV k hk')
      have hU₀f : U₀.FiniteAt κ ρ (infraredScale D₀.shell (k + 1)) :=
        sourceRGGaussianStep_normalize_finiteAt_of_shellControl D₀ g₀ k hρ' T₀ ζ hζ (hres _ hζ)
          _ (mul_nonneg hM.le he) hsmall (by simpa only [hs₀] using hV₀ k hk')
      have hUfla : U.ReferenceFlavorNeutral := by
        intro n a x ha
        change ζ⁻¹ ^ (n / 2) * (sourceRGGaussianStep D g k (V k)).value n a x = 0
        rw [sourceRGGaussianStep_referenceFlavorNeutral D g k (hF k) n a x ha, mul_zero]
      have hU₀fla : U₀.ReferenceFlavorNeutral := by
        intro n a x ha
        change ζ⁻¹ ^ (n / 2) * (sourceRGGaussianStep D₀ g₀ k (V₀ k)).value n a x = 0
        rw [sourceRGGaussianStep_referenceFlavorNeutral D₀ g₀ k (hF₀ k) n a x ha, mul_zero]
      have hUs : JetKernel.ReferenceSymbolScalingAt D D₀ (k + 1) U U₀ :=
        referenceSymbolScalingAt_mono (Nat.le_succ k)
          (referenceSymbolScalingAt_normalize (hstep k hk' (ih hk')) ζ)
      have hIs := hUs.trim hs hUfla hU₀fla hκ hρ' hUf hU₀f hIf (by simpa only [hs₀] using hI₀f)
      rw [heq, heq₀]
      exact referenceSymbolScalingAt_add hκ.le hρ' (hpos (k + 1)) hLf hIf hL₀f hI₀f (hlocal _) hIs
  exact hstep j le_rfl (hflow j le_rfl)

end TiltedIsing.Impl.RG
