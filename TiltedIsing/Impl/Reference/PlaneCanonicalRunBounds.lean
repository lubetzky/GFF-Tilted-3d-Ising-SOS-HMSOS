-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneCanonicalPrefixRows
public import TiltedIsing.Impl.RG.CoefficientRgReferencePrefixPhases
import TiltedIsing.Impl.RG.CoefficientRgReferenceCommonDegreeReserve
import TiltedIsing.Impl.RG.CoefficientRgReferenceHistorySupport
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryFinite
import Mathlib.Tactic

/-! # Canonical bounds on the prescribed native history -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Small quartics and ratios on the same prescribed history give the
canonical support, finiteness, and phase data required by the plane induction. -/
theorem nativeOrdinaryHistory_canonicalBounds_of_shellBounds
    {κ₀ c₁ cΓ : ℝ} (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ κ ρ ε : ℝ, 0 < κ ∧ 0 < ρ ∧ 0 < ε ∧
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 ∧
      ∀ (D : AdaptedInfraredCutoffData) (g : ℂ),
        let q := fun j => packet7C3ComplexQuartic D j g
        let z := nativeStepRatio D g
        let shells := criticalComplexShells D z true
        let G := sourceRGIntegration D shells
        let H := packet7C3NativeOrdinaryHistory D g
        let Z := JetKernel.zero D.shell.p
        let _ : JetSamplingKernel := jetF54SamplingKernel D
        let V := G.flowInput D.shell H Z
        (∀ j, ‖q j‖ ≤ ε) → (∀ j, ‖z j‖ ≤ 1/96) →
        (∀ j, SourceRGShellBounds D j κ₀ c₁ cΓ (shells j)) →
        ∀ j,
          let s := infraredScale D.shell j
          let s' := infraredScale D.shell (j+1)
          let K := G.integration j (V j)
          let KN := K.normalize (nativeDivisor D g (j+1))
          Nonempty (JetKernelTreeShellControl (sourceRGShellPairing D (shells j)) κ s c₁ cΓ) ∧
          (V j).ExactMomentumSupport (jetEnlargedSamplingRadius D j) ∧
          (V j).FiniteAt κ ρ s ∧ (c₁ / cΓ) * ((V j).normAt κ ρ s).toReal ≤ 1 ∧
          K.FiniteAt κ ρ s' ∧ KN.FiniteAt κ ρ s' ∧ (KN.trim D.shell (j+1)).FiniteAt κ ρ s' ∧
          K.ReferenceSymbolPhaseAt .quarterTurn D j ∧ K.ReferenceSymbolPhaseAt .reflection D j := by
  obtain ⟨κ, ρ, ε₁, M, hκ, hκcap, hρ, _, hε₁, hM, hRes, hNorm⟩ :=
    coefficientRgSampledQuarticInput_normAt_le_of_largeDegreeReserve hκ₀ hc₁ hcΓ 0 le_rfl
  obtain ⟨ε₂, hε₂, hSupp⟩ :=
    coefficientRgComplexReferenceMomentumSupport_uniform_of_shellBounds hκ₀ hc₁ hcΓ
  obtain ⟨κp, ρp, ε₃, _, _, hε₃, hPhase⟩ :=
    criticalComplexCanonicalUnrescaled_referenceSymbolPhases hκ₀ hc₁ hcΓ
  let ε := min ε₁ (min ε₂ (min ε₃ (cΓ / (c₁ * M))))
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ (lt_min hε₃ (by positivity)))
  have hρ' : 0 < ρ := zero_lt_one.trans_le hρ
  have hres (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) :
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    refine le_trans ?_ (hRes ζ hζ)
    gcongr
    linarith [hcΓ.le]
  have hres₁ : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    simpa using hres 1 (by norm_num)
  refine ⟨κ, ρ, ε, hκ, hρ', hε, hres₁, ?_⟩
  intro D g q z shells G H Z sampling V hq hz hShell j s s' K KN
  have hbound : c₁ / cΓ * (M * ε) ≤ 1 := by
    calc
      _ ≤ c₁ / cΓ * (M * (cΓ / (c₁ * M))) := by
        gcongr
        exact (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
      _ = 1 := by field_simp
  have hMass (k : ℕ) : (V k).normAt κ ρ (infraredScale D.shell k) ≤ ENNReal.ofReal (M * ε) := by
    have he := nativeOrdinaryHistory_pureFlowInput_eq_curvatureHistory D g k k le_rfl
    change V k = _ at he
    rw [he]
    exact hNorm D q z k (fun l => sourceRGShellPairing D (shells l)) ε hε.le
      (min_le_left ..) (fun l _ => hq l) (fun l _ => hz l)
      (fun l _ => (hShell l).1.2)
  have hExact : (V j).ExactMomentumSupport (jetEnlargedSamplingRadius D j) := by
    have he := nativeOrdinaryHistory_pureFlowInput_eq_curvatureHistory D g j j le_rfl
    change V j = _ at he
    rw [he]
    exact (hSupp D q z j ε hε.le ((min_le_right ..).trans (min_le_left ..))
      (fun l _ => hq l) (fun l _ => hz l) (fun l _ => hShell l)).1 j le_rfl
  obtain ⟨T⟩ := (hShell j).1.2
  obtain ⟨S⟩ := coefficientRgReferenceTreeControl_of_smallerWeight T hκ.le hκcap
  have hVK (k : ℕ) : (V k).FiniteAt κ ρ (infraredScale D.shell k) :=
    (hMass k).trans_lt ENNReal.ofReal_lt_top
  have hSmall : c₁ / cΓ * ((V j).normAt κ ρ s).toReal ≤ 1 := by
    refine le_trans ?_ hbound
    gcongr
    simpa [ENNReal.toReal_ofReal (mul_nonneg hM.le hε.le)] using
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hMass j))
  have hFinite (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) : (K.normalize ζ).FiniteAt κ ρ s' :=
    sourceRGGaussianStep_normalize_finiteAt_of_shellControl D shells j hρ' S ζ hζ
      (hres ζ hζ) (V j) (mul_nonneg hM.le hε.le) hbound (hMass j)
  have hOne : K.normalize 1 = K := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize]
  have hK : K.FiniteAt κ ρ s' := hOne ▸ hFinite 1 (by norm_num)
  have hKN : KN.FiniteAt κ ρ s' := by
    apply hFinite
    change ‖1 + z (j+1) - 1‖ ≤ 1/96
    simpa using hz (j+1)
  let L := JetKernel.localize D.shell.p s' (H.localCoefficients (j+1))
  have hTrimEq : KN.trim D.shell (j+1) = (V (j+1)).add (L.smul (-1)) := by
    change KN.trim D.shell (j+1) = (G.flowInput D.shell H Z (j+1)).add (L.smul (-1))
    rw [JetKernelIntegration.flowInput, JetKernelIntegration.irrelevantFlow_succ]
    apply JetKernel.ext_value
    funext n a x
    change _ = (L.value n a x + (KN.trim D.shell (j+1)).value n a x) + (-1) * L.value n a x
    ring
  have hTrim : (KN.trim D.shell (j+1)).FiniteAt κ ρ s' := by
    rw [hTrimEq]
    have hL : L.FiniteAt κ ρ s' := JetKernel.localize_finiteAt _ _ _ _ _
    exact (hVK (j+1)).add (hL.smul (-1)) (div_nonneg D.shell.dStar.property.le (by positivity))
  have hKfull : K = criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory q) Z z true j := by
    have he := nativeOrdinaryHistory_pureIntegration_eq_prefix D g j
    change K = _ at he
    rw [he]
    rw [criticalComplexCanonicalUnrescaled_pure_congr_quartics D
      (criticalExtendComplexPrefix (fun k : Fin (j+1) => z k.val)) j
      (l' := q) (fun k hk => by simp [q, z, criticalExtendComplexPrefix, Nat.lt_succ_of_le hk])]
    exact criticalComplexCanonicalUnrescaled_congr_prefix D _ Z true j
      (fun k hk => by simp [q, z, criticalExtendComplexPrefix, Nat.lt_succ_of_le hk])
  have hSym := hPhase D q z j ε hε.le
    ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
    (fun l _ => hq l) (fun l _ => hz l) (fun l _ => hShell l)
  rw [← hKfull] at hSym
  exact ⟨⟨S⟩, hExact, hVK j, hSmall, hK, hKN, hTrim, hSym.2.1, hSym.2.2⟩

end TiltedIsing.Impl.Reference.Packet7R1
