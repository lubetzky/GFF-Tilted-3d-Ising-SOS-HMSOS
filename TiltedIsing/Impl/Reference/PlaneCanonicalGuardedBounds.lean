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

/-- The canonical receiving and output bounds at a single shell use its
incoming quartic prefix and the outgoing ratio. The trimmed output
uses no bound on the next quartic. -/
theorem nativeOrdinaryHistory_canonicalBounds_of_prefixGuards
    {κ₀ c₁ cΓ : ℝ} (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ κ ρ ε : ℝ, 0 < κ ∧ 0 < ρ ∧ 0 < ε ∧
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 ∧
      ∀ (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ),
        let q := fun j => packet7C3ComplexQuartic D j g
        let z := nativeStepRatio D g
        let shells := criticalComplexShells D z true
        let G := sourceRGIntegration D shells
        let H := packet7C3NativeOrdinaryHistory D g
        let Z := JetKernel.zero D.shell.p
        let _ : JetSamplingKernel := jetF54SamplingKernel D
        let V := G.flowInput D.shell H Z
        (∀ k ≤ j, ‖q k‖ ≤ ε) → (∀ k ≤ j+1, ‖z k‖ ≤ 1/96) →
        (∀ k ≤ j, SourceRGShellBounds D k κ₀ c₁ cΓ (shells k)) →
          let s := infraredScale D.shell j
          let s' := infraredScale D.shell (j+1)
          let K := G.integration j (V j)
          let KN := K.normalize (nativeDivisor D g (j+1))
          Nonempty (JetKernelTreeShellControl (sourceRGShellPairing D (shells j)) κ s c₁ cΓ) ∧
          (V j).ExactMomentumSupport (jetEnlargedSamplingRadius D j) ∧
          (V j).FiniteAt κ ρ s ∧ (c₁ / cΓ) * ((V j).normAt κ ρ s).toReal ≤ 1 ∧
          K.FiniteAt κ ρ s' ∧ KN.FiniteAt κ ρ s' ∧ (KN.trim D.shell (j+1)).FiniteAt κ ρ s' := by
  obtain ⟨κ, ρ, ε₁, M, hκ, hκcap, hρ, _, hε₁, hM, hRes, hNorm⟩ :=
    coefficientRgSampledQuarticInput_normAt_le_of_largeDegreeReserve hκ₀ hc₁ hcΓ 0 le_rfl
  obtain ⟨ε₂, hε₂, hSupp⟩ :=
    coefficientRgComplexReferenceMomentumSupport_uniform_of_shellBounds hκ₀ hc₁ hcΓ
  let ε := min ε₁ (min ε₂ (cΓ / (c₁ * M)))
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ (by positivity))
  have hρ' : 0 < ρ := zero_lt_one.trans_le hρ
  have hres (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) :
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    refine le_trans ?_ (hRes ζ hζ)
    gcongr
    linarith [hcΓ.le]
  have hres₁ : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    simpa using hres 1 (by norm_num)
  refine ⟨κ, ρ, ε, hκ, hρ', hε, hres₁, ?_⟩
  intro D g j q z shells G H Z sampling V hq hz hShell s s' K KN
  have hbound : c₁ / cΓ * (M * ε) ≤ 1 := by
    calc
      _ ≤ c₁ / cΓ * (M * (cΓ / (c₁ * M))) := by
        gcongr
        exact (min_le_right ..).trans (min_le_right ..)
      _ = 1 := by field_simp
  have hMass : (V j).normAt κ ρ s ≤ ENNReal.ofReal (M * ε) := by
    have he := nativeOrdinaryHistory_pureFlowInput_eq_curvatureHistory D g j j le_rfl
    change V j = _ at he
    rw [he]
    exact hNorm D q z j (fun l => sourceRGShellPairing D (shells l)) ε hε.le
      (min_le_left ..) hq (fun l hl => hz l (hl.trans (Nat.le_succ _)))
      (fun l hl => (hShell l hl.le).1.2)
  have hExact : (V j).ExactMomentumSupport (jetEnlargedSamplingRadius D j) := by
    have he := nativeOrdinaryHistory_pureFlowInput_eq_curvatureHistory D g j j le_rfl
    change V j = _ at he
    rw [he]
    exact (hSupp D q z j ε hε.le ((min_le_right ..).trans (min_le_left ..))
      hq (fun l hl => hz l (hl.trans (Nat.le_succ _))) hShell).1 j le_rfl
  obtain ⟨T⟩ := (hShell j le_rfl).1.2
  obtain ⟨S⟩ := coefficientRgReferenceTreeControl_of_smallerWeight T hκ.le hκcap
  have hSmall : c₁ / cΓ * ((V j).normAt κ ρ s).toReal ≤ 1 := by
    refine le_trans ?_ hbound
    gcongr
    simpa [ENNReal.toReal_ofReal (mul_nonneg hM.le hε.le)] using
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass)
  have hFinite (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) : (K.normalize ζ).FiniteAt κ ρ s' :=
    sourceRGGaussianStep_normalize_finiteAt_of_shellControl D shells j hρ' S ζ hζ
      (hres ζ hζ) (V j) (mul_nonneg hM.le hε.le) hbound hMass
  have hOne : K.normalize 1 = K := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize]
  have hK : K.FiniteAt κ ρ s' := hOne ▸ hFinite 1 (by norm_num)
  have hKN : KN.FiniteAt κ ρ s' := by
    apply hFinite
    change ‖1 + z (j+1) - 1‖ ≤ 1/96
    simpa using hz (j+1) le_rfl
  let q' (k : ℕ) := if k ≤ j then q k else 0
  let H' := criticalComplexCurvatureHistory q' z (j+1)
  have hFlow : G.irrelevantFlow D.shell H Z (j+1) =
      G.irrelevantFlow D.shell H' Z (j+1) := by
    apply canonicalIrrelevantFlow_congr_prefix D.shell Z (j+1) (fun _ _ => rfl)
    · intro k hk
      have hq' : q' k = q k := ite_eq_left (Nat.le_of_lt_succ hk)
      change (⟨0, 0, q k⟩ : JetLocalCoefficients) = ⟨fun _ => 0 / (2 : ℂ), 0, q' k⟩
      simp [hq', Pi.zero_def]
    · intro k hk
      change 1 + z (k+1) = if k < j+1 then 1 + z (k+1) else 1
      rw [ite_eq_left hk]
  have hTrimEq : G.flowInput D.shell H' Z (j+1) = KN.trim D.shell (j+1) := by
    rw [JetKernelIntegration.flowInput, ← hFlow, JetKernelIntegration.irrelevantFlow_succ]
    have hLocal : H'.localCoefficients (j+1) = ⟨0, 0, 0⟩ := by
      change (⟨fun _ => 0 / (2 : ℂ), 0, q' (j+1)⟩ : JetLocalCoefficients) = _
      simp [q', Pi.zero_def]
    rw [hLocal]
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic,
      jetLocalQuartic, JetKernel.onsite]
    rfl
  have hTrim : (KN.trim D.shell (j+1)).FiniteAt κ ρ s' := by
    rw [← hTrimEq]
    refine (hNorm D q' z (j+1) (fun l => sourceRGShellPairing D (shells l)) ε hε.le
      (min_le_left ..) ?_ hz (fun l hl => (hShell l (Nat.le_of_lt_succ hl)).1.2)).trans_lt
      ENNReal.ofReal_lt_top
    intro k _
    dsimp only [q']
    split_ifs with hk
    · exact hq k hk
    · simpa using hε.le
  exact ⟨⟨S⟩, hExact, hMass.trans_lt ENNReal.ofReal_lt_top, hSmall, hK, hKN, hTrim⟩

end TiltedIsing.Impl.Reference.Packet7R1
