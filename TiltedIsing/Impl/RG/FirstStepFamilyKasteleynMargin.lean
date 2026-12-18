-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynData
public import TiltedIsing.Impl.Dimers.EntropyTorusEntropyLimit
public import TiltedIsing.Impl.RG.FirstNodeFatness
import Mathlib.Tactic

/-! # The original moving class satisfies the negative-margin scale inequality

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. All exterior constants precede the scale choice. The
numerical inequality is proved for the actual full moving class.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

/-- For the original-model moving class the precise negative-margin scale
inequality is a conclusion of a sufficiently small scale choice, rather than
a hypothesis of a source node. -/
theorem kasteleynMovingFastFamily_fullClass_margin (w : LiquidHoneycombWeights)
    (c : ℝ) (hc : 0 ≤ c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : {s : ℝ // 0 < s}, s.1 ≤ ε →
      ∀ b : ℝ, ∀ hb : 0 < b, b ≤ ε →
      ∃ hs : s.1 ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w),
      ∃ hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w),
      ∃ C : FirstStepFamilyConstants,
      ∃ K : FirstStepFamilyData (DressedSourceParameter s.1 b) C,
        C.scale = firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSource w)*s.1 ∧
        K.weights = w ∧
        (∀ y x, K.covariance.kernel y x = dressedSourceFastSpatialMatrixElement
          (kasteleynMovingFastFamily w s b hb hs hbsmall) y x) ∧
        (∀ y k, K.externalMultiplier y k = firstStepFamilyPeriodicExternal w
          firstParametersProfile.toFun (2*C.scale) k) ∧
        firstStepFamilyExternalCostConstant C c*Real.sqrt C.scale ≤ freeDimerPressure w/32 := by
  obtain ⟨ε₀,hε₀,hclass⟩ := kasteleynMovingFastFamily_fullClass w
  let E := firstStepFamilyExternalControl w firstParametersProfile.gevrey
    firstParametersProfile.support firstParametersProfile.plateau
  let A := firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSource w)
  let M := c*(3*Real.exp E.exponent*E.mass)
  let δ := firstStepFamilyMarginScale (freeDimerPressure w) M
  have hP : 0 < freeDimerPressure w := (fatPatternPositivePressure w).2
  have hδ : 0 < δ := firstStepFamilyMarginScale_pos hP
  have hA : 0 < A := firstStepFamilyMovingSupportConstant_pos _
  refine ⟨min ε₀ (δ/A), lt_min hε₀ (div_pos hδ hA), ?_⟩
  intro s hsε b hb hbε
  obtain ⟨hs,hbsmall,C,K,hscale,hw,hkernel,hext,hmass,hexponent⟩ :=
    hclass s (hsε.trans (min_le_left _ _)) b hb (hbε.trans (min_le_left _ _))
  refine ⟨hs,hbsmall,C,K,hscale,hw,hkernel,hext,?_⟩
  have hCd : C.scale ≤ δ := by
    rw [hscale]
    have hh := (le_div_iff₀ hA).mp (hsε.trans (min_le_right _ _))
    simpa [A, mul_comm] using hh
  have hcost : firstStepFamilyExternalCostConstant C c ≤ M := by
    apply firstStepFamilyExternalCostConstant_le C hc hexponent
    exact hmass.le
  exact (firstStepFamilyMarginScale_spec hP C.scale_pos.le hCd hcost).2

/-- **Arbitrary-witness version** of `kasteleynMovingFastFamily_fullClass_margin`,
built on `kasteleynMovingFastFamilyOf w W`: for the original-model moving class the precise
negative-margin scale inequality is a conclusion of a sufficiently small scale choice, rather than
a hypothesis of a source node. -/
theorem kasteleynMovingFastFamilyOf_fullClass_margin (w : LiquidHoneycombWeights)
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData w))
    (c : ℝ) (hc : 0 ≤ c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : {s : ℝ // 0 < s}, s.1 ≤ ε →
      ∀ b : ℝ, ∀ hb : 0 < b, b ≤ ε →
      ∃ hs : s.1 ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W),
      ∃ hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W),
      ∃ C : FirstStepFamilyConstants,
      ∃ K : FirstStepFamilyData (DressedSourceParameter s.1 b) C,
        C.scale = firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSourceWith w W)*s.1 ∧
        K.weights = w ∧
        (∀ y x, K.covariance.kernel y x = dressedSourceFastSpatialMatrixElement
          (kasteleynMovingFastFamilyOf w W s b hb hs hbsmall) y x) ∧
        (∀ y k, K.externalMultiplier y k = firstStepFamilyPeriodicExternal w
          firstParametersProfile.toFun (2*C.scale) k) ∧
        firstStepFamilyExternalCostConstant C c*Real.sqrt C.scale ≤ freeDimerPressure w/32 := by
  obtain ⟨ε₀,hε₀,hclass⟩ := kasteleynMovingFastFamilyOf_fullClass w W
  let E := firstStepFamilyExternalControl w firstParametersProfile.gevrey
    firstParametersProfile.support firstParametersProfile.plateau
  let A := firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSourceWith w W)
  let M := c*(3*Real.exp E.exponent*E.mass)
  let δ := firstStepFamilyMarginScale (freeDimerPressure w) M
  have hP : 0 < freeDimerPressure w := (fatPatternPositivePressure w).2
  have hδ : 0 < δ := firstStepFamilyMarginScale_pos hP
  have hA : 0 < A := firstStepFamilyMovingSupportConstant_pos _
  refine ⟨min ε₀ (δ/A), lt_min hε₀ (div_pos hδ hA), ?_⟩
  intro s hsε b hb hbε
  obtain ⟨hs,hbsmall,C,K,hscale,hw,hkernel,hext,hmass,hexponent⟩ :=
    hclass s (hsε.trans (min_le_left _ _)) b hb (hbε.trans (min_le_left _ _))
  refine ⟨hs,hbsmall,C,K,hscale,hw,hkernel,hext,?_⟩
  have hCd : C.scale ≤ δ := by
    rw [hscale]
    have hh := (le_div_iff₀ hA).mp (hsε.trans (min_le_right _ _))
    simpa [A, mul_comm] using hh
  have hcost : firstStepFamilyExternalCostConstant C c ≤ M := by
    apply firstStepFamilyExternalCostConstant_le C hc hexponent
    exact hmass.le
  exact (firstStepFamilyMarginScale_spec hP C.scale_pos.le hCd hcost).2

end TiltedIsing.Impl.RG
