-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Preparation
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryComparison
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence
import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange
import Mathlib.Tactic

/-! # Comparison on the slow carrier after the first native shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ENNReal

/-- With zero incoming ratio the initial native shell prepares the
corrected endpoint in its original units. -/
theorem physicalT2_firstInput (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (v : JetFlowLocalVector) :
    let C := physicalKernelChart A false
    let u : KernelState C 0 := (fun _ => (v, 0), V)
    C.input u.1 u.2 = V := by
  intro C u
  apply JetKernel.ext_value
  funext n a x
  simp [C, u, KernelChart.input, KernelChart.z, KernelChart.kin, KernelChart.embed,
    physicalKernelChart, JetKernel.normalize, JetKernel.add, JetKernel.smul, JetKernel.zero,
    JetKernel.localize, JetKernel.finSum, jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite]

/-- The initial local polynomial and sampled remainder reconstruct the corrected low form. -/
theorem physicalT2_reconstructInitial (D : AdaptedInfraredCutoffData)
    (V : JetKernel D.shell.p) {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hV : V.FiniteAt κ ρ (infraredScale D.shell 0))
    (hI : let _ : JetSamplingKernel := jetF54SamplingKernel D
      ((JetKernel.localize D.shell.p (infraredScale D.shell 0)
        (V.localReadout (infraredScale D.shell 0))).add (V.trim D.shell 0)).FiniteAt
          κ ρ (infraredScale D.shell 0)) :
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    V.LowEquivalent (jetEnlargedSamplingRadius D 0)
      ((JetKernel.localize D.shell.p (infraredScale D.shell 0)
        (V.localReadout (infraredScale D.shell 0))).add (V.trim D.shell 0)) := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let s := infraredScale D.shell 0
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let L := JetKernel.localize D.shell.p s (V.localReadout s)
  let R := V.trim D.shell 0
  have hL : L.FiniteAt κ ρ s := JetKernel.localize_finiteAt _ _ _ _ _
  have hR : R.FiniteAt κ ρ s := by
    have he : (L.add R).add (L.smul (-1)) = R := by
      apply JetKernel.ext_value
      funext n a x
      simp only [JetKernel.add, JetKernel.smul]
      ring
    rw [← he]
    exact hI.add (hL.smul _) hs.le
  have hrem := sourceRGRemainder_lowEquivalent_sampledTrim D 0 hκ hρ hV hV
    (JetKernel.LowEquivalent.refl _ _)
  have hrF : (sourceRGRemainder s V).FiniteAt κ ρ s := hV.add (hL.smul _) hs.le
  have h := (JetKernel.LowEquivalent.refl (jetEnlargedSamplingRadius D 0) L).add_of_finiteAt
    hrem hL hL hrF hR hκ.le hρ hs
  have he : L.add (sourceRGRemainder s V) = V := by
    apply JetKernel.ext_value
    funext n a x
    simp only [L, sourceRGRemainder, JetKernel.add, JetKernel.smul]
    ring
  rw [he] at h
  exact h

/-- Equality of full low forms on the enclosing ball gives equality
on the actual adapted slow quotient, with its reciprocal constraint. -/
theorem physicalT2_action_eq_of_lowEquivalent
    (D : AdaptedInfraredCutoffData) (j : ℕ) {K L : JetKernel D.shell.p}
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hL : L.FiniteAt κ ρ (infraredScale D.shell j))
    (h : K.LowEquivalent (jetEnlargedSamplingRadius D j) L) :
    Quotient.mk (sourceRGActionSetoid D j) K = Quotient.mk (sourceRGActionSetoid D j) L := by
  let R := jetEnlargedSamplingRadius D j
  have hb := jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j
  let W : RenormalizedQuasiparticleInteraction :=
    { lattice := ⟨fun _ _ _ => 0, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => by simp,
        fun _ _ _ => by simp⟩
      balanced := fun _ _ _ _ => rfl
      fermiPoint := D.shell.p
      radius := R
      radius_pos := hb.1
      separated := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · exact (hab rfl).elim
        · exact jetEnlargedSamplingRadius_separated D j
        · rw [momentumTorusDistance_comm]
          exact jetEnlargedSamplingRadius_separated D j
        · exact (hab rfl).elim }
  have hsmall : W.radius < Real.pi / 2 := by
    change R < Real.pi / 2
    linarith [hb.2]
  have he := h.symbolEquivalent_of_finiteAt W hsmall hK hL hκ hρ
    (div_pos D.shell.dStar.property (by positivity))
  apply Quotient.sound
  intro n α q hq
  apply he n α q
  refine ⟨fun i => ?_, hq.2⟩
  let k : ℂ := ⟨(q i).1, (q i).2⟩
  have hk : k ∈ jetAdaptedLowRegion D j := hq.1 i
  have hball := jetAdaptedLowRegion_subset_enlargedBall D j hk
  change momentumNorm (q i) ≤ R
  rw [← jetComplexCoordinates_norm]
  exact (by simpa only [Metric.mem_closedBall, dist_zero_right] using hball : ‖k‖ ≤ R)

/-- The first shell starts with the corrected input. The independently
sampled input uses its local part and its trim. The two
contractions agree on the slow quotient after outgoing normalization.
The hypotheses here are the numerical summation bounds for the two
representatives. -/
theorem physicalT2_firstSampledAction_of_norms
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (H : JetKernelPrescribedHistory) (g : SourceRGNormalizedShells)
    {κ ρ c₁ cΓ x : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    let D := physicalNativeShellChart A
    let C := physicalKernelChart A false
    let v₀ := jetFlowLocalEncode (V.localReadout (infraredScale D.shell 0))
    let u := C.referenceGenerated (physicalT2ReferenceScalar A) V v₀ 0
    let z := KernelChart.z (C.referenceAdvance (physicalT2ReferenceScalar A) u).1
    let B := C.step u.1 u.2
    let I := sourceRGSampledSourceFreeInput D g H V 0
    H.localCoefficients 0 = V.localReadout (infraredScale D.shell 0) →
    H.normalization 0 = 1 + z → g 0 = C.mult 0 u.1 →
    SourceRGShellBounds D 0 κ c₁ cΓ (g 0) →
    (2 : ℝ)^(-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
    0 ≤ x → (c₁/cΓ)*x ≤ 1 →
    V.normAt κ ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal x →
    I.normAt κ ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal x →
    (B.normalize (1+z)).FiniteAt κ ρ (infraredScale D.shell 1) →
    (coefficientRgSampledIntegratedKernel D g H V 1).FiniteAt κ ρ (infraredScale D.shell 1) →
    Quotient.mk (sourceRGActionSetoid D 1) (B.normalize (1+z)) =
      coefficientRgSampledIntegratedAction D g H V 1
    := by
  intro D C v₀ u z B I hloc hζ hg hS hr hx hsmall hV hI hB hF
  let T := (JetKernel.localize D.shell.p (infraredScale D.shell 0)
      (V.localReadout (infraredScale D.shell 0))).add
        (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0)
  have hIeq : I = T := by
    have he := sourceRGSampledSourceFreeInput_eq_add_trim D g H V 0
    dsimp only at he
    rw [hloc] at he
    exact he
  have hTF : T.FiniteAt κ ρ (infraredScale D.shell 0) := by
    rw [← hIeq]
    exact hI.trans_lt ENNReal.ofReal_lt_top
  have hSeed := physicalT2_reconstructInitial D V hκ hρ
    (hV.trans_lt ENNReal.ofReal_lt_top) hTF
  change V.LowEquivalent (jetEnlargedSamplingRadius D 0) T at hSeed
  rw [← hIeq] at hSeed
  have hBind : B = sourceRGGaussianStep D g 0 V := by
    have hIn : C.input u.1 u.2 = V := physicalT2_firstInput A V v₀
    change (jetKernelCanonicalIntegration (fun _ => C.pair u.1)).integration 0
      (C.input u.1 u.2) = _
    rw [hIn]
    exact canonicalIntegration_congr_step 0 (congrArg (sourceRGShellPairing D) hg.symm) V
  have hEq := sourceRGGaussianStep_normalize_lowEquivalent_of_shellBounds D g 0 hρ hS
    (by simpa only [norm_one, mul_one] using hr) (1+z) hSeed hx hsmall hV hI
  change Quotient.mk _ (B.normalize (1+z)) =
    Quotient.mk _ (coefficientRgSampledIntegratedKernel D g H V 1)
  apply physicalT2_action_eq_of_lowEquivalent D 1 hκ.le hρ hB hF
  have hOut : coefficientRgSampledIntegratedKernel D g H V 1 =
      (sourceRGGaussianStep D g 0 I).normalize (1+z) := by
    have he := coefficientRgSampledIntegratedKernel_succ D g H V 0
    rw [hζ] at he
    exact he
  have hBnorm := congrArg (fun K : JetKernel D.shell.p => K.normalize (1+z)) hBind
  exact hBnorm.symm ▸ hOut.symm ▸ hEq

end TiltedIsing.Impl.RG.Packet3
