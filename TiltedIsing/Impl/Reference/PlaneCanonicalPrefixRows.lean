-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePureScalarReadout
public import TiltedIsing.Impl.Reference.PlaneShellSymbol
public import TiltedIsing.Impl.Reference.PlaneNormalizedTrimSymbol
import TiltedIsing.Impl.Reference.PlanePretrimMassScale
import TiltedIsing.Impl.RG.CriticalFlowReferenceCausalMarks
import TiltedIsing.Impl.RG.CriticalFlowComplexShellInterpolation
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory
import Mathlib.Tactic

/-! # The actual native-history inputs of the canonical pure recursion -/

public section

open scoped ENNReal

open TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The actual native history and the pure curvature history have the
same receiving kernel through the terminal depth. -/
theorem nativeOrdinaryHistory_pureFlowInput_eq_curvatureHistory
    (D : AdaptedInfraredCutoffData) (g : ℂ) (J k : ℕ) (hk : k ≤ J) :
    let z := nativeStepRatio D g
    let q := fun d => packet7C3ComplexQuartic D d g
    let G := sourceRGIntegration D (criticalComplexShells D z true)
    let Z := JetKernel.zero D.shell.p
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    G.flowInput D.shell (packet7C3NativeOrdinaryHistory D g) Z k =
      G.flowInput D.shell (criticalComplexCurvatureHistory q z J) Z k := by
  intro z q G Z
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let H := packet7C3NativeOrdinaryHistory D g
  let H' := criticalComplexCurvatureHistory q z J
  have hLocal (d : ℕ) : H.localCoefficients d = H'.localCoefficients d := by
    change (⟨0, 0, q d⟩ : JetLocalCoefficients) = ⟨fun _ => 0 / (2 : ℂ), 0, q d⟩
    simp [Pi.zero_def]
  have hNorm (d : ℕ) (hd : d < k) : H.normalization d = H'.normalization d := by
    change 1 + z (d+1) = if d < J then 1 + z (d+1) else 1
    rw [if_pos (hd.trans_le hk)]
  have hFlow : G.irrelevantFlow D.shell H Z k = G.irrelevantFlow D.shell H' Z k :=
    canonicalIrrelevantFlow_congr_prefix D.shell Z k (fun _ _ => rfl)
      (fun d _ => hLocal d) hNorm
  change G.flowInput D.shell H Z k = G.flowInput D.shell H' Z k
  simp only [JetKernelIntegration.flowInput, hFlow, hLocal]

/-- The canonical integration of the pure receiving input on the native
history depends only on the quartics and ratios through the current shell. -/
theorem nativeOrdinaryHistory_pureIntegration_eq_prefix
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) :
    let z := nativeStepRatio D g
    let q k := packet7C3ComplexQuartic D k g
    let G := sourceRGIntegration D (criticalComplexShells D z true)
    let H := packet7C3NativeOrdinaryHistory D g
    let Z := JetKernel.zero D.shell.p
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    G.integration j (G.flowInput D.shell H Z j) =
      criticalComplexCanonicalUnrescaled D
        (criticalComplexPureHistory (criticalExtendComplexPrefix (fun k : Fin (j+1) => q k.val)))
        Z (criticalExtendComplexPrefix (fun k : Fin (j+1) => z k.val)) true j := by
  intro z q G H Z
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  calc
    _ = criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory q) Z z true j := by
      change G.integration j (G.flowInput D.shell H Z j) =
        G.integration j (G.flowInput D.shell (criticalComplexCurvatureHistory q z j) Z j)
      rw [nativeOrdinaryHistory_pureFlowInput_eq_curvatureHistory D g j j le_rfl]
    _ = _ := by
      rw [criticalComplexCanonicalUnrescaled_pure_congr_quartics D z j
        (l' := criticalExtendComplexPrefix (fun k : Fin (j+1) => q k.val))
        (fun k hk => by simp [criticalExtendComplexPrefix, Nat.lt_succ_of_le hk])]
      exact criticalComplexCanonicalUnrescaled_congr_prefix D _ Z true j
        (fun k hk => by simp [criticalExtendComplexPrefix, Nat.lt_succ_of_le hk])

/-- The concrete plane shell reinstates the quartic of the native
history after trimming the signed unrescaled integration symbol. -/
theorem planeLeafSymbolInv_nativeOrdinaryHistory_succ_of_untrimmed
    {I : Fin 2 → Type*} [Countable (I 0)] (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (U : NativePositionWords labels) {κ ρ r Cscale R κK ρK : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hr : 0 < r)
    (hR : 0 ≤ R) (hCscale : 1 ≤ Cscale) (hRs : planeSlotConst D * R ≤ Cscale * (r/2))
    (hρCscale : Cscale ^ 2 ≤ ρ/2) (hregion : 2 * infraredScale D.shell (j+1) ≤ R)
    (hκK : 0 < κK) (hρK : 0 < ρK) :
    let z := nativeStepRatio D g
    let G := sourceRGIntegration D (criticalComplexShells D z true)
    let H := packet7C3NativeOrdinaryHistory D g
    let Z := JetKernel.zero D.shell.p
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    let K := G.integration j (G.flowInput D.shell H Z j)
    let ζ := nativeDivisor D g (j+1)
    let s := infraredScale D.shell (j+1)
    let deg := nativePositionOrdinaryUntrimmedDegree (labels.degree 0) (labels.colors 0)
    let col := nativePositionOrdinaryUntrimmedColors (labels.degree 0) (labels.colors 0)
    let dirs := nativePositionOrdinaryUntrimmedDirections (labels.degree 0) (labels.colors 0)
      (labels.directions 0)
    let F := nativePositionOrdinaryUntrimmedRows (labels.degree 0) (labels.colors 0) D g j
      (labels.directions 0) (U 0)
    let c (n : ℕ) := (packet7C3SeedPhysicalFactor D n : ℂ)
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionShellRowsP labels nativePositionLocalWordLabels D g j U
      (nativePositionPrescribedContacts D g w (j+1))
    ζ ≠ 0 → ‖ζ⁻¹‖ ≤ 2 →
    K.FiniteAt κK ρK s → (K.normalize ζ).FiniteAt κK ρK s →
    ((K.normalize ζ).trim D.shell (j+1)).FiniteAt κK ρK s →
    (∀ l i, (dirs l i).length ≤ 2) →
    (∀ l, PlaneFlavourNeutral D (col l) ∨ F l = 0) →
    nativeJetPlaneFamilyMass (m := 0) deg κ ρ r r dirs F < ⊤ →
    PlaneLeafSymbolInv D deg col dirs F j c K →
    PlaneLeafSymbolInv D (new.degree 0) (new.colors 0) (new.directions 0) (rows 0) (j+1) c
      (G.flowInput D.shell H Z (j+1)) := by
  intro z G H Z sampling K ζ s deg col dirs F c new rows hζ hζsmall hK hKN htrim hdirs hNeutral hmass hInv
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hc (n : ℕ) : c (n+2) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    change packet7C3SeedPhysicalFactor D (n+2) ≠ 0
    have hbase := packet7C3PositionScale_pos D
    have hscale : 0 < infraredScale D.shell 0 := div_pos D.shell.dStar.property (by positivity)
    unfold packet7C3SeedPhysicalFactor
    exact (mul_pos (pow_pos hbase _) (pow_pos (div_pos (Real.sqrt_pos.mpr hscale) hbase) _)).ne'
  have hDeg (l) : 0 < deg l := by
    cases l with
    | inl l => exact labels.positive 0 l
    | inr x => exact x.2.val.degree_pos
  have hKNeutral : K.ReferenceFlavorNeutral := by
    have he := nativeOrdinaryHistory_pureIntegration_eq_prefix D g j
    change K = _ at he
    rw [he]
    exact (coefficientRgComplexReferenceFlavorNeutral D _ _ j).2
  have hNormMass := (nativeJetPlaneFamilyMass_half_normalize_le deg κ ρ r hρ.le hr dirs F
    ζ hζsmall).trans_lt (ENNReal.mul_lt_top (by norm_num) hmass)
  have hUnnormMass := (nativeJetPlaneFamilyMass_half_normalize_le deg κ ρ r hρ.le hr dirs F
    1 (by norm_num)).trans_lt (ENNReal.mul_lt_top (by norm_num) hmass)
  simp only [inv_one, one_pow, one_smul] at hUnnormMass
  have hTrimSymbol := planeLeafSymbolInv_normalized_trim D deg col dirs F
    (nativePositionOrdinaryUntrimmedTrim labels) ζ hζ K j c hc hInv hNeutral hKNeutral
    hκ (half_pos hρ) hr hDeg hdirs hUnnormMass hNormMass hR hCscale hRs hρCscale hregion
    hκK hρK hK hKN htrim
  have hShell := planeLeafSymbolInv_shellRowsP_of_trim labels D g w j U _
    hκK.le hρK hs htrim hTrimSymbol
  have hFlow : G.flowInput D.shell H Z (j+1) =
      (jetLocalQuartic D.shell.p (packet7C3ComplexQuartic D (j+1) g)).add
        ((K.normalize ζ).trim D.shell (j+1)) := by
    rw [JetKernelIntegration.flowInput, JetKernelIntegration.irrelevantFlow_succ]
    congr 1
    apply JetKernel.ext_value
    funext n a x
    simp [H, packet7C3NativeOrdinaryHistory, JetKernel.localize, JetKernel.add,
      JetKernel.finSum, jetLocalQuadratic, JetKernel.onsite]
  exact hFlow.symm ▸ hShell

end TiltedIsing.Impl.Reference.Packet7R1
