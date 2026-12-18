-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneCanonicalPrefixRows
import TiltedIsing.Impl.Reference.PlanePretrimMassScale

/-! # Ordinary receiving symbols for the sampled seed -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Restore the ordinary quartic after the outgoing field normalization
and trim, with the incoming integration taken on the supplied seed history. -/
theorem routeB_planeLeafSymbolInv_seededOrdinaryHistory_succ_of_untrimmed
    {I : Fin 2 → Type*} [Countable (I 0)] (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (U : NativePositionWords labels) (seed : JetKernel D.shell.p) {κ ρ r Cscale R κK ρK : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hr : 0 < r)
    (hR : 0 ≤ R) (hCscale : 1 ≤ Cscale) (hRs : planeSlotConst D * R ≤ Cscale * (r/2))
    (hρCscale : Cscale ^ 2 ≤ ρ/2) (hregion : 2 * infraredScale D.shell (j+1) ≤ R)
    (hκK : 0 < κK) (hρK : 0 < ρK) :
    let z := nativeStepRatio D g
    let G := sourceRGIntegration D (criticalComplexShells D z true)
    let H := packet7C3NativeOrdinaryHistory D g
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    let K := G.integration j (G.flowInput D.shell H seed j)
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
    K.ReferenceFlavorNeutral → ζ ≠ 0 → ‖ζ⁻¹‖ ≤ 2 →
    K.FiniteAt κK ρK s → (K.normalize ζ).FiniteAt κK ρK s →
    ((K.normalize ζ).trim D.shell (j+1)).FiniteAt κK ρK s →
    (∀ l i, (dirs l i).length ≤ 2) →
    (∀ l, PlaneFlavourNeutral D (col l) ∨ F l = 0) →
    nativeJetPlaneFamilyMass (m := 0) deg κ ρ r r dirs F < ⊤ →
    PlaneLeafSymbolInv D deg col dirs F j c K →
    PlaneLeafSymbolInv D (new.degree 0) (new.colors 0) (new.directions 0) (rows 0) (j+1) c
      (G.flowInput D.shell H seed (j+1)) := by
  intro z G H sampling K ζ s deg col dirs F c new rows hKNeutral hζ hζsmall hK hKN htrim hdirs hNeutral hmass hInv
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
  have hFlow : G.flowInput D.shell H seed (j+1) =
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
