-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedPureSeed
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedPureTrim
public import TiltedIsing.Impl.Reference.PlaneCanonicalPrefixRows
import TiltedIsing.Impl.Reference.PlanePretrimMassScale
import TiltedIsing.Impl.RG.CriticalFlowReferenceCausalMarks
import TiltedIsing.Impl.RG.CriticalFlowComplexShellInterpolation
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory
import Mathlib.Tactic

/-! # Canonical receiving successor of the prescribed pure plane track -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The pure receiving input uses each prescribed outgoing divisor
once, when advancing past its shell. -/
theorem pureFlowInput_succ_eq_prescribedUnrescaled_trim
    (D : AdaptedInfraredCutoffData) (q z : ℕ → ℂ) (j : ℕ) :
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    let G := sourceRGIntegration D (criticalComplexShells D z true)
    let H : JetKernelPrescribedHistory := ⟨fun k => ⟨0, 0, q k⟩, fun k => 1 + z (k+1)⟩
    let Z := JetKernel.zero D.shell.p
    let K := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory q) Z z true j
    G.flowInput D.shell H Z (j+1) =
      (jetLocalQuartic D.shell.p (q (j+1))).add
        ((K.normalize (1 + z (j+1))).trim D.shell (j+1)) := by
  intro sampling G H Z K
  let _ : JetSamplingKernel := sampling
  let H' := criticalComplexCurvatureHistory q z j
  have hLocal (k : ℕ) : H.localCoefficients k = H'.localCoefficients k := by
    change (⟨0, 0, q k⟩ : JetLocalCoefficients) = ⟨fun _ => 0 / (2 : ℂ), 0, q k⟩
    simp [Pi.zero_def]
  have hNorm (k : ℕ) (hk : k < j) : H.normalization k = H'.normalization k := by
    change 1 + z (k+1) = if k < j then 1 + z (k+1) else 1
    rw [ite_eq_left hk]
  have hFlow : G.irrelevantFlow D.shell H Z j = G.irrelevantFlow D.shell H' Z j :=
    canonicalIrrelevantFlow_congr_prefix D.shell Z j (fun _ _ => rfl)
      (fun k _ => hLocal k) hNorm
  have hK : G.integration j (G.flowInput D.shell H Z j) = K := by
    change G.integration j (G.flowInput D.shell H Z j) =
      G.integration j (G.flowInput D.shell H' Z j)
    simp only [JetKernelIntegration.flowInput, hFlow, hLocal]
  rw [JetKernelIntegration.flowInput, JetKernelIntegration.irrelevantFlow_succ]
  change (JetKernel.localize D.shell.p _ (H.localCoefficients (j+1))).add
    (((G.integration j (G.flowInput D.shell H Z j)).normalize (1 + z (j+1))).trim
      D.shell (j+1)) = _
  rw [hK]
  congr 1
  apply JetKernel.ext_value
  funext n a x
  simp [H, JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic, JetKernel.onsite]

/-- A canonical untrimmed representation yields the next prepared
pure receiving symbol on the same supplied calendar. -/
theorem planeLeafSymbolInv_prescribedPure_succ_of_untrimmed
    {I : Fin 2 → Type*} [Countable (I 0)] (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (q z : ℕ → ℂ) (j : ℕ)
    (U : NativePositionWords labels) {κ ρ r Cscale R κK ρK : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hr : 0 < r)
    (hR : 0 ≤ R) (hCscale : 1 ≤ Cscale) (hRs : planeSlotConst D * R ≤ Cscale * (r/2))
    (hρCscale : Cscale ^ 2 ≤ ρ/2) (hregion : 2 * infraredScale D.shell (j+1) ≤ R)
    (hκK : 0 < κK) (hρK : 0 < ρK) :
    let geom := nativePositionShellGeometryPAtRatio D j (z j)
    let ζ := 1 + z (j+1)
    let s := infraredScale D.shell (j+1)
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    let G := sourceRGIntegration D (criticalComplexShells D z true)
    let H : JetKernelPrescribedHistory := ⟨fun k => ⟨0, 0, q k⟩, fun k => 1 + z (k+1)⟩
    let K := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory q)
      (JetKernel.zero D.shell.p) z true j
    let deg := nativePositionOrdinaryUntrimmedDegree (labels.degree 0) (labels.colors 0)
    let col := nativePositionOrdinaryUntrimmedColors (labels.degree 0) (labels.colors 0)
    let dirs := nativePositionOrdinaryUntrimmedDirections (labels.degree 0) (labels.colors 0)
      (labels.directions 0)
    let F := nativePositionOrdinaryUntrimmedRowsAtGeometry labels geom U
    let c (n : ℕ) := (packet7C3SeedPhysicalFactor D n : ℂ)
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let A := nativePositionPrescribedQuarticContacts D (q (j+1))
    let rows := nativePositionShellCoefficients labels nativePositionLocalWordLabels geom
      nativePositionTrimGeometryP (1 + z j) ζ U (nativePositionContactAtoms nativePositionLocalWordLabels A)
    ζ ≠ 0 → ‖ζ⁻¹‖ ≤ 2 →
    K.FiniteAt κK ρK s → (K.normalize ζ).FiniteAt κK ρK s →
    ((K.normalize ζ).trim D.shell (j+1)).FiniteAt κK ρK s →
    (∀ l i, (dirs l i).length ≤ 2) →
    (∀ l, PlaneFlavourNeutral D (col l) ∨ F l = 0) →
    nativeJetPlaneFamilyMass (m := 0) deg κ ρ r r dirs F < ⊤ →
    PlaneLeafSymbolInv D deg col dirs F j c K →
    PlaneLeafSymbolInv D (new.degree 0) (new.colors 0) (new.directions 0) (rows 0) (j+1) c
      (G.flowInput D.shell H (JetKernel.zero D.shell.p) (j+1)) := by
  intro geom ζ s sampling G H K deg col dirs F c new A rows hζ hζsmall hK hKN htrim hdirs hNeutral hmass hInv
  let _ : JetSamplingKernel := sampling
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
  have hKNeutral : K.ReferenceFlavorNeutral := (coefficientRgComplexReferenceFlavorNeutral D q z j).2
  have hNormMass := (nativeJetPlaneFamilyMass_half_normalize_le deg κ ρ r hρ.le hr dirs F
    ζ hζsmall).trans_lt (ENNReal.mul_lt_top (by norm_num) hmass)
  have hUnnormMass := (nativeJetPlaneFamilyMass_half_normalize_le deg κ ρ r hρ.le hr dirs F
    1 (by norm_num)).trans_lt (ENNReal.mul_lt_top (by norm_num) hmass)
  simp only [inv_one, one_pow, one_smul] at hUnnormMass
  have hTrimSymbol := planeLeafSymbolInv_normalized_trim D deg col dirs F
    (nativePositionOrdinaryUntrimmedTrim labels) ζ hζ K j c hc hInv hNeutral hKNeutral
    hκ (half_pos hρ) hr hDeg hdirs hUnnormMass hNormMass hR hCscale hRs hρCscale hregion
    hκK hρK hK hKN htrim
  let L := jetLocalQuartic D.shell.p (q (j+1))
  have hL : L.FiniteAt κK ρK s :=
    (jetLocalQuartic_isOnsite _ _).finiteAt_of_degree_bound 4
      (fun n hn a x => by
        simp [jetLocalQuartic, JetKernel.onsite, show n ≠ 4 by omega]) κK ρK s
  have hShell := planeLeafSymbolInv_shellRows_of_trim_atGeometry labels D j geom (1 + z j)
    ζ U A _ L hκK.le hρK hs htrim hL hTrimSymbol
    (nativePositionPrescribedQuarticContacts_symbolInv D (q (j+1)) (j+1))
  exact (pureFlowInput_succ_eq_prescribedUnrescaled_trim D q z j).symm ▸ hShell

end TiltedIsing.Impl.Reference.Packet7R1
