-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4FirstShellClosedDisc
public import TiltedIsing.Impl.Reference.W4FirstShellTrimDefect
public import TiltedIsing.Impl.Reference.PlanePureScalarReadout
import Mathlib.Tactic

/-! # `FirstShellConservedSums` from the depth-zero invariant of the untrimmed integration

The premise of the theorem below is the plane label-sum invariant at depth zero of the canonical
integration output of `bulk` at shell zero, on the untrimmed carry and Wick rows of the seed words
(`packet7W4_planeLeafSymbolInvClosed_flowInput_succ_of_untrimmed`, with the plane size data and the
finiteness data of the trim).  It produces the closed-disc invariant of the first plane successor
and `bulk` at shell one, hence `FirstShellConservedSums`. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters
  TiltedIsing.Impl.Grassmann TwoBlock TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.RG.Packet3

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- **Closed-disc invariant of the first plane successor, from the untrimmed integration.**  On the
selected chart, the plane label sum of the first plane successor of the seed words (the carry,
Wick and contact labels of `nativePositionShellRowsP`) represents the symbol of `bulk` at shell one
on the closed adapted disc of radius `2 * infraredScale D.shell 1`, provided the canonical
integration output of `bulk` at shell zero has the plane label-sum invariant on the strict
disc of radius `2 * infraredScale D.shell 0` for the untrimmed rows of the seed words, and the
usual size, neutrality and finiteness data hold. -/
theorem packet7W4_firstShellConservedSums_of_untrimmedInvariant
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
    {κ ρ r Cscale R κK ρK : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hr : 0 < r)
    (hR : 0 ≤ R) (hCscale : 1 ≤ Cscale)
    (hRs : planeSlotConst (packet7C3SelectedChart P i) * R ≤ Cscale * (r / 2))
    (hρCscale : Cscale ^ 2 ≤ ρ / 2)
    (hregion : 2 * infraredScale (packet7C3SelectedChart P i).shell 1 ≤ R)
    (hκK : 0 < κK) (hρK : 0 < ρK) :
    let D := packet7C3SelectedChart P i
    let B := nativePositionOrdinaryTrackSeedLabels
    let z := packet7C3SelectedNativeRatios D g
    let G := sourceRGIntegration D (criticalComplexShells D z true)
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    let K := G.integration 0 (bulk D (selectedOrdinaryUVEndpoint P i) g 0)
    let ζ := nativeDivisor D g 1
    let sc := infraredScale D.shell 1
    let deg := nativePositionOrdinaryUntrimmedDegree (B.2.degree 0) (B.2.colors 0)
    let col := nativePositionOrdinaryUntrimmedColors (B.2.degree 0) (B.2.colors 0)
    let dirs := nativePositionOrdinaryUntrimmedDirections (B.2.degree 0) (B.2.colors 0)
      (B.2.directions 0)
    let F := nativePositionOrdinaryUntrimmedRows (B.2.degree 0) (B.2.colors 0) D g 0
      (B.2.directions 0) (selectedOrdinaryUVSeedWords P i g 0)
    let c (n : ℕ) := (packet7C3SeedPhysicalFactor D n : ℂ)
    ζ ≠ 0 → ‖ζ⁻¹‖ ≤ 2 → K.ReferenceFlavorNeutral →
    K.FiniteAt κK ρK sc → (K.normalize ζ).FiniteAt κK ρK sc →
    ((K.normalize ζ).trim D.shell 1).FiniteAt κK ρK sc →
    (∀ l i, (dirs l i).length ≤ 2) →
    (∀ l, PlaneFlavourNeutral D (col l) ∨ F l = 0) →
    nativeJetPlaneFamilyMass (m := 0) deg κ ρ r r dirs F < ⊤ →
    PlaneLeafSymbolInv D deg col dirs F 0 c K →
    FirstShellConservedSums B D (selectedOrdinaryUVFirstSuccessor P i g)
      (bulk D (selectedOrdinaryUVEndpoint P i) g 1) := by
  intro D B z G sampling K ζ sc deg col dirs F c hζ hζsmall hKNeutral hK hKN htrim hdirs hNeutral
    hmass hInv
  have : Countable (B.1 0) := nativePositionOrdinaryTrackLabels_countable 0 0
  have hClosed := packet7W4_planeLeafSymbolInvClosed_flowInput_succ_of_untrimmed B.2 D g 1 0
    (packet7C3SampledOrdinarySeed D (selectedOrdinaryUVEndpoint P i g)
      (1 + packet7C3SelectedNativeRatios D g 0))
    (selectedOrdinaryUVSeedWords P i g) hκ hρ hr hR hCscale hRs hρCscale hregion hκK hρK
    hζ hζsmall hKNeutral hK hKN htrim hdirs hNeutral hmass hInv
  exact firstShellConservedSums_of_symbolInvClosed B D _ _ hClosed

/-- **`FirstShellConservedSums` from the depth-zero invariant of `bulk` and the analytic data of the
integration step.**  The only label-sum premise is `hB1`, the plane label-sum invariant of `bulk`
at shell zero on the seed words (B1).  The other
premises are the hypotheses of `planeLeafSymbolInv_untrimmedIntegration_of_sizeData` at depth zero
(norm, support, shell-control, size, neutrality and finiteness statements; the integration step uses the
parameters `κ ρ`, the plane mass uses its own `κP ρP`) and the finiteness data of the trim at shell one. -/
theorem packet7W4_firstShellConservedSums_of_depthZeroInvariant
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
    {κ ρ κP ρP rs c₁ cΓ r Cscale R κK ρK : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hκP : 0 < κP) (hρP : 0 < ρP) (hr : 0 < r)
    (hR : 0 ≤ R) (hCscale : 1 ≤ Cscale)
    (hRs : planeSlotConst (packet7C3SelectedChart P i) * R ≤ Cscale * (r / 2))
    (hρCscale : Cscale ^ 2 ≤ ρP / 2)
    (hregion : 2 * infraredScale (packet7C3SelectedChart P i).shell 1 ≤ R)
    (hκK : 0 < κK) (hρK : 0 < ρK) :
    let D := packet7C3SelectedChart P i
    let B := nativePositionOrdinaryTrackSeedLabels
    let z := packet7C3SelectedNativeRatios D g
    let G := sourceRGIntegration D (criticalComplexShells D z true)
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    let V := bulk D (selectedOrdinaryUVEndpoint P i) g 0
    let K := G.integration 0 V
    let ζ := nativeDivisor D g 1
    let sc := infraredScale D.shell 1
    let deg := nativePositionOrdinaryUntrimmedDegree (B.2.degree 0) (B.2.colors 0)
    let col := nativePositionOrdinaryUntrimmedColors (B.2.degree 0) (B.2.colors 0)
    let dirs := nativePositionOrdinaryUntrimmedDirections (B.2.degree 0) (B.2.colors 0)
      (B.2.directions 0)
    let F := nativePositionOrdinaryUntrimmedRows (B.2.degree 0) (B.2.colors 0) D g 0
      (B.2.directions 0) (selectedOrdinaryUVSeedWords P i g 0)
    let c (n : ℕ) := (packet7C3SeedPhysicalFactor D n : ℂ)
    -- B1
    PlaneLeafSymbolInv D (B.2.degree 0) (B.2.colors 0) (B.2.directions 0)
      (selectedOrdinaryUVSeedWords P i g 0) 0 c V →
    -- the hypotheses of the untrimmed integration step at depth zero
    JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true 0))
      κ rs c₁ cΓ →
    V.FiniteAt κ ρ rs → V.ExactMomentumSupport (jetEnlargedSamplingRadius D 0) →
    V.ReferenceFlavorNeutral →
    PlaneLabelSizeData D (B.2.degree 0) (B.2.directions 0) (selectedOrdinaryUVSeedWords P i g 0)
      (2 * infraredScale D.shell 0) →
    PlaneLabelSizeData D (fun x : NativePositionOrdinaryWickIndex (B.2.degree 0) (B.2.colors 0) =>
        x.2.val.degree)
      (fun x => x.2.val.directions (fun v => (B.2.directions 0) (x.1.2 v)))
      (nativePositionOrdinaryWickCoefficient D g 0 (B.2.directions 0)
        (selectedOrdinaryUVSeedWords P i g 0)) (2 * infraredScale D.shell 0) →
    ‖nativeStepRatio D g 0‖ ≤ 1 / 2 →
    (∀ m r, PlaneHintAt P i 0 (B.2.degree 0) (B.2.colors 0) (B.2.directions 0)
      (selectedOrdinaryUVSeedWords P i g 0) g m r (0 : Fin (r + 1)) 1) →
    (∀ l, PlaneFlavourNeutral D (B.2.colors 0 l) ∨ selectedOrdinaryUVSeedWords P i g 0 l = 0) →
    (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
    (c₁ / cΓ) * (V.normAt κ ρ rs).toReal ≤ 1 →
    -- the finiteness and neutrality data of the trim at shell one
    ζ ≠ 0 → ‖ζ⁻¹‖ ≤ 2 → K.ReferenceFlavorNeutral →
    K.FiniteAt κK ρK sc → (K.normalize ζ).FiniteAt κK ρK sc →
    ((K.normalize ζ).trim D.shell 1).FiniteAt κK ρK sc →
    (∀ l i, (dirs l i).length ≤ 2) →
    (∀ l, PlaneFlavourNeutral D (col l) ∨ F l = 0) →
    nativeJetPlaneFamilyMass (m := 0) deg κP ρP r r dirs F < ⊤ →
    FirstShellConservedSums B D (selectedOrdinaryUVFirstSuccessor P i g)
      (bulk D (selectedOrdinaryUVEndpoint P i) g 1) := by
  intro D B z G sampling V K ζ sc deg col dirs F c hB1 hTree hV hExact hFlav hSizeU hSizeW hz1
    hHint hNeutRows hreserve hsmall hζ hζsmall hKNeutral hK hKN htrim hdirs hNeutral hmass
  have : Countable (B.1 0) := nativePositionOrdinaryTrackLabels_countable 0 0
  have hdeg : ∀ l, 2 ≤ B.2.degree 0 l := fun l => by
    cases l with
    | inl p => exact p.1.property.1
    | inr _ => exact le_rfl
  have heven : ∀ l, Even (B.2.degree 0 l) := fun l => B.2.even 0 l
  have hInv := planeLeafSymbolInv_untrimmedIntegration_of_sizeData P i g z 0 (B.2.degree 0)
    (B.2.colors 0) (B.2.directions 0) (selectedOrdinaryUVSeedWords P i g 0) hdeg heven V hTree hκ hρ
    hV hExact hFlav hB1 hSizeU hSizeW rfl hz1 hHint hNeutRows hreserve hsmall
  exact packet7W4_firstShellConservedSums_of_untrimmedInvariant P i g hκP hρP hr hR hCscale hRs
    hρCscale hregion hκK hρK hζ hζsmall hKNeutral hK hKN htrim hdirs hNeutral hmass hInv

end TiltedIsing.Impl.Reference.Packet7R1
