-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneCanonicalKinetic
public import TiltedIsing.Impl.Reference.PlaneUntrimmedContactSum
public import TiltedIsing.Impl.Reference.PlanePureQuarticSymbol
public import TiltedIsing.Impl.Reference.PositionPlaneTrack
import all TiltedIsing.Impl.Reference.PositionShellFinite
import Mathlib.Tactic

/-! # Pure plane shell kinetic readout on the prescribed prefix -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters

/-- Every label of the pure track belongs to a countable sector. Each shell adds
tuples of a finite number of inputs, finite retained selections and finite trim branches. -/
theorem nativePositionOrdinaryTrackLabels_countable (j : ℕ) (m : Fin 2) :
    Countable ((nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels j).1 m) := by
  induction j generalizing m with
  | zero =>
    fin_cases m
    · change Countable NativeCenteredZeroIndex
      letI : Countable ℤˣ := Units.val_injective.countable
      infer_instance
    · change Countable PEmpty
      infer_instance
  | succ j ih =>
    let base := nativePositionTrackLabels nativePositionOrdinaryTrackSeedLabels j
    letI (m : Fin 2) : Countable (base.1 m) := ih m
    change Countable (NativePositionShellLabel base.2 (C := NativePositionLocalLabel) m)
    exact Countable.of_equiv _ (positionShellLabelEquiv base.2 (C := NativePositionLocalLabel) m)

/-- The pure plane seed represents the canonical receiving kernel at depth zero. -/
theorem nativePositionPlanePureQuarticSeed_flowInput_symbolInv
    (D : AdaptedInfraredCutoffData) (g : ℂ) (G : JetKernelIntegration D.shell.p)
    (z : ℕ → ℂ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let labels := nativePositionOrdinaryTrackSeedLabels.2
    let H : JetKernelPrescribedHistory :=
      ⟨fun k => ⟨0, 0, packet7C3ComplexQuartic D k g⟩, fun k => 1 + z (k+1)⟩
    PlaneLeafSymbolInv D (labels.degree 0) (labels.colors 0) (labels.directions 0)
      (nativePositionPlanePureQuarticSeed D g 0) 0
      (fun n => (packet7C3SeedPhysicalFactor D n : ℂ))
      (G.flowInput D.shell H (JetKernel.zero D.shell.p) 0) := by
  intro labels H
  letI : JetSamplingKernel := jetF54SamplingKernel D
  have hz : (JetKernel.zero D.shell.p).IsIrrelevant := by
    simp [JetKernel.IsIrrelevant, JetKernel.IsReduced, JetKernel.zero]
  have hK : G.flowInput D.shell H (JetKernel.zero D.shell.p) 0 =
      jetLocalQuartic D.shell.p (packet7C3ComplexQuartic D 0 g) := by
    rw [JetKernelIntegration.flowInput, JetKernelIntegration.irrelevantFlow, hz.trim_eq]
    apply JetKernel.ext_value
    funext n a x
    simp [H, JetKernel.localize, JetKernel.finSum, JetKernel.add, JetKernel.zero,
      jetLocalQuadratic, JetKernel.onsite]
  rw [hK]
  exact nativePositionPlanePureQuarticSeed_symbolInv D g

/-- Once the concrete pure rows represent the pure canonical symbol, the raw plane
second-slope contact at outgoing divisor one gives the prescribed scalar. -/
theorem nativePositionPureShellTaylorContact_eq_prefixScalar_of_symbolInv
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    {κm ρm sm rm R : ℝ} (hκm : 0 < κm) (hρm : 0 < ρm) (hsm : 0 < sm) (hrm : 0 < rm)
    (hR : 0 ≤ R) (hp : momentumNorm (D.A ((packet7C3Parameters D).chart (0, 1))) ≤ R) :
    let base := nativePositionOrdinaryTrackSeedLabels
    let labels := (nativePositionTrackLabels base j).2
    let U := nativePositionPlaneTrack base D g w 0 (nativePositionPlanePureQuarticSeed D g) j
    let deg := nativePositionOrdinaryUntrimmedDegree (labels.degree 0) (labels.colors 0)
    let col := nativePositionOrdinaryUntrimmedColors (labels.degree 0) (labels.colors 0)
    let dirs := nativePositionOrdinaryUntrimmedDirections (labels.degree 0) (labels.colors 0)
      (labels.directions 0)
    let F := nativePositionOrdinaryUntrimmedRows (labels.degree 0) (labels.colors 0) D g j
      (labels.directions 0) (U 0)
    let q : Fin (j+1) → ℂ := fun k => packet7C3ComplexQuartic D k.val g
    let z : Fin (j+1) → ℂ := fun k => nativeStepRatio D g k.val
    let K := criticalComplexCanonicalUnrescaled D
      (criticalComplexPureHistory (criticalExtendComplexPrefix q)) (JetKernel.zero D.shell.p)
      (criticalExtendComplexPrefix z) true j
    let s := infraredScale D.shell (j+1)
    PlaneLeafSymbolInv D deg col dirs F j (fun n => (packet7C3SeedPhysicalFactor D n : ℂ)) K →
    (∀ l, PlaneFlavourNeutral D (col l) ∨ F l = 0) →
    nativeJetPlaneFamilyMass (m := 0) deg κm ρm sm rm dirs F < ⊤ →
    PlaneLabelSizeData D deg dirs F R →
    ∀ {κ ρ : ℝ}, 0 < κ → 0 < ρ → K.FiniteAt κ ρ s →
    K.ReferenceSymbolPhaseAt .quarterTurn D j → K.ReferenceSymbolPhaseAt .reflection D j →
    -(Complex.I * nativePositionShellTaylorContacts labels (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (nativeDivisor D g j) 1 U 0 (nativePositionKineticLabel true 1)) =
      criticalComplexPrefixScalar D j (q, z) := by
  intro base labels U deg col dirs F q z K s hInv hNeutral hmass hsize κ ρ hκ hρ hK hrot href
  have hDeg : ∀ l, 0 < deg l := by
    intro l
    cases l with
    | inl l => exact labels.positive 0 l
    | inr x => exact x.2.val.degree_pos
  letI : Countable ((nativePositionTrackLabels base j).1 0) :=
    nativePositionOrdinaryTrackLabels_countable j 0
  have hContact := planeKineticContact_hasSum_prefixScalar_of_symbolInv D j q z
    deg col dirs F (nativePositionOrdinaryUntrimmedTrim labels) hDeg hNeutral
    hκm hρm hsm hrm hR hp hmass hsize hInv hκ hρ hK hrot href
  have h := nativePositionShellTaylorContacts_eq_of_untrimmedHasSum labels D g j U
    (nativePositionKineticLabel true 1) (nativeDivisor D g j)
    (Complex.I * criticalComplexPrefixScalar D j (q, z)) hContact
  rw [h, ← mul_assoc, Complex.I_mul_I, neg_mul, one_mul, neg_neg]

end TiltedIsing.Impl.Reference.Packet7R1
