-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMarkedPlanarOrigin
public import TiltedIsing.Impl.RG.CriticalFlowNativeSourceRestriction
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PhysicalWordReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridOddDegree

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Grassmann Lozenge Transfer Packet3 Weak51

/-- At shell zero the gauged running planar chart reads the centered
physical two-slot input used by zero-image production. -/
theorem runningSource_projectedOrigin_eq_twoSlotUVPin_of_gaugedDecode
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) {S : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid S)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    (κ ρ : ℝ) {m : ℕ} (e : Fin m → (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice S)
    (initial : SourcedJetChart (torusFirstStepModePeriodLattice S)) :
    let A := movingNativeChart T.outer
    let Γ := torusFirstStepModePeriodLattice S
    let s := infraredScale T.native.shell 0
    let χ := canonicalLegCharacter (G.flavorTwist T.native)
    let proj := ExteriorAlgebra.map (G.projection T.native 0)
    let wave a z := physicalT3SiteGenerator G A (a, z)
    let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated 0
    let pin (Y : CoefficientRgFiniteSource E) := physicalT3HybridPreparedTwoSlot G A 0 V (T.sourceField Y)
    sourcedJetChartDecode Γ e 2 κ ρ s initial = (fun n a z =>
      (∏ i, χ (a i) (infraredTorusImageEquiv Γ (z i, 0))) *
        planarSourcedPeriodization Γ (fun _ a i => (χ (a i)).compAddMonoidHom Γ.subtype)
          (fun n => T.sourceField X (n + 2)) n a z) →
    proj (sourcedJetChartPolynomial Γ e κ ρ s (2 * G.modes) wave initial) = pin X - pin 0 := by
  intro A Γ s χ proj wave V pin hDecode
  have hEven n (a : Fin (n + 2) → JetLeg) z (hn : ¬ Even (n + 2)) :
      sourcedJetChartDecode Γ e 2 κ ρ s initial n a z = 0 := by
    rw [hDecode]
    have hz (p : Fin (n + 2) → Pt) : T.sourceField X (n + 2) a p = 0 :=
      T.sourceField_eq_zero_of_odd X hn a p
    simp only [planarSourcedPeriodization, finiteVolumeRelativePeriodization, hz, mul_zero, tsum_zero]
  have hRead := physicalT3_twoSlot_centeredRead_eq_of_gaugedDecode G A 0 V (T.sourceField X)
    (fun n a z => T.sourceFieldDifference_odd 0 X n a z) κ ρ e initial hEven hDecode
  change _ = physicalT3HybridPreparedTwoSlot G A 0 V (T.sourceField X) -
    physicalT3HybridPreparedTwoSlot G A 0 V (T.sourceField (0 : CoefficientRgFiniteSource E))
  rw [T.sourceField_zero E]
  exact hRead.symm

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
