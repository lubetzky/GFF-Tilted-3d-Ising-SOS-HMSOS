-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceMarkedEstimate
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedOrdinaryPrefix
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartGridCentered
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeCommonLift

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Grassmann Packet3 Weak51 Transfer

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The ordinary chart at zero source reads the literal planar restart
input at every origin, including the UV origin. -/
theorem twoSlotPin_zero_eq_projectedOrdinaryChart
    (T : Packet8NativeTrajectoryAt hb hx w d) {S : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid S) (E : Finset CoefficientRgEdge) (k : ℕ)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) :
    let D := T.native
    let A := movingNativeChart T.outer
    let V := sourceRGSourceFreeInput D T.shells T.prescription T.compensated k
    ∀ (hV : V.FiniteAt κ ρ (infraredScale D.shell k)),
    physicalT3HybridPreparedTwoSlot G A k V
      (sourceRGSourceFieldDifference D T.shells T.prescription T.compensated T.sourceField k
        (0 : CoefficientRgFiniteSource E)) =
      ExteriorAlgebra.map (G.projection D k) (G.read D κ ρ k (G.periodize D hκ hρ k V hV)) := by
  intro D A V hV
  let Γ := torusFirstStepModePeriodLattice S
  let F := physicalKernelGrid G A
  let τ := G.flavorTwist D
  let θ := physicalTorusBoundary G
  let s := infraredScale D.shell k
  let P := ExteriorAlgebra.map (G.projection D k)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
    simp [θ, physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]
  let phase n (a : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) :=
    finiteVolumeBBFGridRowPhase Γ τ (a i.succ).1
  have hphase : ∀ n a i γ, ‖phase n a i γ‖ = 1 := fun _ a i γ =>
    finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ D.shell.p θ hθ (a i.succ).1 γ
  have hdecode := (V.periodizedChart_norm_le Γ phase hphase κ ρ s hκ hρ hs hV).1
  have hzero : F.periodizedSource k (fun _ _ _ => 0) = 0 := by
    simp [GridModes.periodizedSource, finiteVolumeRelativePeriodization]
  have hδ := sourceRGSourceFieldDifference_zero D T.shells T.prescription T.compensated
    T.sourceField (T.sourceField_zero E) k
  change P (F.bulk k V + F.periodizedSource k _) = P (G.read D κ ρ k _)
  rw [hδ, hzero, add_zero, F.bulk_eq_periodizedRows k V hκ hρ hs hV]
  simp only [P, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  rw [show (G.projection D k).comp (finiteVolumeActiveModeProjection (F.slow k)) =
    G.projection D k from physicalT3_projection_comp_slow G A k]
  apply congrArg P
  change _ = finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ G.grid κ ρ s
    (V.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hV)
  unfold finiteVolumeBBFGridChartPolynomial
  rw [hdecode]
  rfl

/-- The zero producing shell restarts from the actual shell-one moment.
The matched ordinary prefix at shell one gives its chart and error in the
same sampled representative as the planar branch. -/
theorem markedOrdinaryOrigin_zero_of_matchedPrefix
    (T : Packet8NativeTrajectoryAt hb hx w d) {S : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid S) {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    {κ ρ err : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) :
    let D := T.native
    let A := movingNativeChart T.outer
    let u := PhysicalT2BulkHistory.state A T.compensated
    let B k := sourceRGSourceFreeInput D T.shells T.prescription T.compensated k
    let V := B 1
    let Pin k (X : CoefficientRgFiniteSource E) := physicalT3HybridPreparedTwoSlot G A k (B k)
      (sourceRGSourceFieldDifference D T.shells T.prescription T.compensated T.sourceField k X)
    let P := ExteriorAlgebra.map (G.projection D 1)
    ∀ (hV : V.FiniteAt κ ρ (infraredScale D.shell 1))
      (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice S)),
    let Q := G.periodize D hκ hρ 1 V hV
    WitnessGridChartBalanced U →
    P (physicalT3NativeRegularPrepared G A u (UV 0) 1) = P (G.read D κ ρ 1 U) →
    ‖U - Q‖ ≤ err →
    let charts (p : Bool) := if p then U else Q
    (∀ p, WitnessGridChartBalanced (charts p)) ∧
    (∀ p, P (if p then physicalT3MarkedTorusInput G A u UV Pin 1 0 else Pin 1 0) =
      P (G.read D κ ρ 1 (charts p))) ∧ ‖charts true - charts false‖ ≤ err := by
  intro D A u B V Pin P hV U Q hBal hRead hError charts
  have hPlanar := congrArg P (T.twoSlotPin_zero_eq_projectedOrdinaryChart G E 1 hκ hρ hV)
  have hIdem (v : Algebra G.modes) : P (P v) = P v := by
    simp only [P, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    rw [show (G.projection D 1).comp (G.projection D 1) = G.projection D 1 from
      finiteVolumeActiveModeProjection_comp _ _ (Finset.Subset.refl _)]
  rw [hIdem] at hPlanar
  have hQ : WitnessGridChartBalanced Q := periodize_balanced G D hκ hρ 1 V hV
  refine ⟨?_, ?_, hError⟩
  · intro p
    cases p
    · exact hQ
    · exact hBal
  · intro p
    cases p
    · exact hPlanar
    · have hRestart :
          physicalT3MarkedTorusInput G A u UV Pin 1 0 =
            physicalT3HybridPreparedOf G A u 1 (physicalT3RegularMoment G A u (UV 0) 1) := by
        rw [physicalT3MarkedTorusInput, physicalT3HybridRestartInput, physicalT3HybridRestartMoment, ite_eq_left rfl]
      change P (physicalT3MarkedTorusInput G A u UV Pin 1 0) = P (G.read D κ ρ 1 U)
      rw [hRestart, physicalT3HybridPreparedOf_succ_eq_nativePrepared G A u (UV 0) 0]
      exact hRead

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
