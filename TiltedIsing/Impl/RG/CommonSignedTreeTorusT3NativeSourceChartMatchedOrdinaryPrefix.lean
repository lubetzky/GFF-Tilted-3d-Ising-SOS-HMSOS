-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedZeroInput
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartOrdinaryTransport

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Grassmann Packet3 Weak51 Transfer

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- A stopped ordinary prefix yields a chart on the planar input
of the matched sourced recursion. Its error is preserved at every
shell, including the sampled UV seed. -/
theorem nativePrepared_ordinaryPrefix_transport_of_finiteAt
    (T : Packet8NativeTrajectoryAt hb hx w d) (hM : T.IsMatched)
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S) (UV : Algebra G.modes)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (J : ℕ) (err : ℕ → ℝ) :
    let D := T.native
    let A := movingNativeChart T.outer
    let V := T.compensated
    let u := PhysicalT2BulkHistory.state A V
    let s := infraredScale D.shell
    let input := PhysicalT2BulkHistory.input A V
    let bulk := sourceRGSourceFreeInput D T.shells T.prescription V
    let K := PhysicalT2BulkHistory.normalized A V
    let L := coefficientRgSampledIntegratedKernel D T.shells T.prescription V
    letI : JetSamplingKernel := jetF54SamplingKernel D
    ∀ (hInput : ∀ j ≤ J, (input j).FiniteAt κ ρ (s j))
      (hBulk : ∀ j ≤ J, (bulk j).FiniteAt κ ρ (s j)),
    (∀ j ≤ J, (K j).FiniteAt κ ρ (s j) ∧ (L j).FiniteAt κ ρ (s j) ∧
      ((K j).trim D.shell j).FiniteAt κ ρ (s j) ∧ ((L j).trim D.shell j).FiniteAt κ ρ (s j)) →
    ∀ U : ℕ → FiniteVolumeJetChart (torusFirstStepModePeriodLattice S),
    let proj j := ExteriorAlgebra.map (G.projection D j)
    let read := G.read D κ ρ
    (∀ j (hj : j ≤ J), WitnessGridChartBalanced (U j) ∧
      proj j (physicalT3NativeRegularPrepared G A u UV j) = proj j (read j (U j)) ∧
      ‖U j - G.periodize D hκ.le hρ j (input j) (hInput j hj)‖ ≤ err j) →
    ∃ Q : ℕ → FiniteVolumeJetChart (torusFirstStepModePeriodLattice S),
      ∀ j (hj : j ≤ J),
        let W := G.periodize D hκ.le hρ j (bulk j) (hBulk j hj)
        WitnessGridChartBalanced (Q j) ∧
          proj j (physicalT3NativeRegularPrepared G A u UV j) = proj j (read j (Q j)) ∧
          ‖Q j - W‖ ≤ err j ∧ ‖Q j‖ ≤ ‖W‖ + err j := by
  classical
  intro D A V u s input bulk K L hInput hBulk hMass U proj read hU
  let Q j := if hj : j ≤ J then U j +
    (G.periodize D hκ.le hρ j (bulk j) (hBulk j hj) -
     G.periodize D hκ.le hρ j (input j) (hInput j hj)) else 0
  refine ⟨Q, ?_⟩
  intro j hj W
  have hAct : (sourceRGActionSetoid D j).r (input j) (bulk j) := by
    obtain ⟨hK, hL, hTK, hTL⟩ := hMass j hj
    cases j with
    | zero => exact T.nativeState_input_action_eq_prescription_zero_of_finiteAt hM hκ hρ hK hTK
    | succ j =>
      exact T.nativeState_input_action_eq_prescription_succ_of_finiteAt hM j hκ hρ hK hL hTK hTL
  obtain ⟨hBal, hRead, hErr⟩ := hU j hj
  obtain ⟨hNewBal, hNewRead, hNewErr, hNewMass⟩ :=
    physicalT3_nativePreparedChart_transport_of_ordinaryAction G D j hκ.le hρ
      (hInput j hj) (hBulk j hj) hAct (U j) hBal
  dsimp only [Q]
  rw [dite_eq_left hj]
  exact ⟨hNewBal, hRead.trans hNewRead.symm, hNewErr.trans_le hErr,
    hNewMass.trans (add_le_add_right hErr _)⟩

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
