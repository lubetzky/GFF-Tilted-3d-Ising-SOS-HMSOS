-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonOrdinaryRows

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped ENNReal

local instance stoppedComparisonOrdinaryPayloadOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The ordinary part of the comparison callback keeps the initializer's
charts, their regular readout and the linear terminal bound. The same
charts also supply the wider decoded ordinary input for the sourced restart. -/
theorem s8Stopped_comparisonOrdinaryPayload_of_initializedPrefix
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β : ℝ} {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
    (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
      S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
        ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
    (critical : SourceCriticalCoordinates) (E : Finset CoefficientRgEdge) (rUV : ℝ)
    (C : JetFlowConstants) {κ κWide b Aerr bulkError rate c Mterm : ℝ}
    (hκ : 0 ≤ κ) (hκWide : κ ≤ κWide) (hCalc : κWide ≤ C.κ)
    (hRate : c ≤ rate) (hBulk : 0 ≤ bulkError) :
    let d := coefficientRgMovingScale S.Cd S.cd β
    let T := p.toNativeTrajectory hm critical
    let A := movingNativeChart (S.P.O p.i p.y)
    let Γ := torusFirstStepModePeriodLattice p.T
    let J := p.frame.J
    let s := infraredScale T.native.shell
    let u := PhysicalT2BulkHistory.state A T.compensated
    let V := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated
    let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β p.ξ.val p.hT p.G p.frame
      (S.P.O p.i p.y) (S.P.cut p.i) rUV p.G.sites E (0 : CoefficientRgFiniteSource E)
    let project j := ExteriorAlgebra.map (p.G.projection T.native j)
    let Read (Q : ℕ → FiniteVolumeJetChart Γ) j := WitnessGridChartBalanced (Q j) ∧
      project j (physicalT3NativeRegularPrepared p.G A u UV j) =
        project j (p.G.read T.native κ C.ρ j (Q j))
    let hρ := zero_lt_one.trans_le C.rho_ge_one
    let P (hV : ∀ j, (V j).FiniteAt κ C.ρ (s j)) j :=
      p.G.periodize T.native hκ hρ j (V j) (hV j)
    (Aerr * d ≤ min b bulkError) →
    ∀ (hV : ∀ j, (V j).FiniteAt κ C.ρ (s j)) (Q : ℕ → FiniteVolumeJetChart Γ),
    (∀ j, (V j).FiniteAt C.κ C.ρ (s j)) →
    (∀ j ≤ J, Read Q j ∧ ‖Q j - P hV j‖ ≤
      Aerr * d * Real.exp (-rate * Real.sqrt ((p.T.scale : ℝ) * s j)) ∧
      max ‖Q j‖ ‖P hV j‖ ≤ b + Aerr * d) →
    ‖Q J‖ ≤ Mterm * d →
    (∀ j < J, max ‖Q j‖ ‖P hV j‖ ≤ 2 * b ∧ ‖Q j - P hV j‖ ≤
      bulkError * Real.exp (-c * Real.sqrt ((p.T.scale : ℝ) * s j))) ∧
    (∀ j ≤ J, Read Q j) ∧ ‖Q J‖ ≤ Mterm * d ∧
    ∃ hw : ∀ j, (V j).FiniteAt κWide C.ρ (s j), ∀ j ≤ J,
      finiteVolumeJetChartDecode Γ κ C.ρ (s j) (P hV j) =
        finiteVolumeJetChartDecode Γ κWide C.ρ (s j)
          (p.G.periodize T.native (hκ.trans hκWide) hρ j (V j) (hw j)) := by
  intro d T A Γ J s u V UV project Read hρ P hCold hV Q hFinite hOrd hTerm
  obtain ⟨hw, hRows⟩ :=
    s8Stopped_comparisonOrdinaryRows_of_coldPrefix p.G T.native V J Q
      hκ hρ hκWide hCalc hRate hBulk hCold hV hFinite
      (fun j hj => ⟨(hOrd j hj).2.2, (hOrd j hj).2.1⟩)
  exact ⟨fun j hj => ⟨(hRows j hj.le).1, (hRows j hj.le).2.1⟩,
    fun j hj => (hOrd j hj).1, hTerm, hw, fun j hj => (hRows j hj).2.2⟩

end TiltedIsing.Impl.RG.Packet3
