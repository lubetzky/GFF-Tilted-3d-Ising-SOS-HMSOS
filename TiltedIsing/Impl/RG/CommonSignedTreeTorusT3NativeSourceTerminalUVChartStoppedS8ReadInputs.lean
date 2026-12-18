-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartS8Trajectory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartImageMemberProduction
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceSelection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Entry
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneMemberMassFactorial
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8Activities
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8BareMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8OrderedMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8ProductionCaps
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8ZeroImage
import TiltedIsing.Impl.RG.CriticalFlowNativeOuterCaps
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped ENNReal Topology

local instance stoppedS8ReadInputsOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The ordered word mass, bare position mass and signed zero-image production
hold together on the word disc of the selected receiving point. -/
theorem s8Stopped_zeroImageReadInputs_of_scaleCaps_and_markedBudget
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (hW : Nonempty W.weights)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    {a : ℝ} {pressure : {x : ℝ // 0 < x}}
    (hShort : S8SelectedShortCaps S a pressure.val) (hG : S8SelectedReceiverGuards S pressure)
    (hChartScale : S.s.val ≤ (vacuumPlanarAbsorbedChartMass_of_supportBound
      S.support.val pressure.val S.support.property hShort.pressure_pos).choose)
    (hBareScale : S.s.val ≤ (physicalFieldBarePlanar_summable_of_memberCaps_at_positive_degree
      F W hL hP S.support.property).choose)
    (hProductionScale : S.s.val ≤ (physicalT3_uvBulkSource_eq_bareImage_of_memberCaps
      F W hL hP S.support.property).choose)
    {σ : NNReal} (hσ : 0 < σ) {B : ℝ≥0∞} (hB : B < ⊤)
    (hMarked : ∀ᶠ β : ℝ in atTop, ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β),
      firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree σ ≤ B) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ β : ℝ in atTop, ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
      (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
          ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
      (c : SourceCriticalCoordinates) {E : Finset CoefficientRgEdge}
      (X : CoefficientRgFiniteSource E), ‖X‖ ≤ 1 / (2 * L * ((E.card : ℝ) + 1)) →
    let T := p.toNativeTrajectory hm c
    let J := Σ m : ℕ, Fin (m+1) → E
    (∀ n a, 2 ≤ n → Summable (fun z : J × (Fin n → Pt) =>
      ‖T.correctedSource (List.ofFn (Subtype.val ∘ z.1.2)) n a z.2 * ∏ i, X (z.1.2 i)‖)) ∧
    ∀ (I : Finset (Fin (2 * p.G.modes))), 2 ≤ I.card → Even I.card → ∀ j : J,
      let marks := Subtype.val ∘ j.2
      let Q k := Σ owner : Fin (j.1+1) → Fin (k+1), VacuumPlanarTuple p.T marks owner
      let Hist k (v : Q k) := PhysicalFieldBarePlanarHistory v.2.val.1 p.G.modes
      let bare k (v : Q k) (h : Hist k v) := physicalFieldBarePlanarCutoffRow
        (F.D.slice β) β p.ξ.val (S.P.K p.i).weights p.G p.frame T.outer marks v.1 v.2 h 0 I
      let proj := ExteriorAlgebra.map (p.G.projection T.native 0)
      Summable (fun i : Σ v : (Σ k, Q k), Hist v.1 v.2 => ‖bare i.1.1 i.1.2 i.2‖) ∧
      (monomialBasis p.G.modes).coord I (proj
        ((physicalKernelGrid p.G (movingNativeChart T.outer)).source 0
          (T.correctedSource (List.ofFn marks)))) =
        ∑' k, ∑' i : {i : Σ v : Q k, Hist k v // i.1.2.val.2 = 0}, bare k i.val.1 i.val.2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hNumerical, _⟩ := hShort.analytic
  have hDegree : 2 * S.ρ * Real.sqrt S.s.val / min 1 S.markDegree.val < 1 :=
    hNumerical.activities.2.2.2.1
  obtain ⟨L, hLPos, hWord⟩ :=
    s8Stopped_orderedMass_of_receiverGuards_and_markedBudget hG hσ hB hDegree hMarked
  obtain ⟨b, κ, ρ, δ, Ci, Cg, Cp, Ci', Cg', Cp', μ, mass, R, dOrd, hκ, hρ, hδ, hμ, hMass,
    hR, hs₁, hSpatial, hBudget, hShell, hActivities⟩ :=
    s8Stopped_outerActivities_of_selection S hW hL hP
  have hBare := s8Stopped_barePositionMass_of_memberScaleCap hL hP S hBareScale
  have hProd := s8Stopped_bareImageCoordinates_of_selectedShortCaps_and_outerActivities
    hL hP S hShort hChartScale hProductionScale
  refine ⟨L, hLPos, ?_⟩
  filter_upwards [hWord, hActivities, hBare, hProd] with β hWord hActivities hBare hProd
  intro Nseed p hm c E X hX T J
  refine ⟨hWord p hm c X hX, ?_⟩
  intro I hI hEven j marks Q Hist bare proj
  have hNonempty : I.Nonempty := Finset.card_pos.mp (by omega)
  have hAct := hActivities p (marks 0)
  have hK := hAct.2.2.2.1
  obtain ⟨_, hEnv, _⟩ := hAct.2.2.2.2
  have hScale : infraredScale (S.P.O p.i p.y).shell 0 = S.s.val := T.outerScale_zero_eq
  have hImage := hProd p marks I hI hEven b S.markDegree hρ hμ hMass hR
    hAct hK hEnv hScale.symm hs₁ hSpatial hδ.le (hShell p.i p.y) hBudget
  exact ⟨hBare p marks I hNonempty,
    s8Stopped_zeroImageCoordinates_of_bareImageProduction p hm c b S.markDegree hK marks I hImage⟩

end TiltedIsing.Impl.RG.Packet3
