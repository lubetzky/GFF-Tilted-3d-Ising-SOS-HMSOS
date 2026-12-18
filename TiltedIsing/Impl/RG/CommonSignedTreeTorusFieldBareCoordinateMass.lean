-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldPlanarPatchMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldOutputMass
import Mathlib.Tactic

/-! # Put the emitted wave bound on the actual bare BBF fibre -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge MeasureTheory Transfer Weak51

/-- The output labels are summed before the native residual estimate,
including at a singular patch. The bound on the selected rows may use
a spatial weight on the tree-line product while keeping the original
absorbed covariance in the minor. -/
theorem physicalFieldBarePlanar_weightedAssignmentMass_mul_patchDet_le
    {C₀ : FirstStepFamilyConstants} {r : ℕ} {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (D : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hD : ∀ x, D.covariance.kernel S.member x =
      dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation D.covariance D.weights S.member
      (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (fat : Fin (r+1) → Bool)
    (P : Fin (r+1) → TorusFirstTreesPlanarInput) (m : ℝ) (hm : 0 ≤ m)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w q‖
        ∂(volume.prod volume)) ≤ m)
    (hJet : ∀ i, ‖physicalTorusUVJetFactor G S O j i - 1‖ ≤ 1/2)
    (i : PhysicalFieldBarePlanarHistory P G.modes) (out : Finset (Fin (2*G.modes)))
    (weighted : HexCoord → ℂ) :
    let patch v := (vacuumPlanarInputPatch L M (fat v) (P v)).2.2
    let words := vacuumBarePlanarWords P
    let label := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (fun l => !(label l).2) i.1.val
    let hRole := i.1.property
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
      (firstTreeBalancedRoleEnum role hRole)
    let q := firstTreeRoleCount role .fastBlack
    let d := firstTreeRoleCount role .external
    let X := label ∘ firstTreeRoleExternalSlot role hRole
    let wave := physicalFieldBarePlanarRetainedWave G S O j ∘ X
    let pos l k := torusFirstStepModeCoordinates (label (firstTreeRoleBlackSlot role hRole l)).1 -
      torusFirstStepModeCoordinates (label (firstTreeRoleWhiteSlot role hRole k)).1
    let A : Matrix (Fin q) (Fin q) ℂ := fun l k =>
      physicalVacuumNativeLatticeRow S.family S.member O j (pos l k)
    let Aw : Matrix (Fin q) (Fin q) ℂ := fun l k => weighted (pos l k)
    let tree := i.2.1.val
    let h := i.2.2.1.val
    let emitted (a : Fin d → Fin (2*G.modes)) :=
      (∏ l, wave l (a l)) *
        (monomialBasis G.modes).coord out (ExteriorAlgebra.ιMulti ℂ d (fun l => Pi.single (a l) 1))
    let mass := ‖contractionCovarianceProduct Aw h‖ *
      ‖outerResidualIntegral tree f.blackVertex f.whiteVertex h A‖
    let K := 2 / Real.sqrt (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)
    (∑ a, mass * ‖emitted a‖) * (∏ v, ‖(selectedPatchMatrix (patch v) D.weights).det‖) ≤
      (∏ v, vacuumPlanarPatchGramCost (u := u) (M := m) (patch v) D.weights B) *
        Real.exp ((d : ℝ) + 2*r) * ‖contractionCovarianceProduct Aw h‖ *
        (out.card.factorial : ℝ) * K^out.card := by
  intro patch words label role hRole f q d X wave pos A Aw tree h emitted mass K
  have hLabel : (∑ a, ‖emitted a‖) ≤ (out.card.factorial : ℝ) * K^out.card :=
    physicalFieldBarePlanar_emittedMass_le_of_reserve G S O j X out hJet
  have hDet : ‖outerResidualIntegral tree f.blackVertex f.whiteVertex h A‖ *
      (∏ v, ‖(selectedPatchMatrix (patch v) D.weights).det‖) ≤
      (∏ v, vacuumPlanarPatchGramCost (u := u) (M := m) (patch v) D.weights B) *
        Real.exp ((d : ℝ) + 2*r) :=
    physicalFieldBarePlanar_residual_mul_patchDet_le_of_localMass S.family S.member O j D hD u W B hGram
      L M fat P m hm hlocal hmass i
  rw [← Finset.mul_sum]
  calc
    _ = (‖outerResidualIntegral tree f.blackVertex f.whiteVertex h A‖ *
          (∏ v, ‖(selectedPatchMatrix (patch v) D.weights).det‖)) *
        ‖contractionCovarianceProduct Aw h‖ * (∑ a, ‖emitted a‖) := by unfold mass; ring
    _ ≤ ((∏ v, vacuumPlanarPatchGramCost (u := u) (M := m) (patch v) D.weights B) *
        Real.exp ((d : ℝ) + 2*r) * ‖contractionCovarianceProduct Aw h‖) *
          ((out.card.factorial : ℝ) * K^out.card) := by
      have hPos : 0 ≤ ∏ v, vacuumPlanarPatchGramCost (u := u) (M := m) (patch v) D.weights B := by
        unfold vacuumPlanarPatchGramCost
        positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_right hDet (norm_nonneg (contractionCovarianceProduct Aw h))) hLabel
        (Finset.sum_nonneg (fun a _ => norm_nonneg (emitted a))) (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3

