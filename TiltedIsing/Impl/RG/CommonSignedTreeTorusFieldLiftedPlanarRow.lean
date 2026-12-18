-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldEmittedLift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitRows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularRows
import Mathlib.Tactic

/-! # Transport the lifted field row to its original planar tuple -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- The allocated field history uses the regular tuple lift with all its
relative images. The emitted labels do not participate in this reindexing. -/
@[expose] noncomputable def PhysicalFieldRegularAllocatedHistory.planarLiftEquiv
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge}
    {k m n : ℕ} {word : Fin (m+1) → E}
    (a : PhysicalFieldRegularAllocatedHistory D T word k n) :
    a.Lifts hT ≃
      {u : {u : VacuumPlanarTuple T (Subtype.val ∘ word) a.1 // VacuumPlanarTupleRegular D u} //
        vacuumRegularPlanarTupleProject D T hT word a.1 u = a.2.1} :=
  let R := vacuumRegularLiftReference D T hT word a.1 a.2.1
  vacuumRegularPlanarTupleFibreEquiv D T hT word a.1 a.2.1 R.endpoint R.embedded R.projects
    R.small R.source R.incident R.aligned

/-- The plane row on the split history is the regular ordered BBF
entry of the translated tuple. The source and connected factorials,
output assignment and both retained masks are preserved. -/
theorem physicalFieldRegularPlaneTreeRow_eq_coordinateEntry_of_plateau
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ) (hr : r ≠ 0) (j : Fin 2)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (hslow : ∀ i ∈ coefficientRgRetainedCutoffModes O 0
      (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) ∘ G.grid),
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    {E : Finset CoefficientRgEdge} {k m : ℕ} {word : Fin (m+1) → E}
    (U : Finset (Fin (2*G.modes))) (a : PhysicalFieldRegularAllocatedHistory D T word k G.modes)
    (u : a.Lifts hT) :
    let i := a.outer
    let t := (a.planarLiftEquiv hT u).val.val
    let W := physicalTorusOuterWords i.1
    let label := firstTreeInputSlotLabel W
    let x := a.liftedSlot hT u
    let C : Matrix (Fin (Fintype.card (FirstTreeInputSlot W))) _ ℂ := fun b d =>
      physicalVacuumNativeLatticeRow S.family S.member O j
        (torusFirstStepModeCoordinates (x b) - torusFirstStepModeCoordinates (x d))
    let ext l := physicalFieldBarePlanarRetainedWave G S O j (x l, decide ((label l).2 = 0))
    let marks := vacuumLiftedSourceEdge T (Subtype.val ∘ word) t.val.2
    let amp v := vacuumPlanarAllocatedAmplitude D β ξ cut.cutoff.weights (t.val.1 v)
      (sourceAllocatedDirections a.1 marks v)
    physicalFieldRegularPlaneTreeRow D β ξ hT G cut S O r j U a u =
      (((m+1).factorial : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ * ∏ v, amp v) *
        torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily W)
          (fun l => (label l).2 != 0) id id ext U i.2 := by
  classical
  intro i t W label x C ext marks amp
  let role := firstTreeChoiceRole (fun l => (label l).2 != 0) i.2.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily W)
    (firstTreeBalancedRoleEnum role i.2.1.property)
  let es := firstTreeRoleExternalSlot role i.2.1.property
  let out := i.2.2.2.2
  let L := physicalTorusUVRetainedSiteMap G S O cut r G.sites j
  let gauge l := if (label l).2 = 0 then torusFirstTreesBlackSiteGauge G.twist (x l)
    else torusFirstTreesWhiteSiteGauge G.twist (x l)
  have hleg l : L (physicalTorusOuterWordVector (label l)) = gauge l • ext l := by
    have hz := (a.liftedSlot_spec hT u l).1
    simpa only [physicalTorusOuterWordVector, Bool.decide_coe, decide_eq_true_eq, gauge, ext]
      using physicalFieldRetainedSiteMap_eq_gauge_smul_wave G S O cut r hr j hsep hslow
        (x l, decide ((label l).2 = 0)) (label l).1 hz
  have hprod :
      (∏ l, L (physicalTorusOuterWordVector (label (es l))) (out l)) =
        (∏ l, gauge (es l)) * ∏ l, ext (es l) (out l) := by
    simp only [hleg, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  have hg : (∏ l, gauge (es l)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro l _
    dsimp only [gauge]
    split
    · exact mul_ne_zero (Complex.exp_ne_zero _)
        ((torusFirstStepOrientationCharacter G.twist).val_isUnit _).ne_zero
    · exact inv_ne_zero ((torusFirstStepOrientationCharacter G.twist).val_isUnit _).ne_zero
  let wSign := (monomialBasis G.modes).coord U
    (ExteriorAlgebra.ιMulti ℂ _ (fun l => Pi.single (out l) 1))
  let α : ℂ := ((m+1).factorial : ℂ)⁻¹
  let connectedFactor : ℂ := ((k+1).factorial : ℂ)⁻¹
  let gProduct := ∏ l, gauge (es l)
  let eProduct := ∏ l, ext (es l) (out l)
  have cancelGauge (base A W G : ℂ) (hG : G ≠ 0) :
      (base * (G * A) * W) * G⁻¹ = base * A * W := by
    rw [show (base * (G * A) * W) * G⁻¹ = (base * A * W) * (G * G⁻¹) from by ring,
      mul_inv_cancel₀ hG, mul_one]
  have hsign : physicalTorusFieldOrderSign (m+1) L U i * gProduct⁻¹ =
      α * connectedFactor * f.wickSign * (contractionHistorySign i.2.2.2.1.val : ℂ) * eProduct * wSign := by
    unfold physicalTorusFieldOrderSign
    change (α * connectedFactor * f.wickSign * (contractionHistorySign i.2.2.2.1.val : ℂ) *
      (∏ l, L (physicalTorusOuterWordVector (label (es l))) (out l)) * wSign) * gProduct⁻¹ = _
    let pref := α * connectedFactor * f.wickSign * (contractionHistorySign i.2.2.2.1.val : ℂ)
    exact (congrArg (fun E : ℂ => (pref * E * wSign) * gProduct⁻¹) hprod).trans
      (cancelGauge pref eProduct wSign gProduct hg)
  let bs := firstTreeRoleBlackSlot role i.2.1.property
  let ws := firstTreeRoleWhiteSlot role i.2.1.property
  change outerBBFProduct i.2.2.1.val f.blackVertex f.whiteVertex i.2.2.2.1.val
    (physicalTorusFieldOrderSign (m+1) L U i * gProduct⁻¹) amp (C.submatrix bs ws) = _
  exact (congrArg
    (fun sign => outerBBFProduct i.2.2.1.val f.blackVertex f.whiteVertex i.2.2.2.1.val
      sign amp (C.submatrix bs ws)) hsign).trans
    (outerBBFProduct_eq_scaledCoordinate f (C.submatrix bs ws) (ext ∘ es) U
      i.2.2.1.val i.2.2.2.1.val out α connectedFactor amp)

end TiltedIsing.Impl.RG.Packet3

