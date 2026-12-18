-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarWeightedOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitRootedOrder
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeOmittedReserve
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarWeightedOrder
import Mathlib.Tactic

/-! # Branching bound on the spatially reserved planar vacuum histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Matrix MeasureTheory Lozenge Transfer Weak51
open scoped ENNReal

/-- At every connected order, sum the native planar vacuum with a weight on
each selected line and a reserve on every endpoint. Root at the first source
and keep the allocation factorial for all other source incidences. -/
theorem physicalVacuumBarePlanarCutoff_weightedAllocatedMass_of_rootedActivity
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData) (j : Fin 2)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M c P).2.2 K.weights).det ≠ 0)
    (weight : HexCoord → ℝ) (hweight : ∀ x, 0 ≤ weight x)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w q‖
        ∂(volume.prod volume)) ≤ m)
    {n k : ℕ} (e : Fin (n+1) → CoefficientRgEdge) (owner : Fin (n+1) → Fin (k+1))
    (F : TorusFirstTreesPlanarInput → ℝ) (hF : ∀ P, 0 ≤ F P)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (G d : ℝ≥0∞) :
    let line := vacuumPlanarAbsorbedLine (fun x =>
      (weight x : ℂ) * physicalVacuumNativeLatticeRow S.family S.member O j x)
    let activity P := ENNReal.ofReal (F P) * ∑ c,
      vacuumPlanarSplitActivity Q K.weights L M B u m a c P
    let reserved P := ENNReal.ofReal (Real.exp (δ * P.edges.card)) * activity P
    (∀ x, (∑' y, line x y) ≤ G) →
    (∀ x : HexVertex, (∑' P, if x ∈ P.support then reserved P *
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal η) P.support else 0) ≤ d) →
    4 * (G * d / ENNReal.ofReal η) ≤ 1/4 →
    (∑' i : Σ p : VacuumPlanarTuple T e owner, VacuumBarePlanarHistory p.val.1,
      ENNReal.ofReal ((∏ v, F (i.1.val.1 v)) *
        vacuumBarePlanarLineWeight i.1.val.1 weight i.2 *
        ‖((a^(n+1) : ℝ) : ℂ) * physicalVacuumBarePlanarCutoffRow D β ξ K.weights S O e owner i.1 i.2 j‖)) ≤
      d * (1/4)^k * ENNReal.ofReal (δ⁻¹ ^ n * sourceAllocationFactor owner) := by
  intro line activity reserved hline hroot hbranch
  let row (p : VacuumPlanarTuple T e owner) (i : VacuumBarePlanarHistory p.val.1) :=
    ((∏ v, F (p.val.1 v)) * vacuumBarePlanarLineWeight p.val.1 weight i : ℝ) *
      (((a^(n+1) : ℝ) : ℂ) * physicalVacuumBarePlanarCutoffRow D β ξ K.weights S O e owner p i j)
  have hw (p : VacuumPlanarTuple T e owner) (i : VacuumBarePlanarHistory p.val.1) :
      0 ≤ (∏ v, F (p.val.1 v)) * vacuumBarePlanarLineWeight p.val.1 weight i := by
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => hF _)
      (vacuumBarePlanarLineWeight_nonneg _ _ hweight _)
  have hrow (p : VacuumPlanarTuple T e owner) (i : VacuumBarePlanarHistory p.val.1) :
      ‖row p i‖ = (∏ v, F (p.val.1 v)) * vacuumBarePlanarLineWeight p.val.1 weight i *
        ‖((a^(n+1) : ℝ) : ℂ) * physicalVacuumBarePlanarCutoffRow D β ξ K.weights S O e owner p i j‖ := by
    simp only [row, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw p i)]
  have htuple (p : VacuumPlanarTuple T e owner) :
      (∑' h : VacuumBarePlanarHistory p.val.1, ENNReal.ofReal ‖row p h‖) ≤
        firstTreePatternTupleWeight TorusFirstTreesPlanarInput.support activity line p.val.1 /
          ((k+1).factorial : ℝ≥0∞) / ((n+1).factorial : ℝ≥0∞) := by
    have hP : 0 ≤ ∏ v, F (p.val.1 v) := Finset.prod_nonneg fun _ _ => hF _
    simp_rw [hrow, mul_assoc (∏ v, F (p.val.1 v)), ENNReal.ofReal_mul hP,
      ENNReal.tsum_mul_left]
    dsimp only [activity]
    rw [vacuumFirstChange_tupleWeight_mul_endpointFactors, mul_div_assoc, mul_div_assoc,
      ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => hF _)]
    exact mul_le_mul_of_nonneg_left
      (physicalVacuumBarePlanarCutoff_orderedTupleBound_of_selectedWeight Q S O j K hK u W B hGram
        L M m a hm ha ha₁ hdet weight hweight hlocal hmass e k owner p) bot_le
  have hmajor := vacuumTreeSplit_planarAllocated_mass_le_of_tupleBounds T e owner row activity line hδ htuple
  have hmass := vacuumTreeSplit_fixedOwner_rootedOrder_le k (owner 0)
    TorusFirstTreesPlanarInput.support reserved line
    (fun x y => by
      dsimp only [line, vacuumPlanarAbsorbedLine]
      rw [add_comm (ENNReal.ofReal ‖_‖)]) η hη G d hline hroot (blackVertex (e 0).1)
  rw [ENNReal.tsum_sigma']
  simp_rw [← hrow]
  exact hmajor.trans (mul_le_mul_of_nonneg_right
    (hmass.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hbranch k) bot_le)) bot_le)

end TiltedIsing.Impl.RG.Packet3

