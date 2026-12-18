-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberOuter
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberOuterExplicitRate
import TiltedIsing.Impl.RG.FirstTreesMarkedConvergence

public section

namespace TiltedIsing.V2

open Filter
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open scoped ENNReal

local instance : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The two first-step summability estimates on the actual dressed parameter
and first-step packet of a stopped trajectory. -/
@[expose] def TraceFirstStepV2_1 {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) : Prop :=
  (∀ U : Finset FieldOccurrence, U.Nonempty → FirstTreePhysicalSupport U →
    let n := firstTreeSupportWindowSize T.sites U
    let v := firstTreeWindowLabels T.sites n U
    Summable (fun i => ‖(monomialBasis n).coord v
      (firstStepFamilyCanonicalSourceSeriesTerm T.split T.packetOne.packingSize
        (T.packetOne.packing T.weight) (T.packetOne.K T.weight) T.parameter
        (fun _ => 1) 1 (firstTreeWindowSite T.sites n) i)‖)) ∧
  ∃ r : ℝ, 0 < r ∧ ∀ E, MovingFirstStepSourceDoubleSummable T.split
    (T.packetOne.K T.weight) T.packetOne.packingSize
    (T.packetOne.packing T.weight) T.sites T.parameter r E

/-- The selected comparison cap supplies both absolute series on every
stopped pick at a common cold threshold. -/
theorem traceFirstStepV2_1_of_outerCap {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {support : P188.Pos} (P : P188.Selection F W support)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (p : P188.Pos) (hPressure : ∀ i : W.weights, p.val ≤ freeDimerPressure i.val)
    (hOuter : VacuumPlanarMemberOuterCap P.P.C (16 / P.ε.val) p.val) :
    P188.Along P fun _ T => TraceFirstStepV2_1 T := by
  have hField : 1 ≤ 16 / P.ε.val :=
    (le_div_iff₀ P.ε.property.1).mpr (by linarith [P.ε.property.2])
  have hUnit : VacuumPlanarMemberOuterCap P.P.C 1 p.val := by
    refine (mul_le_mul_of_nonneg_right
      (firstStepFamilyExternalCostConstant_mono P.P.C ?_) (Real.sqrt_nonneg _)).trans hOuter
    exact mul_le_mul_of_nonneg_left hField (by positivity)
  obtain ⟨a, _, _, r, _, _, _, hr, hBounds⟩ :=
    vacuumPlanar_memberOuterBudgets_at_explicitRate P.P.K F.D hL hP ⟨1, one_pos⟩ le_rfl
      p.val p.property (fun i => P.P.weight_eq i ▸ hPressure i) hUnit
  filter_upwards [hBounds 1 one_pos] with β hβ
  intro h ξ i sites
  let T := P188.run P β h ξ i sites
  obtain ⟨hTree, _, hSource⟩ :=
    hβ (P.cold β h) ξ.val (coefficientRgSlopeMemSlice F.range ξ.property β)
      T.split i T.parameter P.P.packingSize (P.P.packing i) sites a le_rfl
  refine ⟨?_, r, hr, hSource⟩
  intro U hU hPhys
  let n := firstTreeSupportWindowSize sites U
  let v := firstTreeWindowLabels sites n U
  have hImage : v.image (firstTreeWindowOutput sites n) = U :=
    firstTreeWindowLabels_image sites n U (firstTreePhysicalSupport_subset_window sites U hPhys)
  obtain ⟨root, hroot⟩ : v.Nonempty := by
    by_contra hv
    rw [Finset.not_nonempty_iff_eq_empty.mp hv, Finset.image_empty] at hImage
    exact hU.ne_empty hImage.symm
  exact (firstTreeMarkedCoefficient_summable_of_norm_ne_top _ _ a.val root
    ((hTree n root).trans_lt ENNReal.ofReal_lt_top).ne v hroot).1

end TiltedIsing.V2
