-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongPlaneRooted
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumBareWindowControls
import Mathlib.Tactic

/-! # A cold site cap for the reserved planar patch activity -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal Topology

/-- At each prescribed positive budget, the cold plane envelope bounds the
size-reserved sum of the actual two patch activities. The Gram and packing
inputs may be supplied at each selected member after the threshold. -/
theorem uvUnaryPlanePatchActivity_siteCap_eventually_of_gram_and_packing
    {Ξ ι : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (C₀ : FirstStepFamilyConstants) {u m p η t B : ℝ}
    (hm : 0 ≤ m) (hp : 0 < p) (ht : 0 ≤ t) (htp : t ≤ p/8) (hB : 0 < B) :
    ∀ᶠ β : ℝ in atTop, let D := F.slice β
      ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
        (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
        (K : FirstStepFamilyData ι C₀) (z : ι)
        (W : HexCoord → CorrectGramSpace) (black : CorrectGramBlackForm → CorrectGramSpace)
        (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights z
          (3*C₀.ordinaryMass) u W black)
        (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
        (hmargin : 2*D.epsilon β - (freeDimerPressure K.weights-η) +
          (u^2/2+10*m) + η*Real.log (max 1 ((3*C₀.ordinaryMass)/u)) ≤ -p/2)
        (hpack : ∀ P, Q.planarFatPart P ≠ 0 →
          let S := (vacuumPlanarInputPatch L M true (.inl P)).2.2
          Real.exp ((freeDimerPressure K.weights-η)*(rgPlanarPatternSize P : ℝ)) ≤
            ‖(selectedPatchMatrix S K.weights).det‖ ∧
          (Fintype.card S.dual.Residual : ℝ) ≤ η*(rgPlanarPatternSize P : ℝ))
        (hsize : ∀ P, Q.planarFatPart P ≠ 0 →
          Real.log (1 + (p/8)⁻¹) ≤ (p/8)*(rgPlanarPatternSize P : ℝ)),
      let activity (P : TorusFirstTreesPlanarInput) :=
        ENNReal.ofReal (Real.exp (t * P.edges.card)) *
          ∑ c, vacuumPlanarSplitActivity Q K.weights L M black u m 0 c P
      ∀ x : HexVertex,
        (∑' P : TorusFirstTreesPlanarInput, if x ∈ P.support then activity P else 0) ≤
          ENNReal.ofReal B := by
  let k := 2 * vacuumPlanarThinBase C₀ u m * Real.exp t
  have hk : 0 ≤ k := by unfold k vacuumPlanarThinBase; positivity
  filter_upwards [uvUnaryPlanePatchActivity_siteCap_eventually_of_envelope F hk
    (show 0 < p/4 by positivity) hB] with β hcold
  intro D hβ ξ hξ Q K z W black hGram L M hmargin hpack hsize activity
  obtain ⟨hpattern, hfree⟩ := vacuumPlanarSplitActivity_withSizeReserve_le_of_gram_and_packing
    Q K z u m 0 p η hm le_rfl hp W black hGram L M hmargin hpack hsize ht htp
  refine hcold hβ ξ hξ activity hpattern fun e => ?_
  refine le_antisymm (le_trans (hfree e) ?_) bot_le
  simp

/-- The actual independent plane quartic mass keeps its own split
coefficient and residual determinant at the absorbed covariance. The
outgoing coordinates are supplied separately by the position window. -/
@[expose] noncomputable def uvUnaryPlaneQuarticMass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) (fast : Pt → ℂ)
    (P : TorusFirstTreesPlanarInput) (h : PlaneUnaryQuarticHistoryAt P) : ℝ≥0∞ :=
  let word := vacuumBarePlanarWords (fun _ : Fin 1 => P)
  let label := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun l => !(label l).2) h.val.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role h.val.1.property)
  let H : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun l k =>
    fast
      (torusFirstStepModeCoordinates (label (firstTreeRoleBlackSlot role h.val.1.property l)).1 -
        torusFirstStepModeCoordinates (label (firstTreeRoleWhiteSlot role h.val.1.property k)).1)
  ENNReal.ofReal (‖vacuumPlanarAllocatedAmplitude D β ξ weights P []‖ *
    ‖outerResidualIntegral h.val.2.1.val f.blackVertex f.whiteVertex h.val.2.2.1.val H‖)

/-- The actual plane mass on the collected unary histories satisfies
the rooted profile bound with the original pressure patch activity.
The packing guard also supplies the determinants used in the division. -/
theorem uvUnaryPlane_rootProfile_le_of_patchGram
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (black : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W black)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {m : ℝ} (hm : 0 ≤ m)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O 0 w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O 0 w q‖
        ∂(volume.prod volume)) ≤ m)
    (η : ℝ)
    (hpack : ∀ P : RGPlanarPattern, Q.planarFatPart P ≠ 0 →
      Real.exp ((freeDimerPressure K.weights-η)*(rgPlanarPatternSize P : ℝ)) ≤
        ‖(selectedPatchMatrix (vacuumPlanarInputPatch L M true (.inl P)).2.2 K.weights).det‖)
    {s sMax c δ : ℝ} (hs : 0 ≤ s) (hMax : s ≤ sMax) (hc : 0 ≤ c) (hδ : 0 < δ)
    (B : ℝ≥0∞) (g : Pt → ℝ≥0∞) (pin : HexCoord)
    (root : ∀ P, PlaneUnaryQuarticHistoryAt P → HexVertex)
    (hroot : ∀ P h, root P h ∈ P.support) :
    let activity P := ∑ tag, vacuumPlanarSplitActivity Q K.weights L M black u m 0 tag P
    (∀ z : HexVertex, (∑' P : TorusFirstTreesPlanarInput, if z ∈ P.support then
      ENNReal.ofReal (Real.exp ((2*δ) * (P.edges.card : ℝ))) * activity P else 0) ≤ B) →
    let mass := uvUnaryPlaneQuarticMass D β ξ K.weights (physicalVacuumNativeLatticeRow S.family S.member O 0)
    (∑' h : Σ P, PlaneUnaryQuarticHistoryAt P,
      (ENNReal.ofReal (Real.exp (c * Real.sqrt (s * vacuumInputConnectingLength h.1))) * mass h.1 h.2) *
        g (torusFirstStepModeCoordinates ((root h.1 h.2).1 - pin))) ≤
      (ENNReal.ofReal (Real.exp 4 * (384 / δ^4 * Real.exp (c^2 * sMax / (2*δ)))) * B) *
        (2 * ∑' z, g z) := by
  intro activity hB mass
  refine uvUnaryPlane_rootProfile_le_of_siteCap hs hMax hc hδ (Real.exp_nonneg 4)
    mass activity B (fun P h => ?_) g pin root hroot hB
  exact uvUnaryPlaneQuartic_residualMass_le_of_patchGram Q S O K hK u W black hGram L M hm
    hlocal hmass P h.val h.property.1 (fun tag htag => by
      rw [norm_ne_zero_iff]
      exact vacuumPlanarBareWindow_patchDet_ne_zero Q K.weights L M η hpack P tag htag)

end TiltedIsing.Impl.RG.Packet3
