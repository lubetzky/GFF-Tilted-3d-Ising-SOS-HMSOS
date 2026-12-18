-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortSignedMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortMarkAssignment
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortReserve
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical ENNReal InnerProductSpace

/-- Price the signed covariance marks on the unassigned short fibre using the
projected patch cap, retaining the endpoint reserve used in the short sum. -/
theorem physicalT3_uvSmoothChart_shortMark_le_of_reservedStencil
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {hβ : β ∈ D.betaRange} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData)
    (weight : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ weight / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart weight)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus weight‖ ‖liquidRootMinus weight‖ < Real.pi)
    (hcut : cut.cutoff = firstParametersCutoff weight d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus weight - liquidRootMinus weight‖)
    (r : ℝ) (hr : r ≠ 0)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E)
    (i : PhysicalT3UVChartFibre T e) (hi : VacuumRegularInputs D i.2.2.1.val)
    (L : ℕ+) (Pmatch : Dimers.PlaneHoneycombMatching)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U₀ W₀ : HexCoord → K) (hU₀ : ∀ x, ‖U₀ x‖ ≤ η/4) (hW₀ : ∀ x, ‖W₀ x‖ ≤ η/4)
    (hplane : ∀ x z, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight weight d * G.twist d *
        physicalVacuumNativeSiteImage S O 0 (x + honeycombOffset d) z 0) =
        (if x = z then 1 else 0) + ⟪U₀ x,W₀ z⟫_ℂ)
    {M μ a : ℝ} (hM₀ : 0 ≤ M) (hμ : 0 < μ) (ha : 0 < a) (ha₁ : a ≤ 1)
    (activity : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) → ℝ≥0∞) :
    let j : Fin 2 := 0
    let k := i.1
    let owner := i.2.1
    let p : VacuumRegularTorusAllocatedTuple D T e owner := ⟨i.2.2.1.val,hi,i.2.2.1.property⟩
    let h := i.2.2.2
    let ref := vacuumRegularLiftReference D T hT e owner p
    let patch v tag := vacuumPlanarInputPatch L Pmatch tag (ref.endpoint v)
    let patchT v tag := vacuumFirstChange_projectPatch T L Pmatch tag (ref.endpoint v) (ref.embedded v)
    let det v tag := ‖(rgTorusPatchMatrix (patchT v tag)
      (torusEntropyPatches_actualBerezinPatchKernel T weight G.twist)).det‖
    let coeff v tag := vacuumTorusEndpointSplitMass Q hT cut.cutoff.weights G.twist tag (p.val v)
    let charge v := if (p.val v).isRight then a else 1
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
    let mass (x : HexCoord) := firstIntegrationSpatialWeight μ x *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j x‖
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      (∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : χs, ‖(fun k => kasteleynSymbol weight k * symbol k - 1)
        (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    Summable mass → (∑' x, mass x) ≤ M →
    (∀ (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) (x z : HexCoord),
      (x : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (z : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      HasSum (physicalVacuumNativeSiteImage S O j x z) (C i k)) →
    (∀ v tag, coeff v tag ≠ 0 → det v tag ≠ 0) →
    let hist := physicalT3_uvSmoothChartRegularHistory D e i hi
    let u := hist.shortestLift hT
    hist.treeLength hT u < vacuumTreeSystole T / 4 →
    let slots := firstTreeInputSlotLabel (physicalTorusOuterWords p.val)
    let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) h.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords p.val))
      (firstTreeBalancedRoleEnum role h.1.property)
    let es := firstTreeRoleExternalSlot role h.1.property
    let gauge l := if (slots (es l)).2 = 0 then
      torusFirstTreesBlackSiteGauge G.twist (hist.liftedSlot hT u (es l))
      else torusFirstTreesWhiteSiteGauge G.twist (hist.liftedSlot hT u (es l))
    let sign := ((m+1).factorial : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ * f.wickSign *
      (contractionHistorySign h.2.2.val : ℂ) * ∏ l, gauge l
    let sumMarks :=
      ∑' c, ‖physicalFieldRegularShortCovarianceMark D β ξ hT G cut S O r j sign hist u c‖
    let bs := firstTreeRoleBlackSlot role h.1.property
    let ws := firstTreeRoleWhiteSlot role h.1.property
    let cov : Matrix _ _ ℂ := fun b w =>
      (vacuumShortQuotientLine T mass (rgBerezinCoordinateIndex T (slots (bs b)).1)
        (rgBerezinCoordinateIndex T (slots (ws w)).1) : ℂ)
    let price := 4*Real.exp 4
    let scale := Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
      (η⁻¹ + 2*(M*price)/η^2)
    let reserved v := ENNReal.ofReal (Real.exp (-η *
      ((physicalTorusOuterWords (fun _ : Fin 1 => p.val v) 0).length : ℝ))) * activity (p.val v)
    (∀ v, (∑ tag, ENNReal.ofReal (charge v * coeff v tag / det v tag *
      (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (patch v tag).2.2.Residual) *
      Real.exp (5*η*((patch v tag).1 : ℝ)))) ≤ activity (p.val v)) →
    ENNReal.ofReal (a^(m+1) * sumMarks) ≤
      (∏ v, reserved v) * ENNReal.ofReal
        (scale * ‖contractionCovarianceProduct cov h.2.2.val‖ *
          price^(firstTreeRoleCount role .external+k)) /
        ((k+1).factorial : ℝ≥0∞) / ((m+1).factorial : ℝ≥0∞) := by
  intro j k owner p h ref patch patchT det coeff charge C mass symbol χs
    hSpec hRest hf hM hImg hdet hist u hShort slots role f es gauge sign sumMarks bs ws cov price scale reserved hActivity
  let mode : Fin G.modes := G.grid.symm (0, 1)
  let out : Fin h.degree → Fin (2*G.modes) := fun _ =>
    ⟨mode.val, mode.isLt.trans_le (by omega)⟩
  let assigned : PhysicalFieldRegularAllocatedHistory D T e k G.modes :=
    ⟨owner,p,(h.assign out).2⟩
  have hMatch := physicalT3_uvSmoothChart_shortestLift_assign D hT e i hi out
  have hShort' : assigned.treeLength hT (assigned.shortestLift hT) < vacuumTreeSystole T / 4 :=
    hMatch.2 ▸ hShort
  have hSigned := physicalFieldRegularShort_signedMass_le_of_stencilMass D β ξ Q hT G cut S O
    weight d hd hangle hchart hscale hO hinside hcut hsep r hr e j owner p L Pmatch
    hy₀ hy₁ hy₂ hη hA₀ hA₀η U₀ W₀ hU₀ hW₀ hplane hM₀ hμ ha ha₁ (h.assign out).2
    hSpec hRest hf hM hImg hdet
  let part v tag := ENNReal.ofReal (charge v * coeff v tag / det v tag *
    (Real.exp (3*η*((patch v tag).1 : ℝ)) *
      (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (patch v tag).2.2.Residual)))
  let scalar := ENNReal.ofReal
    (scale * ‖contractionCovarianceProduct cov h.2.2.val‖ * price^(h.degree+k))
  let assignedMass := ∑' c,
    ‖physicalFieldRegularShortCovarianceMark D β ξ hT G cut S O r 0 sign assigned
      (assigned.shortestLift hT) c‖
  change ENNReal.ofReal (a^(m+1) *
      (if assigned.treeLength hT (assigned.shortestLift hT) < vacuumTreeSystole T / 4
        then assignedMass else 0)) ≤
    (∏ v, ∑ tag, part v tag) * scalar / ((k+1).factorial : ℝ≥0∞) / ((m+1).factorial : ℝ≥0∞)
    at hSigned
  rw [ite_eq_left hShort'] at hSigned
  have hMarks := physicalT3_uvSmoothChart_shortMark_assign D β ξ hT G S O cut r e i hi out sign
  have hCap v :=
    physicalT3_uvShortSmooth_patchCost_le_of_slotReserve (p.val v) (ref.endpoint v)
      (ref.embedded v) (ref.projects v) L Pmatch η
      (fun tag => charge v * coeff v tag / det v tag *
        (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (patch v tag).2.2.Residual))
      (activity (p.val v)) (hActivity v)
  have hProduct : (∏ v, ∑ tag, part v tag) ≤ ∏ v, reserved v := by
    refine Finset.prod_le_prod' fun v _ => ?_
    refine (le_of_eq ?_).trans (hCap v)
    apply Finset.sum_congr rfl
    intro tag _
    dsimp only [part]
    congr 1
    ring
  change ENNReal.ofReal (a^(m+1) * sumMarks) ≤
    (∏ v, reserved v) * scalar / ((k+1).factorial : ℝ≥0∞) / ((m+1).factorial : ℝ≥0∞)
  rw [show sumMarks = assignedMass from hMarks]
  refine hSigned.trans ?_
  simp only [div_eq_mul_inv]
  exact mul_le_mul' (mul_le_mul' (mul_le_mul' hProduct le_rfl) le_rfl) le_rfl

end TiltedIsing.Impl.RG.Packet3
