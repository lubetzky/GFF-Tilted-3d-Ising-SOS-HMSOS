-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortScalarPoint
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortAllocatedMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusEndpointSplit
import Mathlib.Tactic

/-! # Split short marked histories into their thin and fat activities -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer
open scoped Classical ENNReal InnerProductSpace

private theorem shortActivity_rearrange (line scale reserve price sign amp : ℝ) (k n : ℕ) :
    line * (scale * reserve * price^k) * ((sign * amp) * price^n) =
      amp * (reserve * (scale * sign * line * price^(n+k))) := by
  rw [pow_add]
  ac_rfl

private theorem shortActivity_scale (a mass det amp cost budget : ℝ)
    (ha : 0 ≤ a) (hm : 0 ≤ mass) (hamp : 0 ≤ amp) (hc : 0 ≤ cost)
    (h : mass * det ≤ amp * (cost * budget)) :
    ENNReal.ofReal (a*mass) * ENNReal.ofReal det ≤
      ENNReal.ofReal (a*amp) * (ENNReal.ofReal cost * ENNReal.ofReal budget) := by
  rw [← ENNReal.ofReal_mul (mul_nonneg ha hm), ← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_mul (mul_nonneg ha hamp), mul_assoc, mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h ha)

/-- At a short scalar history the projected determinant can be paid
by the original thin and fat activities. The root retains the source
charge and the full cost of the emitted word. -/
theorem physicalFieldRegularShort_chargedScalarMass_le_of_stencilMass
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
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2) (owner : Fin (m+1) → Fin (k+1))
    (p : VacuumRegularTorusAllocatedTuple D T e owner) (L : ℕ+) (Pmatch : Dimers.PlaneHoneycombMatching)

    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U₀ W₀ : HexCoord → K) (hU₀ : ∀ x, ‖U₀ x‖ ≤ η/4) (hW₀ : ∀ x, ‖W₀ x‖ ≤ η/4)
    (hplane : ∀ x z, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight weight d * G.twist d *
        physicalVacuumNativeSiteImage S O j (x + honeycombOffset d) z 0) =
        (if x = z then 1 else 0) + ⟪U₀ x,W₀ z⟫_ℂ)
    {M μ a : ℝ} (hM₀ : 0 ≤ M) (hμ : 0 < μ) (ha : 0 < a) (ha₁ : a ≤ 1)
    (h : TorusFirstStepBBFCoordinateIndex (d := G.modes)
      (firstTreeInputWordFamily (physicalTorusOuterWords p.val))
      (fun l => (firstTreeInputSlotLabel (physicalTorusOuterWords p.val) l).2 != 0))
    (sign : ℂ) :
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
    let hist : PhysicalFieldRegularAllocatedHistory D T e k G.modes := ⟨owner,p,h⟩
    let sumMarks :=
      if hist.treeLength hT (hist.shortestLift hT) < vacuumTreeSystole T / 4 then
        ∑' c, ‖physicalFieldRegularShortCovarianceMark D β ξ hT G cut S O r j sign hist
          (hist.shortestLift hT) c‖
      else 0
    let slots := firstTreeInputSlotLabel (physicalTorusOuterWords p.val)
    let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) h.1.val
    let bs := firstTreeRoleBlackSlot role h.1.property
    let ws := firstTreeRoleWhiteSlot role h.1.property
    let cov : Matrix _ _ ℂ := fun b w =>
      (vacuumShortQuotientLine T mass (rgBerezinCoordinateIndex T (slots (bs b)).1)
        (rgBerezinCoordinateIndex T (slots (ws w)).1) : ℂ)
    let price := 4*Real.exp 4
    let cost v tag := Real.exp (3*η*((patch v tag).1 : ℝ)) *
      (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (patch v tag).2.2.Residual)
    let scale := Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
      (η⁻¹ + 2*(M*price)/η^2)
    let activity v := ∑ tag, ENNReal.ofReal (charge v * coeff v tag / det v tag * cost v tag)
    ENNReal.ofReal (a^(m+1) * sumMarks) ≤
      (∏ v, activity v) * ENNReal.ofReal
        (scale * ‖sign‖ * ‖contractionCovarianceProduct cov h.2.2.1.val‖ *
          price^(firstTreeRoleCount role .external+k)) := by
  intro ref patch patchT det coeff charge C mass symbol χs hSpec hRest hf hM hImg hdet
    hist sumMarks slots role bs ws cov price cost scale activity
  let A v tag := charge v * coeff v tag
  let X := ENNReal.ofReal (a^(m+1) * sumMarks)
  let F := ENNReal.ofReal (scale * ‖sign‖ * ‖contractionCovarianceProduct cov h.2.2.1.val‖ *
    price^(firstTreeRoleCount role .external+k))
  have hA (v : Fin (k+1)) (tag : Bool) : 0 ≤ A v tag := by
    unfold A coeff charge vacuumTorusEndpointSplitMass
    cases p.val v <;> cases tag <;> simp <;> positivity
  have hU (v : Fin (k+1)) : det v false = 1 := by
    unfold det patchT
    rw [vacuumFirstChange_projectPatch_thin_det, norm_one]
  have hcancel (v : Fin (k+1)) (tag : Bool) :
      ENNReal.ofReal (det v tag) * (ENNReal.ofReal (A v tag) / ENNReal.ofReal (det v tag)) =
        ENNReal.ofReal (A v tag) := by
    by_cases hz : coeff v tag = 0
    · simp [A,hz]
    · have hdetPos : 0 < det v tag := lt_of_le_of_ne (norm_nonneg _) (hdet v tag hz).symm
      rw [mul_comm]
      exact ENNReal.div_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hdetPos)) ENNReal.ofReal_ne_top
  let amp v := sourceDirectionalDerivative
    (sourceAllocatedDirections owner (fun l => Pi.single (e l) 1) v)
    (fun X => physicalTorusOuterAmplitude D β ξ hT cut G.twist
      (torusFirstStepProjectSources T E X) (p.val v)) 0
  have hAmp : a^(m+1) * (∏ v, ‖amp v‖) ≤ ∏ v, ∑ tag, A v tag := by
    have hu := physicalVacuumAllocatedAmplitude_prod_le_split_of_freeReserve
      Q hT cut G.twist e owner p.val p.2.2 ha ha₁
    simpa only [A, Finset.mul_sum] using hu
  have hSrc : ENNReal.ofReal (a^(m+1) * ∏ v, ‖amp v‖) ≤ ∏ v, ∑ tag, ENNReal.ofReal (A v tag) := by
    apply (ENNReal.ofReal_le_ofReal hAmp).trans_eq
    rw [ENNReal.ofReal_prod_of_nonneg (fun v _ => Finset.sum_nonneg (fun tag _ => hA v tag))]
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun tag _ => hA _ tag)]
  have hmark : 0 ≤ sumMarks := by
    dsimp only [sumMarks]
    split
    · exact tsum_nonneg fun _ => norm_nonneg _
    · exact le_rfl
  have hBound : ∀ (tag : Fin (k+1) → Bool),
      X * ∏ v, ENNReal.ofReal (det v (tag v)) ≤
        (∏ v, ∑ t, ENNReal.ofReal (A v t)) *
          ((∏ v, ENNReal.ofReal (cost v (tag v))) * F) := by
    intro tag
    let pairs := ∑ v, (patch v (tag v)).1
    let missing := ∑ v, Fintype.card (patch v (tag v)).2.2.Residual
    have hPoint := physicalFieldRegularShort_scalarMass_le_of_stencilMass D β ξ hT G cut S O
      weight d hd hangle hchart hscale hO hinside hcut hsep r hr e j sign hist L Pmatch tag
      hy₀ hy₁ hy₂ hη hA₀ hA₀η U₀ W₀ hU₀ hW₀ hplane hM₀ hμ hSpec hRest hf hM hImg
    have hCost : (∏ v, cost v (tag v)) =
        Real.exp (3*η*pairs) * (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^missing := by
      unfold cost pairs missing
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Real.exp_sum, ← Finset.mul_sum, Nat.cast_sum]
    let B := scale * ‖sign‖ * ‖contractionCovarianceProduct cov h.2.2.1.val‖ *
      price^(firstTreeRoleCount role .external+k)
    have hPoint' : sumMarks * (∏ v, det v (tag v)) ≤
        (∏ v, ‖amp v‖) * ((∏ v, cost v (tag v)) * B) := by
      change sumMarks * (∏ v, det v (tag v)) ≤
        ‖contractionCovarianceProduct cov h.2.2.1.val‖ *
          (scale * (Real.exp (3*η*pairs) *
            (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^missing) * price^k) *
          (‖sign * ∏ v, amp v‖ * price^(firstTreeRoleCount role .external)) at hPoint
      refine hPoint.trans_eq ?_
      let ell := ‖contractionCovarianceProduct cov h.2.2.1.val‖
      have hNorm : ‖sign * ∏ v, amp v‖ = ‖sign‖ * ∏ v, ‖amp v‖ := by
        simp only [norm_mul, norm_prod]
      exact (congrArg₂ (fun u v => ell * (scale * u * price^k) *
        (v * price^(firstTreeRoleCount role .external))) hCost.symm hNorm).trans
        (shortActivity_rearrange ell scale (∏ v, cost v (tag v)) price ‖sign‖
          (∏ v, ‖amp v‖) k (firstTreeRoleCount role .external))
    have hDet₀ : ∀ v, 0 ≤ det v (tag v) := fun _ => norm_nonneg _
    have hCost₀ : ∀ v, 0 ≤ cost v (tag v) := by
      intro v
      exact mul_nonneg (Real.exp_nonneg _) (pow_nonneg (by positivity) _)
    have hScale := shortActivity_scale _ _ _ _ _ _ (pow_nonneg ha.le (m+1)) hmark
      (Finset.prod_nonneg fun v _ => norm_nonneg (amp v))
      (Finset.prod_nonneg fun v _ => hCost₀ v) hPoint'
    have hd : ENNReal.ofReal (∏ v, det v (tag v)) = ∏ v, ENNReal.ofReal (det v (tag v)) :=
      ENNReal.ofReal_prod_of_nonneg (fun v _ => hDet₀ v)
    have hc : ENNReal.ofReal (∏ v, cost v (tag v)) = ∏ v, ENNReal.ofReal (cost v (tag v)) :=
      ENNReal.ofReal_prod_of_nonneg (fun v _ => hCost₀ v)
    calc
      _ = ENNReal.ofReal (a^(m+1) * sumMarks) * ENNReal.ofReal (∏ v, det v (tag v)) :=
        congrArg (fun z => ENNReal.ofReal (a^(m+1) * sumMarks) * z) hd.symm
      _ ≤ ENNReal.ofReal (a^(m+1) * ∏ v, ‖amp v‖) *
          (ENNReal.ofReal (∏ v, cost v (tag v)) * F) := hScale
      _ = ENNReal.ofReal (a^(m+1) * ∏ v, ‖amp v‖) *
          ((∏ v, ENNReal.ofReal (cost v (tag v))) * F) :=
        congrArg (fun z => ENNReal.ofReal (a^(m+1) * ∏ v, ‖amp v‖) * (z * F)) hc
      _ ≤ _ := mul_le_mul_of_nonneg_right hSrc bot_le
  have hX := shortTuple_mul_prod_split_le X F
    (fun v tag => ENNReal.ofReal (A v tag)) (fun v tag => ENNReal.ofReal (det v tag))
    (fun v tag => ENNReal.ofReal (cost v tag)) (fun _ _ => ENNReal.ofReal_ne_top)
    (fun v => by rw [hU, ENNReal.ofReal_one]) hcancel hBound
  have hact (v : Fin (k+1)) (tag : Bool) :
      ENNReal.ofReal (A v tag) / ENNReal.ofReal (det v tag) * ENNReal.ofReal (cost v tag) =
      ENNReal.ofReal (charge v * coeff v tag / det v tag * cost v tag) := by
    by_cases hd : det v tag = 0
    · have he : coeff v tag = 0 := by by_contra hc; exact hdet v tag hc hd
      simp [A,he,hd]
    · have hd' : 0 < det v tag := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
      rw [← ENNReal.ofReal_div_of_pos hd', ← ENNReal.ofReal_mul (div_nonneg (hA _ _) hd'.le)]
  simp_rw [hact] at hX
  exact hX

end TiltedIsing.Impl.RG.Packet3
