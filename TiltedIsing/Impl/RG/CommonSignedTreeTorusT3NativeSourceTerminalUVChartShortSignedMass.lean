-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartShortActivity
import Mathlib.Tactic

/-! # The signed short mass with the two allocation factorials -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer
open scoped Classical ENNReal InnerProductSpace

private theorem shortSignedMass_factorials
    (t g price : ℝ) (m k n : ℕ) (sign : ℂ)
    (hSign : ‖sign‖ = (m.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹) :
    ENNReal.ofReal (t * ‖sign‖ * g * price^n) =
      ENNReal.ofReal (t * g * price^n) / (k.factorial : ℝ≥0∞) / (m.factorial : ℝ≥0∞) := by
  rw [hSign]
  have hFactor (j : ℕ) : ENNReal.ofReal ((j.factorial : ℝ)⁻¹) =
      (j.factorial : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.factorial_pos j), ENNReal.ofReal_natCast]
  rw [show t * ((m.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹) * g * price^n =
    (t * g * price^n) * (k.factorial : ℝ)⁻¹ * (m.factorial : ℝ)⁻¹ by ring]
  rw [ENNReal.ofReal_mul' (inv_nonneg.mpr (Nat.cast_nonneg m.factorial)),
    ENNReal.ofReal_mul' (inv_nonneg.mpr (Nat.cast_nonneg k.factorial)), hFactor, hFactor,
    div_eq_mul_inv, div_eq_mul_inv]

private theorem shortSignedMass_bound
    (X A : ℝ≥0∞) (t g price : ℝ) (m k n : ℕ) (sign : ℂ)
    (hSign : ‖sign‖ = (m.factorial : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹)
    (h : X ≤ A * ENNReal.ofReal (t * ‖sign‖ * g * price^n)) :
    X ≤ A * ENNReal.ofReal (t * g * price^n) / (k.factorial : ℝ≥0∞) /
      (m.factorial : ℝ≥0∞) := by
  rw [shortSignedMass_factorials t g price m k n sign hSign] at h
  simpa only [div_eq_mul_inv, mul_assoc] using h

/-- Charge the signed scalar telescope on the shortest lift. Its exterior
gauges and both Wick signs have unit modulus, so the source and connected
factorials pass intact to the positive history count. -/
theorem physicalFieldRegularShort_signedMass_le_of_stencilMass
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
    :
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
    let slots := firstTreeInputSlotLabel (physicalTorusOuterWords p.val)
    let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) h.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords p.val))
      (firstTreeBalancedRoleEnum role h.1.property)
    let es := firstTreeRoleExternalSlot role h.1.property
    let u := hist.shortestLift hT
    let gauge l := if (slots (es l)).2 = 0 then
      torusFirstTreesBlackSiteGauge G.twist (hist.liftedSlot hT u (es l))
      else torusFirstTreesWhiteSiteGauge G.twist (hist.liftedSlot hT u (es l))
    let sign := ((m+1).factorial : ℂ)⁻¹ * ((k+1).factorial : ℂ)⁻¹ * f.wickSign *
      (contractionHistorySign h.2.2.1.val : ℂ) * ∏ l, gauge l
    let sumMarks :=
      if hist.treeLength hT u < vacuumTreeSystole T / 4 then
        ∑' c, ‖physicalFieldRegularShortCovarianceMark D β ξ hT G cut S O r j sign hist u c‖
      else 0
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
        (scale * ‖contractionCovarianceProduct cov h.2.2.1.val‖ *
          price^(firstTreeRoleCount role .external+k)) /
        ((k+1).factorial : ℝ≥0∞) / ((m+1).factorial : ℝ≥0∞) := by
  intro ref patch patchT det coeff charge C mass symbol χs hSpec hRest hf hM hImg hdet
    hist slots role f es u gauge sign sumMarks bs ws cov price cost scale activity
  have hGauge l : ‖gauge l‖ = 1 := by
    have hMode : ‖torusFirstStepModeGauge G.twist‖ = 1 := by
      simp [torusFirstStepModeGauge, Complex.norm_exp, Complex.mul_re]
    unfold gauge
    split
    · rw [torusFirstTreesBlackSiteGauge, norm_mul, hMode,
        torusFirstStepOrientationCharacter_norm, mul_one]
    · rw [torusFirstTreesWhiteSiteGauge, norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  have hWick : ‖f.wickSign‖ = 1 := by
    obtain ⟨ε, hε⟩ := f.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm _
  have hSign : ‖sign‖ = ((m+1).factorial : ℝ)⁻¹ * ((k+1).factorial : ℝ)⁻¹ := by
    simp only [sign, norm_mul, norm_inv, norm_prod, Complex.norm_natCast, hWick, hGauge,
      firstTree_unitSign_norm, Finset.prod_const_one, mul_one]
  have hBound := physicalFieldRegularShort_chargedScalarMass_le_of_stencilMass D β ξ Q hT G
    cut S O weight d hd hangle hchart hscale hO hinside hcut hsep r hr e j owner p L Pmatch
    hy₀ hy₁ hy₂ hη hA₀ hA₀η U₀ W₀ hU₀ hW₀ hplane hM₀ hμ ha ha₁ h sign
    hSpec hRest hf hM hImg hdet
  exact shortSignedMass_bound (ENNReal.ofReal (a^(m+1) * sumMarks)) (∏ v, activity v)
    scale ‖contractionCovarianceProduct cov h.2.2.1.val‖ price (m+1) (k+1)
    (firstTreeRoleCount role .external+k) sign hSign hBound

end TiltedIsing.Impl.RG.Packet3
