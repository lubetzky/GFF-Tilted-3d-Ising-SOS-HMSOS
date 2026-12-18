-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVImages
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeInputCaps
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLocalCorrection
import TiltedIsing.Impl.RG.CoefficientRgUniformMovingContinuity
import Mathlib.Tactic

/-! # Common stencil and spatial bounds for the native UV vacuum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical ENNReal InnerProductSpace

noncomputable section

/-- On one supplied packet member, the cutoff-zero site covariance has
both stencil bounds for the mixed patched determinant, the signed image
expansion and a uniform weighted line mass. The spatial exponent and
mass bound precede the torus, enumeration and twist. -/
theorem physicalT3_nativeUVStencilReserves_on_member
    (W : CoefficientRgCompactLiquidWeightSet) {support H lo η : ℝ}
    (hsupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo) (hη : 0 < η) :
    ∃ cap > 0, ∀ (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
    ∃ M μ : ℝ, 0 < M ∧ 0 < μ ∧
    ∀ {T : RGTorusShape}, rgTorusShapeNorm T ≤ H → lo ≤ (T.scale : ℝ)*(s.val/2) →
    ∀ (i : W.weights) (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
      (G : CoefficientRgSampledPhysicalGrid T), IsUnitTwist G.twist →
    ∀ (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i),
      hf ▸ frame.member = z → ∀ r : ℝ, r ≠ 0 →
    let m := physicalTorusUVNativeFastSymbol (sourceFastSetup frame.family frame.member) (P.O i z) 0
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    let point := torusFirstStepActualModeMomentum G.twist
    let N := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let C := physicalTorusUVEffectiveSiteCovariance G frame (P.O i z) (P.cut i) r G.sites 0
    let mass d := firstIntegrationSpatialWeight μ d *
      ‖physicalVacuumNativeLatticeRow frame.family frame.member (P.O i z) 0 d‖
    ((N : ℝ)⁻¹ * ∑ χ : χs, ‖m (point χ)‖) ≤ M ∧
    ((N : ℝ)⁻¹ * ∑ χ : χs, ‖kasteleynSymbol i.val (point χ) * m (point χ) - 1‖) ≤ (η/4)^2 ∧
    (∀ (a d : Fin N) (x w : HexCoord),
      (x : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T a →
      (w : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T d →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage frame (P.O i z) 0 x w γ‖) ∧
        HasSum (physicalVacuumNativeSiteImage frame (P.O i z) 0 x w) (C a d)) ∧
    (Summable mass ∧ (∑' d, mass d) ≤ M) ∧
    (∀ x, (∑' y, vacuumShortSupportLine T mass x y) ≤ ENNReal.ofReal (4*M)) ∧
    ∃ U V : HexCoord → MeasureTheory.Lp ℂ 2 fatPatternMomentumMeasure,
      (∀ x, ‖U x‖ ≤ η/4) ∧ (∀ w, ‖V w‖ ≤ η/4) ∧
      ∀ x w, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight i.val d * G.twist d *
        physicalVacuumNativeSiteImage frame (P.O i z) 0 (x + honeycombOffset d) w 0) =
        (if x = w then 1 else 0) + ⟪U x,V w⟫_ℂ := by
  obtain ⟨seam, hseam, hseam'⟩ := firstIntegrationBoundaryScale_uniform_lowerBound W
  obtain ⟨cp, hcp, hPlane⟩ := physicalVacuumPlanarStencil_selectCap_of_supportBound hsupport hη hseam
  obtain ⟨ct, hct, hTorus⟩ := physicalVacuumNativeTorus_inputs_of_supportBound hsupport hH hlo hη
  refine ⟨min cp ct, lt_min hcp hct, ?_⟩
  intro s b P hs
  obtain ⟨Mt, Ml, μ, hMt, _, hμ, hData⟩ := hTorus P.C s (hs.trans (min_le_right _ _))
  refine ⟨max Mt Ml, μ, hMt.trans_le (le_max_left _ _), hμ, ?_⟩
  intro T hShape hN i z G hy frame hf hz r hr
  cases frame with
  | mk family member discarded order J q scale hScale =>
    change family = P.fast i at hf
    subst family
    change member = z at hz
    subst member
    let S : LastModeMovingCoordinates T G.twist :=
      ⟨P.fast i, z, discarded, order, J, q, scale, hScale⟩
    have hSupport : firstStepFamilyMovingSupportConstant (P.fast i).source ≤ support :=
      (P.support_eq i).le
    have hd : firstStepFamilyMovingSupportConstant (P.fast i).source * (P.fast i).s₀.val ≤ P.d := by
      change firstStepFamilyMovingSupportConstant (P.fast i).source * s.val ≤ P.d
      rw [show firstStepFamilyMovingSupportConstant (P.fast i).source = support from P.support_eq i,
        P.d_eq]
    have hbare : (sourceFastSetup (P.fast i) z).mu = kasteleynSymbol i.val :=
      funext (kasteleynBareDispersion_plane i.val)
    have hseam₀ : max ‖liquidRootPlus i.val‖ ‖liquidRootMinus i.val‖ + seam ≤ Real.pi := by
      have hv := hseam' i.val i.property
      unfold firstIntegrationBoundaryScale at hv
      rw [(firstIntegration_liquidRoot_norm i.val).1, (firstIntegration_liquidRoot_norm i.val).2,
        max_self]
      linarith only [hv, hseam]
    obtain ⟨hSpec, hImage, hMass, _, hLine⟩ := hData G S (P.O i z) i.val P.d P.d_pos
      (P.angle i) (P.K i) rfl hbare hSupport rfl (P.chart i z) (P.covariance_eq i z)
      hd (P.inside i) (P.cut i) (P.cut_eq i) (P.sep i) hShape hN r hr 0
    exact ⟨hSpec.1.trans (le_max_left _ _), hSpec.2, hImage,
      ⟨hMass.1, hMass.2.trans (le_max_right _ _)⟩,
      fun x => (hLine x).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (le_max_right Mt Ml) (by norm_num))),
      hPlane s (hs.trans (min_le_left _ _)) G.twist S (P.O i z) i.val rfl hbare hSupport rfl
        (P.chart i z) hseam₀ hy.1 hy.2.1 hy.2.2 0⟩

end

end TiltedIsing.Impl.RG.Packet3
