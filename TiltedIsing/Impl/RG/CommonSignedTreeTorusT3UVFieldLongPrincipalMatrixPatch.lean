-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalMatrixLine
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalPatchGeometry
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalPatchParameter
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalPatchCap
import Mathlib.Tactic

/-! # Patch price on the matrix-inverse principal row -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51 Filter PhysicalT3Successor
open scoped Classical

private theorem uvPrincipalPatch_halfMargin_rescale
    {loss e₀ B u η : ℝ} (hloss : 0 ≤ loss) (he₀ : 0 ≤ e₀) (hB : 0 ≤ B)
    (hu : 1 / 2 ≤ u) (hmargin : 4*loss < η)
    (hproduct : 3*e₀*(B*2) ≤ (η/2-loss)*(η/4-loss)) :
    B*u⁻¹ ≤ B*2 ∧ ∃ scale : ℝ, 0 < scale ∧
      3*e₀*scale ≤ η/2-loss ∧ (B*u⁻¹)/scale ≤ η/4-loss := by
  have hup : 0 < u := (by norm_num : (0 : ℝ) < 1/2).trans_le hu
  have hInv : u⁻¹ ≤ 2 := (inv_anti₀ (by norm_num) hu).trans_eq (by norm_num)
  have hLE := mul_le_mul_of_nonneg_left hInv hB
  exact ⟨hLE, uvPrincipalPatch_uTrade_scale hloss he₀ (mul_nonneg hB (inv_nonneg.mpr hup.le))
    hmargin ((mul_le_mul_of_nonneg_left hLE (by positivity)).trans hproduct)⟩

/-- The half-margin in the inverse gives a common Gram price for the
principal row, with the scalar rescaling chosen from the patch margins. -/
theorem uvSectionS8PrincipalMatrix_patchPrice_eventually_of_halfMargin
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support b β : ℝ}
    {s : {x : ℝ // 0 < x}} {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8PhysicalDatum F P β) (hy : IsUnitTwist d.G.twist)
    (chart : ∀ p : TorusFirstTreesInput d.T ∅, Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    (hsys : ∀ i : Fin 3,
      momentumNorm (rgIntegerDisplacement (honeycombOffset i)) < vacuumTreeSystole d.T / 2)
    {a κ Ci Cg η : ℝ} (hSupport : 0 < support) (hCg : 0 ≤ Cg)
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
      κ (sourceFastSetup (P.fast d.i) d.y).s0.val Ci Cg)
    (ha : 0 ≤ a) (hrate : 2*a ≤ κ * Real.sqrt s.val) (hExt : a ≤ P.C.externalExponent)
    (hsmall : 6 * Fintype.card JetLeg * Ci *
      ‖(sourceFastSetup (P.fast d.i) d.y).y‖ ≤ 1 / 2) :
    let loss := 4 * support * s.val / Real.pi
    let e₀ := Fintype.card JetLeg * (Real.sqrt P.C.scale * P.C.externalMass) *
      Real.sqrt (Cg * s.val)
    let e₁ := Fintype.card JetLeg * ((Real.sqrt P.C.scale)⁻¹ * P.C.externalMass) *
      (Real.sqrt (Cg * s.val) * 2)
    4*loss < η → 3*e₀*e₁ ≤ (η/2-loss)*(η/4-loss) →
    ∀ᶠ t in SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex)),
      ∀ k (h : UVNativeFieldHistory d.T k),
        h ∈ uvFieldLongPrincipalHistories k (uvSectionEndpoints F d.T 0 (uvSectionS8WindowPatch t)) →
        uvPrincipalAllocatedPatchPrice (E := ∅) (uvSectionS8PrincipalMatrixData d t).1
          chart d.i.val d.G.twist η ((max (P.C.ordinaryMass + e₀) (Real.sqrt 2 + e₁))^2) h.val := by
  intro loss e₀ e₁ hmargin hproduct
  let S := sourceFastSetup (P.fast d.i) d.y
  let u := 1 - 6 * Fintype.card JetLeg * Ci * ‖S.y‖
  have hu : 1 / 2 ≤ u := by dsimp [u, S]; linarith
  have hup : 0 < u := (by norm_num : (0 : ℝ) < 1/2).trans_le hu
  have hScale : (sourceFastSetup (P.fast d.i) d.y).s0.val = s.val := rfl
  have hRadius : firstStepFamilyMovingSupportConstant (P.fast d.i).source *
      (P.fast d.i).s₀.val = support * s.val := by
    change firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSourceWith d.i.val
      (P.Wt d.i)) * s.val = _
    rw [P.support_eq d.i]
  have hLoss₀ : 0 ≤ loss :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hSupport.le) s.property.le) Real.pi_pos.le
  have hLoss : Real.sqrt (16 * (2 * (support * s.val))^2 / (2 * Real.pi)^2) = loss := by
    rw [show 16 * (2 * (support * s.val))^2 / (2 * Real.pi)^2 = loss^2 by
      dsimp [loss]; field_simp [Real.pi_ne_zero]; ring, Real.sqrt_sq hLoss₀]
  let B := Fintype.card JetLeg * ((Real.sqrt P.C.scale)⁻¹ * P.C.externalMass) *
    Real.sqrt (Cg * s.val)
  let E₁ := B * u⁻¹
  have he₁ : e₁ = B*2 := (mul_assoc _ _ _).symm
  have hε₀ : 0 ≤ e₀ := by dsimp [e₀]; positivity [P.C.externalMass_pos]
  have hB : 0 ≤ B := by dsimp [B]; positivity [P.C.externalMass_pos]
  have hp : 3*e₀*(B*2) ≤ (η/2-loss)*(η/4-loss) := by rw [← he₁]; exact hproduct
  obtain ⟨hE₁le, scale, hscale, hleft, hright⟩ :=
    uvPrincipalPatch_halfMargin_rescale hLoss₀ hε₀ hB hu hmargin hp
  have hη : 0 < η := by linarith
  have hμ : S.mu = kasteleynSymbol d.i.val := by
    funext k
    change kasteleynSymbol d.i.val ((physicalPlaneToComplex k).re, (physicalPlaneToComplex k).im) =
      kasteleynSymbol d.i.val k
    simp [physicalPlaneToComplex]
  have hWin := uvSectionS8PrincipalFiniteData_patchPrice_eventually_of_reserves d chart
    hy.1 hy.2.1 hy.2.2 hsys (α := 1) (by norm_num) hη hscale hμ
    (uvPrincipalPatch_inside_on_member P d.i) H ha hrate hExt hup
    (by simpa only [e₀, hScale, hRadius, hLoss] using hleft)
    (by convert hright using 1
        · rw [hScale]; dsimp [u, S, B]; ring
        · rw [hRadius, hLoss])
  filter_upwards [hWin] with t ht
  intro k h hh
  let M : ℝ := (max (P.C.ordinaryMass + e₀) (Real.sqrt 2 + e₁))^2
  let price (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice d.T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice d.T.basis))) ℂ) :=
    uvPrincipalAllocatedPatchPrice (E := ∅) C chart d.i.val d.G.twist η M h.val
  refine (congrArg price (uvSectionS8PrincipalMatrixData_covariance_eq_finiteData d t)).mpr ?_
  have hGram : (max (P.C.ordinaryMass + e₀)
      (Real.sqrt 2 + Fintype.card JetLeg * ((Real.sqrt P.C.scale)⁻¹ * P.C.externalMass) *
        (Real.sqrt (Cg * s.val) * u⁻¹)))^2 ≤ M := by
    have hE : Fintype.card JetLeg * ((Real.sqrt P.C.scale)⁻¹ * P.C.externalMass) *
        (Real.sqrt (Cg * s.val) * u⁻¹) ≤ e₁ := calc
      _ = B*u⁻¹ := (mul_assoc _ _ _).symm
      _ ≤ B*2 := hE₁le
      _ = e₁ := he₁.symm
    exact pow_le_pow_left₀ (le_trans
      (add_nonneg P.C.ordinaryMass_pos.le hε₀) (le_max_left _ _))
      (max_le_max le_rfl (add_le_add le_rfl hE)) _
  have hGram' : (max (P.C.ordinaryMass / 1 + e₀)
      (Real.sqrt (1+1^2) + Fintype.card JetLeg * ((Real.sqrt P.C.scale)⁻¹ * P.C.externalMass) *
        (Real.sqrt (Cg * s.val) * u⁻¹)))^2 ≤ M := by
    simpa only [div_one, one_pow, one_add_one_eq_two] using hGram
  exact uvPrincipalAllocatedPatchPrice_mono_gram (E := ∅)
    (uvSectionS8PrincipalFiniteData d t).1 chart d.i.val d.G.twist hη hGram' h.val (ht k h hh)

end TiltedIsing.Impl.RG.Packet3
