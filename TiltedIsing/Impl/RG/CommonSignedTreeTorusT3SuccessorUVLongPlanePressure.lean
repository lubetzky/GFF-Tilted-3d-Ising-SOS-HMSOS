-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldPlanarPatchMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarActivity
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarRooted
import Mathlib.Tactic

/-! # The full plane patch on the unary quartic residual -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal Topology

private theorem planePatchCharge
    (amp R : ℝ) (hR : 0 ≤ R) (coeff det cost : Bool → ℝ)
    (hcoeff : ∀ tag, 0 ≤ coeff tag) (hdet : ∀ tag, 0 ≤ det tag)
    (hregular : ∀ tag, coeff tag ≠ 0 → det tag ≠ 0)
    (hamp : amp ≤ ∑ tag, coeff tag) (hcap : ∀ tag, R * det tag ≤ cost tag * Real.exp 4) :
    ENNReal.ofReal (amp * R) ≤ ENNReal.ofReal (Real.exp 4) *
      ∑ tag, ENNReal.ofReal (coeff tag / det tag * cost tag) := by
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hamp hR)).trans ?_
  rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun tag _ => mul_nonneg (hcoeff tag) hR),
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro tag _
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  by_cases hz : coeff tag = 0
  · simp only [hz, zero_mul, zero_div, mul_zero, le_refl]
  have hp : 0 < det tag := lt_of_le_of_ne (hdet tag) (Ne.symm (hregular tag hz))
  calc
    coeff tag * R = (coeff tag / det tag) * (R * det tag) := by field_simp
    _ ≤ (coeff tag / det tag) * (cost tag * Real.exp 4) :=
      mul_le_mul_of_nonneg_left (hcap tag) (div_nonneg (hcoeff tag) hp.le)
    _ = _ := by ring

/-- Charge the independent plane UV residual to its own full thin and fat
patches. The charge precedes the outgoing convolution and keeps the
degree-four cost at the original shell-zero covariance. -/
theorem uvUnaryPlaneQuartic_residualMass_le_of_patchGram
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} {T : RGTorusShape} {y : Fin 3 → ℂ}
    (S : LastModeMovingCoordinates T y) (O : AdaptedInfraredCutoffData)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {m : ℝ} (hm : 0 ≤ m)
    (hlocal : ∀ w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O 0 w)
      (volume.prod volume))
    (hmass : ∀ w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O 0 w q‖
        ∂(volume.prod volume)) ≤ m)
    {n : ℕ} (P : TorusFirstTreesPlanarInput) (h : PhysicalFieldBarePlanarHistory (fun _ : Fin 1 => P) n)
    (h₄ : firstTreeRoleCount (firstTreeChoiceRole
      (fun l => !(firstTreeInputSlotLabel (vacuumBarePlanarWords (fun _ : Fin 1 => P)) l).2)
      h.1.val) .external = 4)
    (hdet : ∀ tag, vacuumPlanarSplitCoefficient Q K.weights tag P ≠ 0 →
      ‖(selectedPatchMatrix (vacuumPlanarInputPatch L M tag P).2.2 K.weights).det‖ ≠ 0) :
    let word := vacuumBarePlanarWords (fun _ : Fin 1 => P)
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun l => !(label l).2) h.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role h.1.property)
    let H : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun l k =>
      physicalVacuumNativeLatticeRow S.family S.member O 0
        (torusFirstStepModeCoordinates (label (firstTreeRoleBlackSlot role h.1.property l)).1 -
          torusFirstStepModeCoordinates (label (firstTreeRoleWhiteSlot role h.1.property k)).1)
    ENNReal.ofReal (‖vacuumPlanarAllocatedAmplitude D β ξ K.weights P []‖ *
      ‖outerResidualIntegral h.2.1.val f.blackVertex f.whiteVertex h.2.2.1.val H‖) ≤
      ENNReal.ofReal (Real.exp 4) *
        ∑ tag, vacuumPlanarSplitActivity Q K.weights L M B u m 0 tag P := by
  intro word label role f H
  by_cases hP : P.isRight
  · have hz : vacuumPlanarAllocatedAmplitude D β ξ K.weights P [] = 0 := by
      cases P
      · cases hP
      · rfl
    simp only [hz, norm_zero, zero_mul, ENNReal.ofReal_zero]
    exact bot_le
  · let R := ‖outerResidualIntegral h.2.1.val f.blackVertex f.whiteVertex h.2.2.1.val H‖
    let patch tag := (vacuumPlanarInputPatch L M tag P).2.2
    let coeff tag := vacuumPlanarSplitCoefficient Q K.weights tag P
    let det tag := ‖(selectedPatchMatrix (patch tag) K.weights).det‖
    let cost tag := vacuumPlanarPatchGramCost (u := u) (M := m) (patch tag) K.weights B
    have h₄' : firstTreeRoleCount role .external = 4 := h₄
    have hexp : ((firstTreeRoleCount role .external : ℕ) : ℝ) + 2 * ((0 : ℕ) : ℝ) = 4 := by
      rw [h₄']
      norm_num
    have hcap (tag : Bool) : R * det tag ≤ cost tag * Real.exp 4 := by
      have Hcap :
          R * (∏ v : Fin 1, det tag) ≤
            (∏ v : Fin 1, cost tag) *
              Real.exp (((firstTreeRoleCount role .external : ℕ) : ℝ) + 2 * ((0 : ℕ) : ℝ)) :=
        physicalFieldBarePlanar_residual_mul_patchDet_le_of_localMass
          S.family S.member O 0 K hK u W B hGram L M (fun _ => tag) (fun _ : Fin 1 => P)
          m hm hlocal hmass h
      rwa [Fin.prod_univ_one, Fin.prod_univ_one, hexp] at Hcap
    have hcharge : ∀ tag, vacuumPlanarSplitActivity Q K.weights L M B u m 0 tag P =
        ENNReal.ofReal (coeff tag / det tag * cost tag) := fun tag => by
      unfold vacuumPlanarSplitActivity
      rw [if_neg hP, one_mul]
    simp only [hcharge]
    exact planePatchCharge _ R (norm_nonneg _) coeff det cost
      (fun tag => vacuumPlanarSplitCoefficient_nonneg Q K.weights tag P) (fun _ => norm_nonneg _)
      hdet (vacuumPlanar_allocatedAmplitude_norm_le_sum_split Q K.weights P []) hcap

/-- The plane envelope gives any prescribed site cap on the
reserved activity of the independent plane inputs. Empty source
activity gives no contribution at free-source inputs. -/
theorem uvUnaryPlanePatchActivity_siteCap_eventually_of_envelope
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    {K p B : ℝ} (hK : 0 ≤ K) (hp : 0 < p) (hB : 0 < B) :
    ∀ᶠ β : ℝ in atTop, let D := F.slice β
      ∀ (hβ : β ∈ D.betaRange) (ξ : Ξ), ξ ∈ D.parameterRange →
        ∀ A : TorusFirstTreesPlanarInput → ℝ≥0∞,
          (∀ P, A (.inl P) ≤ firstTreeInputPatternActivity D β K ξ p P) →
          (∀ e, A (.inr e) = 0) →
          ∀ z : HexVertex, (∑' P, if z ∈ P.support then A P else 0) ≤ ENNReal.ofReal B := by
  let v := p/16
  let G := v/B
  have hv : 0 < v := div_pos hp (by norm_num)
  have hG : 0 < G := div_pos hv hB
  obtain ⟨d,a,_,_,hbranch,hcold⟩ :=
    vacuumTreeSplit_planarRootedActivity_eventually_of_packetOneEnvelopes F K p G hK hp hG.le
  have hbranchReal : 4 * (G * d / v) ≤ 1 / 4 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 4)).mp
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_div_of_pos hv, ENNReal.ofReal_mul hG.le, ENNReal.ofReal_ofNat]
    simpa only [v, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using hbranch
  have hbudget : d ≤ B := by
    rw [show G * d / v = d / B by dsimp only [G]; field_simp] at hbranchReal
    exact (div_le_one hB).mp (by linarith)
  filter_upwards [hcold] with β hcold
  intro D hβ ξ hξ A hP he z
  refine (ENNReal.tsum_le_tsum (f := fun P => if z ∈ P.support then A P else 0) ?_).trans
    ((hcold hβ ξ hξ A hP (fun e => (he e).le.trans bot_le) z).trans
      (ENNReal.ofReal_le_ofReal hbudget))
  intro P
  by_cases hz : z ∈ P.support
  · rw [if_pos hz, if_pos hz]
    apply le_mul_of_one_le_right bot_le
    unfold TiltedIsing.Impl.rootedTreeExpWeight
    rw [← EReal.exp_zero]
    exact EReal.exp_monotone (EReal.coe_ennreal_nonneg _)
  · rw [if_neg hz, if_neg hz]

end TiltedIsing.Impl.RG.Packet3
