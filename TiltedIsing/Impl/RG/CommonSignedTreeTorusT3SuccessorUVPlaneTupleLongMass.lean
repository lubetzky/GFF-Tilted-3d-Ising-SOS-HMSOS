-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleLength
import Mathlib.Tactic

/-! # Long bare-fast plane histories at one outgoing pin -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter Grassmann Lozenge Transfer Weak51
open scoped ENNReal Topology

/-- All positive-degree original bare-fast plane histories, retaining
their ordered primitive tuple and their BBF matching. -/
abbrev UVPlanePositiveFastHistory :=
  Σ r : ℕ, Σ P : Fin (r+1) → TorusFirstTreesPlanarInput, {h : UVPlaneFastTupleHistory P // 0 < h.degree}

/-- At the fixed outgoing pin, the original bare-fast plane histories
are absolutely summable before either subsequent receiving contraction.
The long restriction at this stage uses the actual internal and selected
fast-line lengths. One envelope controls omissions in all lower windows. -/
theorem physicalT3_uvPlaneTuple_pinnedLongMass_le_of_patchGram
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (K : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C₀)
    (hK : ∀ x, K.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights z (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {m : ℝ} (hm : 0 ≤ m)
    (hdet : ∀ P tag, vacuumPlanarSplitCoefficient Q K.weights tag P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch L M tag P).2.2 K.weights).det ≠ 0)
    {t s sMax c η v : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hMax : s ≤ sMax)
    (hc : 0 ≤ c) (hη : 0 < η) (hv : 0 < v)
    (G δ : ℝ≥0∞) (hδ : δ ≠ ⊤) (hsmall : 4*(G*δ/ENNReal.ofReal v) < 1)
    (pin : Pt) (leg : Pt → ℝ≥0∞) (hleg : (∑' x, leg x) ≠ ⊤)
    (slot : ∀ h : UVPlanePositiveFastHistory, Fin h.2.2.val.degree) :
    let fast := dressedSourceFastSpatialMatrixElement F z
    let selected x := (firstIntegrationSpatialWeight (c * Real.sqrt s) x : ℂ) * fast x
    let extra (p : TorusFirstTreesPlanarInput) := ENNReal.ofReal (Real.exp (c^2 * sMax / (2*η)) *
      Real.exp (η * (p.edges.card : ℝ)))
    let A p := extra p * (ENNReal.ofReal (Real.exp ((2 * (t * Real.exp 1)) * (p.edges.card : ℝ))) *
      ∑ tag, vacuumPlanarSplitActivity Q K.weights L M B u m 0 tag p)
    (8 * ENNReal.ofReal (Real.exp 2)) * ∑' x, ENNReal.ofReal ‖selected x‖ ≤ G →
    (∀ x, (∑' p, if x ∈ p.support then
      A p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) p.support else 0) ≤ δ) →
    let mass (h : UVPlanePositiveFastHistory) :=
      ((ENNReal.ofReal (∏ i, ‖vacuumPlanarAllocatedAmplitude D β ξ K.weights (h.2.1 i) []‖) *
        h.2.2.val.mass fast fast t) *
        leg (torusFirstStepModeCoordinates (h.2.2.val.emitter (slot h)).2.1 - pin)) /
          ((h.1+1).factorial : ℝ≥0∞)
    let cap := (δ / (1-4*(G*δ/ENNReal.ofReal v))) * (2 * ∑' x, leg x)
    (∀ R : ℝ, (∑' h : {h : UVPlanePositiveFastHistory // R ≤ h.2.2.val.length}, mass h.val) ≤
      ENNReal.ofReal (Real.exp (-c * Real.sqrt (s * R))) * cap) ∧
    Tendsto (fun E : Finset UVPlanePositiveFastHistory => ∑' h : {h // h ∉ E}, mass h.val)
      atTop (𝓝 0) := by
  intro fast selected extra A hrow hsite mass cap
  let major (h : UVPlanePositiveFastHistory) :=
    (((∏ i, extra (h.2.1 i)) * (ENNReal.ofReal
      (∏ i, ‖vacuumPlanarAllocatedAmplitude D β ξ K.weights (h.2.1 i) []‖) *
      h.2.2.val.mass fast selected t)) *
        leg (torusFirstStepModeCoordinates (h.2.2.val.emitter (slot h)).2.1 - pin)) /
          ((h.1+1).factorial : ℝ≥0∞)
  have hMajor : (∑' h, major h) ≤ cap := by
    have h := physicalT3_uvPlaneTuple_pinnedHistoryMass_le_of_patchGram Q F z K hK u W B hGram
      L M hm hdet ht selected extra hv G δ hrow pin leg hsite (fun r P a => slot ⟨r,P,a⟩)
    dsimp only [major, cap]
    rw [ENNReal.tsum_sigma']
    simpa only [ENNReal.tsum_sigma', div_eq_mul_inv, ENNReal.tsum_mul_right] using h
  have hWeight (h : UVPlanePositiveFastHistory) :
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.length))) * mass h ≤ major h := by
    have hp := h.2.2.val.lengthWeight_mul_mass_le_of_sizeReserve fast hs hMax hc hη (t := t)
    let amp := ENNReal.ofReal (∏ i, ‖vacuumPlanarAllocatedAmplitude D β ξ K.weights (h.2.1 i) []‖)
    let g := leg (torusFirstStepModeCoordinates (h.2.2.val.emitter (slot h)).2.1 - pin)
    let w := ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.length)))
    let m₀ := h.2.2.val.mass fast fast t
    let m₁ := h.2.2.val.mass fast selected t
    let e := ∏ i, extra (h.2.1 i)
    change w * (amp * m₀ * g / ((h.1+1).factorial : ℝ≥0∞)) ≤
      e * (amp * m₁) * g / ((h.1+1).factorial : ℝ≥0∞)
    rw [← mul_div_assoc]
    apply ENNReal.div_le_div_right
    calc
      _ = (amp * (w * m₀)) * g := by ac_rfl
      _ ≤ (amp * (e * m₁)) * g := mul_le_mul' (mul_le_mul' le_rfl hp) le_rfl
      _ = _ := by ac_rfl
  have hSum := (ENNReal.tsum_le_tsum hWeight).trans hMajor
  have hcap : cap ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top hδ (ne_of_gt (tsub_pos_iff_lt.mpr hsmall)))
      (ENNReal.mul_ne_top (by norm_num) hleg)
  have h₁ (h : UVPlanePositiveFastHistory) :
      1 ≤ ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.length))) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hc (Real.sqrt_nonneg _)))
  refine ⟨fun R => uvRootedTupleHistory_longMass_le_of_weightedMass mass
      (fun h => h.2.2.val.length) hs hc cap hSum, ?_⟩
  apply ENNReal.tendsto_tsum_compl_atTop_zero
  refine ne_top_of_le_ne_top hcap ((ENNReal.tsum_le_tsum fun h => ?_).trans hSum)
  exact (one_mul (mass h)).symm.le.trans (mul_le_mul' (h₁ h) le_rfl)

end TiltedIsing.Impl.RG.Packet3
