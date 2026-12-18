-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledTuningChart
public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroJointSeries
import all TiltedIsing.Impl.RG.CoefficientRgFixedZeroJointSignedKernel
import TiltedIsing.Impl.RG.CoefficientRgMatchedSourceProducer
import Mathlib.Tactic

/-! # Common exterior profiles for the selected signed tuning chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Set Filter

private theorem firstStepFamily_cast_rows
    {s s' : {u : ℝ // 0 < u}} {b b' : ℝ} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData (DressedSourceParameter s.val b) C) (hs : s = s') (hb : b = b') :
    let K' := cast (congrArg₂ (fun (u : {v : ℝ // 0 < v}) a =>
      FirstStepFamilyData (DressedSourceParameter u.val a) C) hs hb) K
    K'.weights = K.weights ∧ K'.envelope = K.envelope ∧
    ∀ y' y, y'.val = y.val →
      K'.covariance.kernel y' = K.covariance.kernel y ∧ K'.externalKernel y' = K.externalKernel y := by
  subst s' b'
  exact ⟨rfl, rfl, fun y' y h => by rw [show y' = y from Subtype.ext h]; exact ⟨rfl, rfl⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Use the compact exterior row and the installed fast envelope of the
actual selected first step to sum the moving signed kernel. The common
majorant controls every exterior restriction. The signed series is
continuous along the same moving weights and chart points as the
 matching calculation (Step 5 of the proof of Proposition 5.12 [`st:first-trees`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem HmsosI103SampledTuningChartAt.signedKernel_continuous_of_commonRows
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {Q : Set OpenDensitySimplex} {W : Set NormalizedLiquidWeight} (hW : IsCompact W) (w₀ : W)
    {cap extExponent extBound : ℝ} {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
    (A : HmsosI103SampledTuningChartAt Q S)
    {c P₀ : ℝ} (hc : 1 ≤ c) (hP₀ : 0 < P₀)
    (hPressure : ∀ w : W, P₀ ≤ freeDimerPressure w.val.toLiquidHoneycombWeights)
    (hCost : firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * c) *
      Real.sqrt S.constants.scale ≤ P₀ / 32)
    (hEnv : ∀ w : W, (S.family w).envelope = (S.family w₀).envelope)
    (hSeparation : ∀ w : W, S.constants.scale ≤ firstIntegrationBoundaryScale w.val.toLiquidHoneycombWeights / 4 ∧
      S.constants.scale ≤ ‖liquidRootPlus w.val.toLiquidHoneycombWeights -
        liquidRootMinus w.val.toLiquidHoneycombWeights‖ / 12)
    (hRow : ∃ row : (ℤ × ℤ) → ℝ, (∀ x, 0 ≤ row x) ∧
      Summable (fun x => firstIntegrationSpatialWeight S.constants.externalExponent x * row x) ∧
      ∀ w y x, ‖(S.family w).externalKernel y x‖ ≤ row x)
    (hFast : ∀ x, Continuous fun v => dressedSourceFastSpatialMatrixElement
      (S.exactZero (A.weight v)).toFast (A.parameter v) x) :
    let K (w : W) := S.familyAt w S.s S.b.val rfl rfl
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ)
      (hξ : ξ ∈ (F.slice β).parameterRange) (split : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
      (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching) (support : Finset FieldOccurrence),
      Continuous fun v : Q × DressedSourceParameter S.s.val S.b.val =>
        movingFirstStepSignedKernel split (K (A.weight v)) L packing 1 S.sites v.2 support := by
  intro K
  let V (w : W) := w.val.toLiquidHoneycombWeights
  let X := Q × DressedSourceParameter S.s.val S.b.val
  let : CompactSpace W := isCompact_iff_compactSpace.mp hW
  have hWc : Continuous fun w : W => coefficientRgLiquidWeightCoordinates (V w) := by
    have hv : Continuous fun w : W => w.val.val := continuous_subtype_val.comp continuous_subtype_val
    apply continuous_pi
    intro j
    fin_cases j
    · exact hv.fst
    · exact hv.snd.fst
    · exact hv.snd.snd
  let Liq : CoefficientRgCompactLiquidWeightSet := ⟨range V, by
    rw [← range_comp]
    exact isCompact_range hWc⟩
  let C := S.constants
  let d := 2 * C.scale
  have hd : 0 < d := by dsimp [d]; positivity [C.scale_pos]
  have hd₁ : d ≤ 1 := by dsimp [d]; linarith [C.scale_le_half]
  have hBoundary (w : W) : d < firstIntegrationBoundaryScale (V w) := by
    dsimp [d]
    linarith [(hSeparation w).1, C.scale_pos]
  have hSep (w : W) : 3 * d < ‖liquidRootPlus (V w) - liquidRootMinus (V w)‖ := by
    dsimp [d]
    linarith [(hSeparation w).2, C.scale_pos]
  let f (w : W) (x : ℤ × ℤ) := firstIntegrationExternalKernel (V w) firstParametersProfile.toFun d 0 x
  have hf (w : W) y x : (S.family w).externalKernel y x = f w x := by
    rw [(S.family w).external_fourier, funext (S.exterior_eq w y)]
    symm
    simpa only [Fin.val_zero, pow_zero, one_mul] using
      firstStepFamily_periodicExternal_fourier (V w) firstParametersProfile.support hd (hBoundary w) 0 x
  have hfCont (x : ℤ × ℤ) : Continuous fun w => f w x :=
    coefficientRgExternalRows_continuous_of_weightCoordinates Liq V hWc (fun w => mem_range_self w)
      hd hBoundary 0 x
  have h₀ (w : W) : physicalChartParameterNorm 0 ≤
      (S.exactZero w).bStar * (S.exactZero w).s₀.val := by
    simpa [physicalChartParameterNorm] using
      (mul_nonneg (S.exactZero w).bStar_pos.le (S.exactZero w).s₀.property.le)
  obtain ⟨row, hRow₀, hSum, hDom⟩ := hRow
  obtain ⟨m, hm₀, hm, hmRow⟩ := coefficientRgExternalKernelFamily_weighted_majorant_of_ordinary V f
    C.externalExponent_pos.le row hRow₀ hSum (fun w x => hf w ⟨0, h₀ w⟩ x ▸ hDom w ⟨0, h₀ w⟩ x)
  obtain ⟨M, hM₀, hM, hProfile⟩ := coefficientRgExternalCommonProfile_majorant_of_compact V f
    C.externalExponent m hm₀ hm hmRow (restrictedExterior_continuous V hWc f hfCont)
    (fun w => coefficientRgExternalKernelFamily_nonzero_of_separation (V w) firstParametersProfile
      hd hd₁ (hBoundary w) (hSep w))
  have hRows (w : W) := firstStepFamily_cast_rows (S.family w) (S.s_eq w) (S.b_eq w)
  have hK (w : W) : (K w).weights = V w := (hRows w).1.trans (S.weights_eq w)
  have hExt (w : W) (y : DressedSourceParameter S.s.val S.b.val) (x : ℤ × ℤ) :
      (K w).externalKernel y x = f w x := by
    let z : DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar :=
      ⟨y.val, by rw [S.s_eq w, S.b_eq w]; exact y.property⟩
    exact congrFun ((hRows w).2.2 y z rfl).2 x |>.trans (hf w z x)
  let E := firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c)
  let e := min C.rowExponent C.externalExponent
  have hSpatial : CoefficientRgFirstStepSpatialUniformInputs (fun _ : W => C)
      (fun w => freeDimerPressure (K w).weights) c P₀ C.scale C.ordinaryMass E e C.externalMass C.rowMass :=
    ⟨⟨by positivity [zero_le_one.trans hc], hP₀, C.scale_pos, hCost, fun w => (hK w).symm ▸ hPressure w,
      fun _ => rfl, fun _ => le_rfl, fun _ => le_rfl⟩, zero_le_one.trans hc,
      lt_min C.rowExponent_pos C.externalExponent_pos, fun _ => min_le_left _ _,
      fun _ => min_le_right _ _, fun _ => le_rfl, fun _ => le_rfl⟩
  have hwCont : Continuous fun v : X => coefficientRgLiquidWeightCoordinates (K (A.weight v)).weights :=
    A.weight_continuous.congr (fun v => congrArg coefficientRgLiquidWeightCoordinates (hK (A.weight v)).symm)
  have hWeight : Continuous A.weight := by
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    change Continuous fun v : X => (A.weight v).val.val
    have h (k : Fin 3) := (continuous_apply k).comp A.weight_continuous
    exact (h 0).prodMk ((h 1).prodMk (h 2))
  have hFastCont (x : ℤ × ℤ) : Continuous fun v : X => (K (A.weight v)).covariance.kernel v.2 x := by
    refine (hFast x).congr fun v => ?_
    have he := congrFun ((hRows (A.weight v)).2.2 v.2 (A.parameter v) (A.parameter_eq v).symm).1 x
    exact (he.trans (S.covariance_eq (A.weight v) (A.parameter v) x)).symm
  have hExtCont (x : ℤ × ℤ) : Continuous fun v : X => (K (A.weight v)).externalKernel v.2 x :=
    ((hfCont x).comp hWeight).congr fun v => (hExt (A.weight v) v.2 x).symm
  have hSeries := coefficientRgFirstStepSignedKernel_continuous_uniform_of_commonRows hexistence hparity K F
    (hSpatial.unitDegree hc) w₀ (fun w => (hRows w).2.1.trans ((hEnv w).trans (hRows w₀).2.1.symm))
    M hM hM₀ (fun w y x => by rw [hK w, funext (hExt w y)]; exact hProfile w x)
    A.weight Prod.snd hwCont hFastCont hExtCont
  filter_upwards [hSeries] with β hβ
  exact fun hb ξ hξ split L packing support => hβ hb ξ hξ split L packing S.sites support

end TiltedIsing.Impl.Transfer
