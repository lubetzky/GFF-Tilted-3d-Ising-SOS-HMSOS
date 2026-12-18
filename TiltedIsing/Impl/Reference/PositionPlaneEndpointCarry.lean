-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneTrimDifference
import Mathlib.Tactic

/-! # Signed carry of a nonlocal prepared endpoint -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- A relevant discrepancy in the prepared input is paid once by the
Taylor trim. The signed carry estimate includes such input rows. -/
theorem nativePositionShellRowsP_ordinaryCarry_difference_le_of_weighted
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I) (contacts : NativePositionWordLabels C)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 ≤ ρ)
    (U V : NativePositionWords labels) (a : ∀ m, C m → ℂ) :
    let R := ((2 : ℝ)^j)⁻¹
    let new := nativePositionShellWordLabels labels contacts
    let rows := nativePositionShellRowsP labels contacts D g j
    ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 17/16 →
    (∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U 0 l).variation) < ⊤) →
    (∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V 0 l).variation) < ⊤) →
    (∑' l : I 0, ∑' b, nativePositionPlaneLabelMass κ ρ (R/2)
      (new.directions 0 (.carry l b)) (rows U a 0 (.carry l b) - rows V a 0 (.carry l b))) ≤
        (3/5 : ℝ≥0∞) * nativePositionPlaneIrrelevantMass labels κ ρ R 0 (U - V) +
          32 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) *
            nativePositionPlaneRelevantMass labels κ ρ R 0 (U - V) := by
  intro R new rows hDiv hU hV
  have hR : 0 < R := by dsimp [R]; positivity
  let ζ := nativeDivisor D g (j+1)
  unfold nativePositionPlaneIrrelevantMass nativePositionPlaneRelevantMass
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro l
  let tr := nativePositionCarryTrim labels l
  let d := ζ⁻¹ ^ (labels.degree 0 l / 2)
  have hFinite (X : VectorMeasure ((Fin (labels.degree 0 l) ⊕ Fin (0 : Fin 2).val) → ℝ × ℝ) ℂ)
      (hX : (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂X.variation) < ⊤) :
      IsFiniteMeasure X.variation := by
    let _ : Nonempty (Fin (labels.degree 0 l) ⊕ Fin (0 : Fin 2).val) :=
      ⟨.inl ⟨0, labels.positive 0 l⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ.le (R • x)).trans_lt hX
  letI : IsFiniteMeasure (U 0 l).variation := hFinite (U 0 l) (hU l)
  letI : IsFiniteMeasure (V 0 l).variation := hFinite (V 0 l) (hV l)
  have hUV : (∫⁻ x, referencePlanar_steinerWeight κ (R • x)
        ∂(U 0 l - V 0 l).variation) < ⊤ := by
    refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans_lt ?_
    rw [lintegral_add_measure]
    exact ENNReal.add_lt_top.mpr ⟨hU l, hV l⟩
  have hBound := nativePositionPlaneTrim_mass_le tr (labels.positive 0 l) (labels.even 0 l)
    κ ρ R hκ hρ hR 1 ζ (by simpa only [mul_one] using hDiv) (U 0 l - V 0 l)
    (hFinite (U 0 l - V 0 l) hUV)
  have hRow (b : tr.Branch) : rows U a 0 (.carry l b) - rows V a 0 (.carry l b) =
      d • tr.measure nativePositionTrimGeometryP (U 0 l - V 0 l) b := by
    change d • tr.measure nativePositionTrimGeometryP (1 ^ (labels.degree 0 l / 2) • U 0 l) b -
      d • tr.measure nativePositionTrimGeometryP (1 ^ (labels.degree 0 l / 2) • V 0 l) b = _
    rw [one_pow, one_smul, one_smul, ← smul_sub,
      tr.plane_measure_sub_of_weighted R κ hR hκ _ _ (hU l) (hV l)]
  simp_rw [hRow]
  simp only [one_pow, one_smul] at hBound
  change _ ≤ (3/5 : ℝ≥0∞) * (if NativePositionIrrelevantLabel labels 0 l then _ else 0) +
    32 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) *
      (if NativePositionIrrelevantLabel labels 0 l then 0 else _)
  change (if NativePositionIrrelevantLabel labels 0 l then _ else _) * _ ≥ _ at hBound
  by_cases hl : NativePositionIrrelevantLabel labels 0 l <;>
    simpa only [hl, ite_true, ite_false, mul_zero, zero_add, add_zero, new,
      nativePositionShellWordLabels, Pi.sub_apply, d] using hBound

end TiltedIsing.Impl.Reference.Packet7R1
