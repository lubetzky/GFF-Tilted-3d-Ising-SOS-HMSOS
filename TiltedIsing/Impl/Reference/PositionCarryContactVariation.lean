-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionContactVariation
import Mathlib.Tactic

/-! # Contact variation of the uncontracted position rows -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The grouped contacts of the address-preserving carry are absolutely
summable and their difference is controlled in the incoming sector
mass. The field-scaled inputs are those used by the common carry. -/
theorem nativePositionCarryContacts_difference_enorm_le_of_inputMass
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (m : Fin 2)
    (T κ R a : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hR : 0 < R) (hκ : 0 < κ) (ha : 0 < a) (d ζ : ℂ)
    (U V : NativePositionWords labels) (l : NativePositionLocalLabel m) :
    let scaled (Y : NativePositionWords labels) (i : I m) := d^(labels.degree m i/2) • Y m i
    let mass (Y : ∀ i : I m,
        VectorMeasure ((Fin (labels.degree m i) ⊕ Fin m.val) → ℝ × ℝ) ℂ) :=
      nativeJetFamilyMass (labels.degree m) T κ a R R (labels.directions m) Y
    let C := max ‖ζ⁻¹‖ₑ ‖ζ⁻¹ ^ (2 : ℕ)‖ₑ * (24 * (1 + 2 * ENNReal.ofReal (1/R))) *
      ENNReal.ofReal ((min ((a * Real.sqrt R)^2) ((a * Real.sqrt R)^4) * min 1 R)⁻¹)
    let contact (Y : NativePositionWords labels) (i : I m) :=
      nativePositionContactAmplitude (nativePositionCarryTrim labels i)
        (nativePositionTrimGeometryT T R hR) (labels.colors m i) ζ (scaled Y i) l
    mass (scaled U) < ⊤ → mass (scaled V) < ⊤ →
    (Summable fun i => ‖contact U i‖) ∧ (Summable fun i => ‖contact V i‖) ∧
      ‖(∑' i, contact U i) - (∑' i, contact V i)‖ₑ ≤
        (C * ENNReal.ofReal (R^2/R^m.val)) * mass (scaled U - scaled V) := by
  intro scaled mass C contact hU hV
  let Vec (i : I m) := VectorMeasure ((Fin (labels.degree m i) ⊕ Fin m.val) → ℝ × ℝ) ℂ
  let E (Y : ∀ i, Vec i) (i : I m) :=
    ENNReal.ofReal ((a*Real.sqrt R)^(labels.degree m i) * R^(ordinaryJetOrder (labels.directions m i))) *
      ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(Y i).variation
  have hWeight (i : I m) :
      ENNReal.ofReal ((a*Real.sqrt R)^(labels.degree m i) * R^(ordinaryJetOrder (labels.directions m i))) =
        ENNReal.ofReal (R^2/R^m.val) *
          ENNReal.ofReal (a^(labels.degree m i) * (Real.sqrt R)^(labels.degree m i) *
            R^(ordinaryJetOrder (labels.directions m i)+m.val) / R^2) := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_pow, pow_add]
    congr 1
    field_simp
  have hMass (Y : ∀ i, Vec i) :
      (∑' i, E Y i) = ENNReal.ofReal (R^2/R^m.val) * mass Y := by
    unfold mass nativeJetFamilyMass nativeJetMass
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun i => ?_
    dsimp only [E]
    rw [hWeight, mul_assoc]
    rfl
  have hLT (Y : ∀ i, Vec i) (hY : mass Y < ⊤) : (∑' i, E Y i) < ⊤ := by
    rw [hMass]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hY
  have hFinite (Y : ∀ i, Vec i) (hY : mass Y < ⊤) (i : I m) :
      IsFiniteMeasure (Y i).variation := by
    let _ : Nonempty (Fin (labels.degree m i) ⊕ Fin m.val) := ⟨.inl ⟨0, labels.positive m i⟩⟩
    have hE : E Y i < ⊤ := (ENNReal.le_tsum i).trans_lt (hLT Y hY)
    have hSpatial :
        (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(Y i).variation) < ⊤ :=
      ENNReal.lt_top_of_mul_ne_top_right hE.ne (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ.le _).trans_lt hSpatial
  letI : ∀ i, IsFiniteMeasure (scaled U i).variation := hFinite (scaled U) hU
  letI : ∀ i, IsFiniteMeasure (scaled V i).variation := hFinite (scaled V) hV
  obtain ⟨hSU, hSV, hDiff⟩ :=
    nativePositionContactSeries_difference_enorm_le_of_engineeringBudgets m (labels.degree m)
      (labels.directions m) (fun i => nativePositionCarryTrim labels i) (labels.colors m)
      T κ R a hR hκ ha ζ (scaled U) (scaled V) l (hLT (scaled U) hU) (hLT (scaled V) hV)
  refine ⟨hSU, hSV, ?_⟩
  change _ ≤ C * ∑' i, E (scaled U - scaled V) i at hDiff
  rwa [hMass, ← mul_assoc] at hDiff

end TiltedIsing.Impl.Reference.Packet7R1
