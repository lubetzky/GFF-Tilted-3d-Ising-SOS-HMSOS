-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionOrdinaryCarryLimit
import TiltedIsing.Impl.Reference.PositionKineticContactSharp
import TiltedIsing.Impl.Reference.PositionQuarticContactPrice
import Mathlib.Tactic

/-! # Undivided plane contacts in the retained-cut engineering norm -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The signed canonical quartic and degree-two reads on a positive
ordinary plane cut inherit the sharp engineering prices of the torus
reads. The difference is taken before absolute values. -/
theorem nativePositionOrdinaryContactAmplitudeP_sub_enorm_le_engineeringMass
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f 0 dirs)
    (R κ a : ℝ) (hR : 0 < R) (hR₁ : R ≤ 1) (hκ : 0 < κ) (ha : 0 < a) (hf : 0 < f)
    (β : Fin f → Bool × Bool)
    (U V : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation] :
    let mass (A : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
      ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂A.variation
    let contact := nativePositionContactAmplitude trim nativePositionTrimGeometryP β 1
    let price := ENNReal.ofReal ((a * Real.sqrt R)^f * R^(ordinaryJetOrder dirs)) * mass (U-V)
    let quartic : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
    mass U < ⊤ → mass V < ⊤ →
      (‖contact U quartic - contact V quartic‖ₑ ≤ 24 * ENNReal.ofReal ((a^4 * R^2)⁻¹) * price) ∧
      (∀ lab : NativePositionLocalLabel 0, nativePositionLocalWordLabels.degree 0 lab = 2 →
        ‖contact U lab - contact V lab‖ₑ ≤ 72 * ENNReal.ofReal ((a^2 * R^2)⁻¹) * price) := by
  intro mass contact price quartic hU hV
  let T (n : ℕ) : {T : ℝ // 0 < T} := ⟨referencePlanar_side n, referencePlanar_side_pos n⟩
  let read (n : ℕ) (Y : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
      (lab : NativePositionLocalLabel 0) :=
    let : Fact (0 < (T n).val) := ⟨(T n).property⟩
    let : Fact (0 < R * (T n).val) := ⟨mul_pos hR (T n).property⟩
    nativePositionContactAmplitude (m := 0) trim (nativePositionTrimGeometryT (T n).val R hR) β 1 Y lab
  let cost := ENNReal.ofReal ((a * Real.sqrt R)^f * R^(ordinaryJetOrder dirs))
  let torusMass (n : ℕ) :=
    let : Fact (0 < R * (T n).val) := ⟨mul_pos hR (T n).property⟩
    ∫⁻ y, referenceUV_torusSteinerWeight (R * (T n).val) κ (R • y) ∂(U-V).variation
  have hMass (n : ℕ) : torusMass n ≤ mass (U-V) := by
    let : Fact (0 < R * (T n).val) := ⟨mul_pos hR (T n).property⟩
    let : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl ⟨0,hf⟩⟩
    exact lintegral_mono fun y => referencePlanar_torusSteinerWeight_le_planar _ _ hκ.le _
  have hTransfer (lab : NativePositionLocalLabel 0) (C : ℝ≥0∞)
      (hRead : ∀ n, ‖read n (U-V) lab‖ₑ ≤ C * (cost * torusMass n)) :
      ‖contact U lab - contact V lab‖ₑ ≤ C * price := by
    have hLimit : Tendsto (fun n => read n U lab - read n V lab) atTop
        (𝓝 (contact U lab - contact V lab)) :=
      (nativePositionOrdinaryCarryContact_tendsto trim T referencePlanar_side_tendsto hR hκ.le
        U hU β 1 lab).sub (nativePositionOrdinaryCarryContact_tendsto trim T
          referencePlanar_side_tendsto hR hκ.le V hV β 1 lab)
    apply le_of_tendsto hLimit.enorm
    refine Eventually.of_forall fun n => ?_
    let : Fact (0 < (T n).val) := ⟨(T n).property⟩
    let : Fact (0 < R * (T n).val) := ⟨mul_pos hR (T n).property⟩
    have hSub : read n (U-V) lab = read n U lab - read n V lab :=
      nativePositionContactAmplitudeT_sub trim (T n).val R hR β 1 U V lab
    rw [← hSub]
    exact (hRead n).trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hMass n)))
  constructor
  · apply hTransfer
    intro n
    let : Fact (0 < (T n).val) := ⟨(T n).property⟩
    let : Fact (0 < R * (T n).val) := ⟨mul_pos hR (T n).property⟩
    let : Fact (0 < (R/2) * (T n).val) := ⟨mul_pos (half_pos hR) (T n).property⟩
    refine (nativePositionQuarticContactT_enorm_le_engineeringMass
      trim (T n).val κ R a hR hκ ha β (U-V)).trans_eq ?_
    change (24 * ENNReal.ofReal ((a^4)⁻¹)) *
      (ENNReal.ofReal ((a * Real.sqrt R)^f * R^(ordinaryJetOrder dirs) / R^2) * torusMass n) =
      (24 * ENNReal.ofReal ((a^4 * R^2)⁻¹)) * (cost * torusMass n)
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]
    dsimp only [cost]
    have hInv : ENNReal.ofReal ((a^4 * R^2)⁻¹) =
        ENNReal.ofReal ((a^4)⁻¹) * ENNReal.ofReal ((R^2)⁻¹) := by
      rw [mul_inv]
      exact ENNReal.ofReal_mul (by positivity)
    rw [hInv]
    ring
  · intro lab hl
    apply hTransfer
    intro n
    let : Fact (0 < (T n).val) := ⟨(T n).property⟩
    let : Fact (0 < R * (T n).val) := ⟨mul_pos hR (T n).property⟩
    let : Fact (0 < (R/2) * (T n).val) := ⟨mul_pos (half_pos hR) (T n).property⟩
    have h := nativePositionContactAmplitudeT_enorm_le_engineeringMass_degreeTwo
      trim (T n).val κ R a hR hR₁ hκ ha β 1 (U-V) lab hl
    rw [inv_one, enorm_one, one_mul] at h
    exact h

end TiltedIsing.Impl.Reference.Packet7R1
