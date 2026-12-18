-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionContactAmplitudeLimit
import TiltedIsing.Impl.Reference.PositionOrdinaryCarryLimit

/-! # Planar restored contacts under moving raw ordinary inputs -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- A signed plane Taylor contact is bounded under changes of its
raw measure by the same spatial variation estimate as the torus read.
The bound holds at each ordered ordinary local label. -/
theorem nativePositionOrdinaryContactAmplitudeP_sub_enorm_le
    {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 0 dirs) (R κ : ℝ)
    (hR : 0 < R) (hκ : 0 < κ) (hf : 0 < f) (β : Fin f → Bool × Bool)
    (U V : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (lab : NativePositionLocalLabel 0) :
    let mass (A : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
      ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂A.variation
    let contact := nativePositionContactAmplitude trim nativePositionTrimGeometryP β 1
    mass U < ⊤ → mass V < ⊤ →
      ‖contact U lab - contact V lab‖ₑ ≤
        (24 * (1 + 2 * ENNReal.ofReal (1/R))) * mass (U - V) := by
  intro mass contact hU hV
  let T (n : ℕ) : {T : ℝ // 0 < T} := ⟨referencePlanar_side n, referencePlanar_side_pos n⟩
  let A (n : ℕ) (V' : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
    let : Fact (0 < (T n).val) := ⟨(T n).property⟩
    let : Fact (0 < R * (T n).val) := ⟨mul_pos hR (T n).property⟩
    nativePositionContactAmplitude trim (nativePositionTrimGeometryT (T n).val R hR) β 1 V' lab
  have hL : Tendsto (fun n => A n U - A n V) atTop (𝓝 (contact U lab - contact V lab)) :=
    (nativePositionOrdinaryCarryContact_tendsto trim T referencePlanar_side_tendsto hR hκ.le
      U hU β 1 lab).sub (nativePositionOrdinaryCarryContact_tendsto trim T referencePlanar_side_tendsto
        hR hκ.le V hV β 1 lab)
  apply le_of_tendsto hL.enorm
  refine Eventually.of_forall fun n => ?_
  let : Fact (0 < (T n).val) := ⟨(T n).property⟩
  let : Fact (0 < R * (T n).val) := ⟨mul_pos hR (T n).property⟩
  let : Fact (0 < (R/2) * (T n).val) := ⟨mul_pos (half_pos hR) (T n).property⟩
  let : Nonempty (Fin f ⊕ Fin ((0 : Fin 2) : ℕ)) := ⟨.inl ⟨0, hf⟩⟩
  have hSub : A n (U - V) = A n U - A n V :=
    nativePositionContactAmplitudeT_sub trim (T n).val R hR β 1 U V lab
  have h := nativePositionContactAmplitudeT_enorm_le trim (T n).val κ R hR hκ β 1 (U-V) lab
  change ‖A n (U - V)‖ₑ ≤ _ at h
  rw [hSub] at h
  simp only [inv_one, one_pow, enorm_one, one_mul] at h
  exact h.trans (mul_le_mul' le_rfl (lintegral_mono fun y =>
    referencePlanar_torusSteinerWeight_le_planar _ _ hκ.le _))

/-- Moving the plane measure and the outgoing divisor in a restored
ordinary contact preserves its signed limit. The divisor stays outside
the signed Taylor read and is evaluated at its nonzero limit. -/
theorem nativePositionOrdinaryContactAmplitudeP_tendsto_of_weightedVariation
    {ι : Type*} (l : Filter ι) {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 0 dirs) (R κ : ℝ)
    (hR : 0 < R) (hκ : 0 < κ) (hf : 0 < f) (β : Fin f → Bool × Bool)
    (U : ι → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (ζ : ι → ℂ) (ζ₀ : ℂ) (hζ : Tendsto ζ l (𝓝 ζ₀)) (hζ₀ : ζ₀ ≠ 0)
    (lab : NativePositionLocalLabel 0) :
    let mass (A : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
      ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂A.variation
    (∀ᶠ i in l, mass (U i) < ⊤) → mass V < ⊤ →
    Tendsto (fun i => mass (U i - V)) l (𝓝 0) →
    Tendsto (fun i => nativePositionContactAmplitude trim nativePositionTrimGeometryP β (ζ i) (U i) lab)
      l (𝓝 (nativePositionContactAmplitude trim nativePositionTrimGeometryP β ζ₀ V lab)) := by
  intro mass hU hV hDiff
  let : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl ⟨0, hf⟩⟩
  have hFinite (A : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (hA : mass A < ⊤) :
      IsFiniteMeasure A.variation := by
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ hκ.le (R • y)).trans_lt hA
  let : IsFiniteMeasure V.variation := hFinite V hV
  have hC : (24 * (1 + 2 * ENNReal.ofReal (1/R)) : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hBound : Tendsto (fun i => 24 * (1 + 2 * ENNReal.ofReal (1/R)) * mass (U i - V))
      l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hDiff (Or.inr hC)
  have hLim :
      Tendsto (fun i => nativePositionContactAmplitude trim nativePositionTrimGeometryP β 1 (U i) lab)
        l (𝓝 (nativePositionContactAmplitude trim nativePositionTrimGeometryP β 1 V lab)) := by
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_enorm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hU] with i hi
    let : IsFiniteMeasure (U i).variation := hFinite _ hi
    exact nativePositionOrdinaryContactAmplitudeP_sub_enorm_le trim R κ hR hκ hf β (U i) V lab hi hV
  have hProd := ((hζ.inv₀ hζ₀).pow (nativePositionLocalWordLabels.degree 0 lab / 2)).mul hLim
  have hVal := nativePositionContactAmplitude_eq_rescale trim nativePositionTrimGeometryP β ζ₀ V lab
  rw [← hVal] at hProd
  exact hProd.congr fun i =>
    (nativePositionContactAmplitude_eq_rescale trim nativePositionTrimGeometryP β (ζ i) (U i) lab).symm

end TiltedIsing.Impl.Reference.Packet7R1
