-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionContactVariation

/-! # Taylor contact comparison for moving torus rows -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The two signed reads use the same torus geometry and outgoing divisor.
At fixed `R`, weighted variation tending to zero controls every ordered
ordinary or one-mark Taylor contact. -/
theorem nativePositionContactAmplitudeT_sub_tendsto_of_weightedVariation
    {ι : Type*} {l : Filter ι} {f : ℕ} {m : Fin 2} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m.val dirs) (β : Fin f → Bool × Bool)
    (lab : NativePositionLocalLabel m)
    (T : ι → Ioi (0 : ℝ)) (R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ)
    (ζ : ι → ℂ) (D : ℝ≥0∞) (hD : D ≠ ⊤) (hζ : ∀ᶠ i in l, ‖(ζ i)⁻¹‖ₑ ≤ D)
    (U V : ι → VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation] :
    let M (i : ι) :=
      let : Fact (0 < R*(T i).val) := ⟨mul_pos hR (T i).property⟩
      ∫⁻ x, referenceUV_torusSteinerWeight (R*(T i).val) κ (R • x) ∂(U i - V i).variation
    Tendsto M l (𝓝 0) →
      Tendsto (fun i =>
        let : Fact (0 < (T i).val) := ⟨(T i).property⟩
        let : Fact (0 < R*(T i).val) := ⟨mul_pos hR (T i).property⟩
        let G := nativePositionTrimGeometryT (T i).val R hR
        nativePositionContactAmplitude trim G β (ζ i) (U i) lab -
          nativePositionContactAmplitude trim G β (ζ i) (V i) lab) l (𝓝 0) := by
  intro M hM
  rw [tendsto_zero_iff_enorm_tendsto_zero]
  let C : ℝ≥0∞ := D^(f/2) * (24 * (1 + 2 * ENNReal.ofReal (1/R)))
  have hC : C ≠ ⊤ := by
    dsimp only [C]
    finiteness
  have hLim : Tendsto (fun i => C * M i) l (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hM (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hζ] with i hi
  let : Fact (0 < (T i).val) := ⟨(T i).property⟩
  let : Fact (0 < R*(T i).val) := ⟨mul_pos hR (T i).property⟩
  let : Fact (0 < (R/2)*(T i).val) := ⟨mul_pos (half_pos hR) (T i).property⟩
  rw [← nativePositionContactAmplitudeT_sub trim (T i).val R hR β (ζ i) (U i) (V i) lab]
  apply (nativePositionContactAmplitudeT_enorm_le trim (T i).val κ R hR hκ β (ζ i)
    (U i - V i) lab).trans
  rw [enorm_pow]
  exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' hi _) le_rfl) le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
