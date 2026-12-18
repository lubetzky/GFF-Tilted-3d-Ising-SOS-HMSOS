-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import TiltedIsing.Impl.Reference.PositionUniformTrimVariation

public import TiltedIsing.Impl.Reference.PositionQuadraticTrimVariation
public import TiltedIsing.Impl.Reference.PositionFirstTrimVariation
import TiltedIsing.Impl.RG.ReferencePlanarShellAccumulation
import Mathlib.Tactic

/-! # Branchwise comparison of the common position trim -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem quadraticComponent_measurable (i : Fin 2) :
    Measurable (fun v => nativePositionQuadraticComponent v i) := by
  fin_cases i
  · exact measurable_fst
  · exact measurable_snd

private theorem quadraticComponent_norm_le (v : ℝ × ℝ) (i : Fin 2) :
    ‖nativePositionQuadraticComponent v i‖ ≤ ‖v‖ := by
  fin_cases i
  · exact norm_fst_le v
  · exact norm_snd_le v

/-- All Taylor branches preserve incoming comparison with a common stronger
Steiner moment for their varying plane measures. -/
theorem NativePositionTrim.weightedVariation_tendsto_of_input_and_spatialReserve
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {f m : ℕ}
    [Nonempty (Fin f ⊕ Fin m)]
    {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f m dirs)
    (T : ι → Ioi (0 : ℝ)) (hT : Tendsto (fun i => (T i).val) l atTop)
    (r κ : ℝ) (hr : 0 < r) (hκ : 0 < κ)
    (U V : ι → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation]
    (κ' : ℝ) (hκ' : κ < κ') (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hStrong : ∀ᶠ i in l,
      (∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂(V i).variation) ≤ M)
    (hU : ∀ᶠ i in l,
      have : Fact (0 < r*(T i).val) := ⟨mul_pos hr (T i).property⟩
      (∫⁻ x, referenceUV_torusSteinerWeight (r*(T i).val) κ (r • x) ∂(U i).variation) < ⊤)
    (hLim : Tendsto (fun i =>
      have : Fact (0 < r*(T i).val) := ⟨mul_pos hr (T i).property⟩
      ∫⁻ x, referenceUV_torusSteinerWeight (r*(T i).val) κ (r • x)
        ∂(U i - V i).variation) l (𝓝 0)) (b : trim.Branch) :
    Tendsto (fun i =>
      have : Fact (0 < (T i).val) := ⟨(T i).property⟩
      have : Fact (0 < r*(T i).val) := ⟨mul_pos hr (T i).property⟩
      have : Fact (0 < (r/2)*(T i).val) := ⟨mul_pos (half_pos hr) (T i).property⟩
      let A := trim.measure (nativePositionTrimGeometryT (T i).val r hr) (U i) b
      let B := trim.measure nativePositionTrimGeometryP (V i) b
      ∫⁻ x, referenceUV_torusSteinerWeight ((r/2)*(T i).val) κ ((r/2) • x)
        ∂(A - B).variation) l (𝓝 0) := by
  cases trim with
  | keep h =>
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
      (fun _ => zero_le) (fun i => lintegral_mono fun x => ?_)
    let t := (T i).val
    letI : Fact (0 < r*t) := ⟨mul_pos hr (T i).property⟩
    letI : Fact (0 < (r/2)*t) := ⟨mul_pos (half_pos hr) (T i).property⟩
    exact referencePlanar_scaledTorusSteinerWeight_mono t (r/2) r κ (T i).property
      (half_pos hr) hr (by linarith) hκ.le x
  | quadratic hf hm h =>
    subst f m
    change Fin 2 × Fin 2 at b
    exact nativePositionQuadraticTrim_weightedVariation_tendsto_of_input_and_spatialReserve T hT r κ hr hκ 1 2
      (fun v => nativePositionQuadraticComponent v b.1 * nativePositionQuadraticComponent v b.2)
      ((quadraticComponent_measurable b.1).mul (quadraticComponent_measurable b.2))
      (fun v => by
        rw [norm_mul, pow_two]
        exact mul_le_mul (quadraticComponent_norm_le v b.1) (quadraticComponent_norm_le v b.2)
          (norm_nonneg _) (norm_nonneg _))
      U V κ' hκ' M hM hStrong hLim
  | slope hf hm h =>
    subst f m
    change Fin 2 at b
    exact nativePositionQuadraticTrim_weightedVariation_tendsto_of_input_and_spatialReserve T hT r κ hr hκ 0 1
      (fun v => nativePositionQuadraticComponent v b) (quadraticComponent_measurable b)
      (fun v => by simpa only [pow_one] using quadraticComponent_norm_le v b) U V κ' hκ' M hM hStrong hLim
  | quartic hf hm h =>
    subst f m
    exact nativePositionFirstTrim_weightedVariation_tendsto_of_input_and_spatialReserve T hT r κ hr hκ (.inl 0)
      U V κ' hκ' M hM hStrong hU hLim b
  | marked hf hm h =>
    subst f m
    exact nativePositionFirstTrim_weightedVariation_tendsto_of_input_and_spatialReserve T hT r κ hr hκ (.inr 0)
      U V κ' hκ' M hM hStrong hU hLim b

end TiltedIsing.Impl.Reference.Packet7R1
