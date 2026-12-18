-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Spatial tails for varying plane coefficients -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- A uniform stronger Steiner moment controls the mass outside any regions
on whose complements the scaled Steiner length tends uniformly to infinity. -/
theorem receivingPlane_steinerTail_tendsto_of_spatialReserve
    {ι I : Type*} {l : Filter ι} [Fintype I] [Nonempty I]
    (V : ι → VectorMeasure (I → ℝ × ℝ) ℂ) (S : ι → Set (I → ℝ × ℝ))
    (hS : ∀ a, MeasurableSet (S a))
    (r κ κ' : ℝ) (hκ : κ < κ') (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hStrong : ∀ᶠ a in l,
      (∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂(V a).variation) ≤ M)
    (hEscape : ∀ R : ℝ, ∀ᶠ a in l, ∀ x ∉ S a,
      R ≤ referenceUV_steinerLength (Finset.univ.image (r • x))) :
    Tendsto (fun a => ∫⁻ x in (S a)ᶜ, referencePlanar_steinerWeight κ (r • x)
      ∂(V a).variation) l (𝓝 0) := by
  classical
  have hExp : Tendsto (fun R : ℝ => Real.exp (-2*(κ'-κ)*R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by linarith :
      -2*(κ'-κ) < 0)).2 tendsto_id)
  have hSmall : Tendsto (fun R => ENNReal.ofReal (Real.exp (-2*(κ'-κ)*R)) * M) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, ENNReal.ofReal_zero, zero_mul] using
      ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hExp) (Or.inr hM)
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨R, hR⟩ := (ENNReal.tendsto_nhds_zero.mp hSmall ε hε).exists
  let b := ENNReal.ofReal (Real.exp (-2*(κ'-κ)*R))
  filter_upwards [hStrong, hEscape R] with a ha hSa
  have hPoint (x : I → ℝ × ℝ) (hx : x ∈ (S a)ᶜ) :
      referencePlanar_steinerWeight κ (r • x) ≤ b * referencePlanar_steinerWeight κ' (r • x) := by
    unfold b referencePlanar_steinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm (Real.exp _),
      ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left (hSa x hx) (show 0 ≤ 2*(κ'-κ) by linarith)]
  refine (setLIntegral_mono' (hS a).compl hPoint).trans
    ((lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_)
  have hW : Measurable (fun x : I → ℝ × ℝ => referencePlanar_steinerWeight κ' (r • x)) :=
    (referencePlanar_steinerWeight_measurable κ').comp (measurable_const_smul r)
  rw [lintegral_const_mul b hW]
  exact (mul_le_mul' le_rfl ha).trans hR

end TiltedIsing.Impl.Reference.Packet7R1
