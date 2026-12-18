-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedChiralKineticOrder
public import TiltedIsing.Impl.Reference.C3WardUVKineticMesh
import all TiltedIsing.Impl.Reference.C3WardUVKineticOrder
import Mathlib.Tactic

/-! # The first and second centred differences in C.3 coordinates -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG

/-- Transposing both the momentum and the displacement preserves the
Fourier phase. The pushforward lets the second-axis estimates also
apply to the first axis. -/
theorem packet7C3TwoPointFourier_map_swap (μ : VectorMeasure (ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] (q : ℝ × ℝ) :
    twoPointFourier (μ.map Prod.swap) q = twoPointFourier μ q.swap := by
  have hQ (v : ℝ × ℝ) : Continuous (twoPointFourierPhase v) := by
    unfold twoPointFourierPhase dot
    fun_prop
  have hF : twoPointFourierPhase q ∘ Prod.swap = twoPointFourierPhase q.swap := by
    funext x
    simp only [Function.comp_apply, twoPointFourierPhase, dot, Prod.fst_swap, Prod.snd_swap]
    rw [add_comm]
  have hI : μ.Integrable (twoPointFourierPhase q ∘ Prod.swap) := by
    rw [hF]
    exact Integrable.of_bound (hQ _).aestronglyMeasurable 1 (.of_forall fun x => by
      simp [twoPointFourierPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
  unfold twoPointFourier
  rw [VectorMeasure.integral_map continuous_swap.measurable (hQ q).aestronglyMeasurable hI]
  exact VectorMeasure.integral_congr_ae (.of_forall (congrFun hF))

/-- The transpose preserves the weighted second absolute moment bound. -/
theorem packet7C3TwoPointFourier_weight_map_swap_le (μ : VectorMeasure (ℝ × ℝ) ℂ) :
    (∫⁻ x : ℝ × ℝ, 1 + ENNReal.ofReal (‖x‖^2) ∂(μ.map Prod.swap).variation) ≤
      ∫⁻ x : ℝ × ℝ, 1 + ENNReal.ofReal (‖x‖^2) ∂μ.variation := by
  let F : ℝ × ℝ → ℝ≥0∞ := fun x => 1 + ENNReal.ofReal (‖x‖^2)
  have hF : Measurable F := by unfold F; fun_prop
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_eq ?_
  rw [lintegral_map hF continuous_swap.measurable]
  congr 1
  funext x
  simp [F, Prod.norm_def, max_comm]

/-- Either centred difference reads the same signed orders. With
transposed mesh indices the second-coordinate formula reads the first
coordinate of the original displacement. -/
theorem packet7C3ChiralUVQuadraticTest_fourMode (T : ℝ) (χ : Bool)
    (β : Fin 2 → Bool × Bool) (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] (first : Bool) :
    let D (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := x (.inl 1) - x (.inl 0)
    let swapMode (n : ℤ × ℤ) := if first then n.swap else n
    let K n := packet7C3ChiralUVQuadraticTest χ (adaptedMode T (swapMode n)) β μ
    ((T : ℂ) / (4 * Real.pi)) * (K (0, 0) - K (0, -1) + K (-1, 0) - K (-1, -1)) =
      if (β 0 = (χ, true) ∧ β 1 = (χ, false)) ∨
          (β 0 = (χ, false) ∧ β 1 = (χ, true)) then
        twoPointFourierMeshTwo T (if first then (μ.map D).map Prod.swap else μ.map D)
      else 0 := by
  intro D swapMode K
  let finiteDisplacement : IsFiniteMeasure (μ.map D).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  let R := if first then (μ.map D).map Prod.swap else μ.map D
  have hMode (n : ℤ × ℤ) :
      twoPointFourier (μ.map D) (adaptedMode T (swapMode n)) =
        twoPointFourier R (adaptedMode T n) := by
    cases first with
    | false => rfl
    | true => exact (packet7C3TwoPointFourier_map_swap (μ.map D) (adaptedMode T n)).symm
  have hNeg (n : ℤ × ℤ) :
      twoPointFourier (μ.map D) (-adaptedMode T (swapMode n)) =
        twoPointFourier R (-adaptedMode T n) := by
    cases first with
    | false => rfl
    | true => exact (packet7C3TwoPointFourier_map_swap (μ.map D) (-adaptedMode T n)).symm
  have h₀ : -adaptedMode T (0, 0) = adaptedMode T (-1, -1) :=
    (wardAdaptedMode_reflect T (0, 0)).symm
  have h₁ : -adaptedMode T (0, -1) = adaptedMode T (-1, 0) :=
    (wardAdaptedMode_reflect T (0, -1)).symm
  have h₂ : -adaptedMode T (-1, 0) = adaptedMode T (0, -1) :=
    (wardAdaptedMode_reflect T (-1, 0)).symm
  have h₃ : -adaptedMode T (-1, -1) = adaptedMode T (0, 0) :=
    (wardAdaptedMode_reflect T (-1, -1)).symm
  change _ = if _ then twoPointFourierMeshTwo T R else 0
  unfold K packet7C3ChiralUVQuadraticTest
  dsimp only [D] at hMode hNeg
  by_cases hA : β 0 = (χ, true) ∧ β 1 = (χ, false)
  · simp only [ite_eq_left hA, ite_eq_left (Or.inl hA), hMode, twoPointFourierMeshTwo,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  by_cases hB : β 0 = (χ, false) ∧ β 1 = (χ, true)
  · have hab : (β 0 = (χ, true) ∧ β 1 = (χ, false)) ∨
        (β 0 = (χ, false) ∧ β 1 = (χ, true)) := Or.inr hB
    simp only [ite_eq_right hA, ite_eq_left hB, ite_eq_left hab, hNeg, h₀, h₁, h₂, h₃,
      twoPointFourierMeshTwo, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    abel
  · simp [hA, hB]

end TiltedIsing.Impl.Reference
