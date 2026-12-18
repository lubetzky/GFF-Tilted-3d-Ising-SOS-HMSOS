-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusWrappedMeasure
public import TiltedIsing.Impl.Reference.SquareChartQuadraticTrim
import TiltedIsing.Impl.RG.ReferencePlanarTestedIncrementLimit
import Mathlib.Tactic

/-! # The torus pin agrees with the planar pin at fixed positions for large periods

At a fixed configuration, once the period exceeds four times the largest
relative position, the canonical cell lift of the relative torus positions is
the planar relative position, all image indices vanish, the lift sign is one,
and the configuration lies in the positive wrap set. -/

public section

open MeasureTheory Filter

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The lift sign of the zero image family is one. -/
theorem referenceUV_liftSign_zero {f q : ℕ} :
    referenceUV_liftSign (0 : Fin f ⊕ Fin q → ℤ × ℤ) = 1 := by
  unfold referenceUV_liftSign
  refine Finset.prod_eq_one fun i _ => ?_
  simp [referenceDensityTorusImageSign]

/-- **Eventual agreement of the wrapped and planar pins.** At each fixed
configuration, for every period `T ≥ 4 max_i ‖x i - x k‖` (eventually in `T`),
the wrapped reanchor is the planar reanchor, all image indices vanish, the lift
sign is one and the configuration is in the positive wrap set. -/
theorem referenceUV_wrap_eventually_planar {f q : ℕ} (k : Fin f ⊕ Fin q)
    (x : (Fin f ⊕ Fin q) → ℝ × ℝ) :
    ∀ᶠ T in atTop, ∀ _ : Fact (0 < T),
      referenceUV_wrapReanchor T k x = referenceUV_reanchor k x ∧
      referenceUV_wrapImages T k x = 0 ∧
      referenceUV_liftSign (referenceUV_wrapImages T k x) = 1 ∧
      x ∈ referenceUV_positiveWrap T k := by
  classical
  let R : ℝ := ∑ i, ‖x i - x k‖
  have hR (i : Fin f ⊕ Fin q) : ‖x i - x k‖ ≤ R :=
    Finset.single_le_sum (f := fun i => ‖x i - x k‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
  filter_upwards [eventually_ge_atTop (4 * R)] with T hT hT0
  obtain ⟨hw, hi⟩ := referencePlanar_wrapReanchor_eq_of_close T k x
    (fun i => (hR i).trans (by linarith))
  have hs : referenceUV_liftSign (referenceUV_wrapImages T k x) = 1 := by
    rw [hi]; exact referenceUV_liftSign_zero
  exact ⟨hw, hi, hs, hs⟩

/-- At a fixed quadratic configuration the wrapped quadratic displacement is
eventually the planar displacement `x₁ - x₀`. -/
theorem nativeSquareQuadraticDisplacement_eventually_eq
    (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
    ∀ᶠ T in atTop, ∀ _ : Fact (0 < T),
      nativeSquareQuadraticDisplacement T x = x (.inl 1) - x (.inl 0) := by
  filter_upwards [referenceUV_wrap_eventually_planar (.inl 0) x] with T hT hT0
  unfold nativeSquareQuadraticDisplacement
  rw [(hT hT0).1]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
