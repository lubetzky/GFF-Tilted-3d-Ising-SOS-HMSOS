-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletFreeEdgeBudget
import TiltedIsing.Impl.RG.FirstSourcesMixedMultipliers
import Mathlib.Tactic

/-! # Free-source labels in the regular rooted activity -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical ENNReal

/-- Moving the centred free-edge multiplier into the bare coefficient
does not change the node cost. -/
theorem lastModeUV_normMul_nodeBudget_eq {n t : ℕ}
    (S : SelectedPatchSupport n t) (coef det u : ℂ) (c₀ B reserve : ℝ) :
    ‖u‖ * lastMode_movingVacuumNodeBudget S coef det c₀ B reserve =
      lastMode_movingVacuumNodeBudget S (coef * u) det c₀ B reserve := by
  unfold lastMode_movingVacuumNodeBudget
  rw [show coef * u / det = (coef / det) * u by ring, norm_mul]
  ring

/-- A physical free input is bounded by the same saturated activity for
every amplitude in the source disc. The local estimate uses the actual
centred edge coefficient before saturation (Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastModeUV_freeEdgeBudget_le_saturated
    (c₀ B reserve : ℝ) (hB : 1 ≤ B) :
    ∃ L : ℝ, 0 < L ∧
      ∀ {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
        {T : RGTorusShape} (hT : T ∈ F.tori),
      18 * F.shapeConstant < (T.scale : ℝ) →
      ∀ (size : ℕ+) (packing : Dimers.PlaneHoneycombMatching) (e : FirstSourceEdge)
        (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
          (rgPlanarPatternSupportFinset (firstSourceFreePattern e) : Set HexVertex)),
      ∀ (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ),
      y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (u : ℂ) (ρ : ℝ), ‖u‖ ≤ ρ →
        let p : FirstTreeCanonicalInput := (firstSourceFreePattern e, false)
        let S := (firstTreeCanonicalInputData size packing p).2.2
        let ST := torusFirstStepCanonicalProjectedPatch T size packing p hi
        let K := rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T w y)
        let coef := rgBerezinEdgeCoefficient T w y (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e))
        ENNReal.ofReal (‖Complex.exp u - 1‖ *
          lastMode_movingVacuumNodeBudget S coef K.det c₀ B reserve) ≤
            ENNReal.ofReal (L ^ 2) * ENNReal.ofReal ‖coef * (Complex.exp (ρ : ℂ) - 1)‖ := by
  obtain ⟨L, hL, hlocal⟩ := lastMode_movingVacuum_freeEdgeBudget c₀ B reserve hB
  refine ⟨L, hL, ?_⟩
  intro Ξ _ F T hT hN size packing e hi w y hy₀ hy₁ hy₂ u ρ hρ p S ST K coef
  have hρ₀ : 0 ≤ ρ := (norm_nonneg _).trans hρ
  have hn : ‖Complex.exp (ρ : ℂ) - 1‖ = Real.exp ρ - 1 := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hρ₀))]
  rw [lastModeUV_normMul_nodeBudget_eq, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((hlocal F hT hN size packing e hi w y hy₀ hy₁ hy₂ u).trans ?_)
  rw [norm_mul, norm_mul, hn]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (firstSource_norm_exp_sub_one_le hρ) (norm_nonneg _)) (by positivity)

end TiltedIsing.Impl.Transfer
