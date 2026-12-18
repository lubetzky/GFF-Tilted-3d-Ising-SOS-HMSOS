-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalBudget
public import TiltedIsing.Impl.RG.FirstSourcesSpatialPatterns
public import TiltedIsing.Impl.RG.TorusFirstStepFixedRootOutput
import Mathlib.Tactic

/-! # Completed two-slot cost of a physical free-source edge -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- The thin chart of the physical free edge has one paired slot and unit
determinant. With the same completed-slot reserve as the rooted vacuum
histories, its cost is at most (L^2 |K_e^y (e^{A_e}-1)|). The same (L)
works for every physical support, eligible torus, and unit twist (Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingVacuum_freeEdgeBudget
    (c₀ B₀ reserve : ℝ) (hB : 1 ≤ B₀) :
    ∃ L : ℝ, 0 < L ∧
      ∀ {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
        {T : RGTorusShape} (hT : T ∈ A.tori),
      18 * A.shapeConstant < (T.scale : ℝ) →
      ∀ (packingSize : ℕ+) (packing : Dimers.PlaneHoneycombMatching) (e : FirstSourceEdge)
        (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
          (rgPlanarPatternSupportFinset (firstSourceFreePattern e) : Set HexVertex)),
      ∀ (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ),
      y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ z : ℂ,
        let p : FirstTreeCanonicalInput := (firstSourceFreePattern e, false)
        let S := (firstTreeCanonicalInputData packingSize packing p).2.2
        let ST := torusFirstStepCanonicalProjectedPatch T packingSize packing p hi
        let K := rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T w y)
        let coef := rgBerezinEdgeCoefficient T w y (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e)) *
          (Complex.exp z - 1)
        lastMode_movingVacuumNodeBudget S coef K.det c₀ B₀ reserve ≤ L ^ 2 * ‖coef‖ := by
  let cost := Real.exp reserve * (Real.sqrt (1 + c₀ ^ 2) * B₀)
  have hcost : 0 < cost :=
    mul_pos (Real.exp_pos _) (mul_pos (Real.sqrt_pos.mpr (by positivity)) (zero_lt_one.trans_le hB))
  refine ⟨Real.sqrt cost, Real.sqrt_pos.mpr hcost, ?_⟩
  intro Ξ _ A T hT hscale packingSize packing e hi w y hy₀ hy₁ hy₂ z p S ST K coef
  have hn : (firstTreeCanonicalInputData packingSize packing p).1 = 1 :=
    (firstTreeCanonicalInputData_size packingSize packing p).trans (firstSourceFreePattern_size e)
  have hsmall : (rgPlanarPatternSize p.1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ) := by
    rw [show rgPlanarPatternSize p.1 = 1 from firstSourceFreePattern_size e,
      Nat.cast_one, ← div_eq_inv_mul]
    exact (lt_div_iff₀ (mul_pos (by norm_num) A.shapeConstant_pos)).mpr (by simpa using hscale)
  have hdet := lastMode_movingVacuum_canonicalPatch_det_norm A hT packingSize packing p hi
    hsmall w y hy₀ hy₁ hy₂
  change ‖K.det‖ = ‖(selectedPatchMatrix S w).det‖ at hdet
  rw [show selectedPatchMatrix S w = 1 from
      firstTreeCanonicalInputData_thin_matrix packingSize packing (firstSourceFreePattern e) w,
    Matrix.det_one, norm_one] at hdet
  have hprod : (∏ l, if S.IsWhiteInterior l then (1 : ℝ) else B₀) ≤ B₀ := by
    calc
      _ ≤ ∏ _ : Fin (firstTreeCanonicalInputData packingSize packing p).1, B₀ := by
        refine Finset.prod_le_prod₀ (fun l _ => ?_) (fun l _ => ?_)
        · split_ifs
          · exact zero_le_one
          · exact zero_le_one.trans hB
        · split_ifs
          · exact hB
          · exact le_rfl
      _ = _ := by simp [hn]
  rw [Real.sq_sqrt hcost.le]
  unfold lastMode_movingVacuumNodeBudget
  have hpower : Real.sqrt (1 + c₀ ^ 2) ^ (firstTreeCanonicalInputData packingSize packing p).1 =
      Real.sqrt (1 + c₀ ^ 2) := by rw [hn, pow_one]
  have hexp : Real.exp (reserve * ((firstTreeCanonicalInputData packingSize packing p).1 : ℝ)) =
      Real.exp reserve := by rw [hn, Nat.cast_one, mul_one]
  rw [norm_div, hdet, div_one, hpower, hexp]
  calc
    _ ≤ Real.exp reserve * (‖coef‖ * (Real.sqrt (1 + c₀ ^ 2) * B₀)) := by
      gcongr
    _ = _ := by dsimp only [cost]; ring

end TiltedIsing.Impl.Transfer
