-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPatternRooting
public import TiltedIsing.Impl.RG.FirstTreesAdmissiblePatternSeries
import Mathlib.Tactic

/-! # The rooted regular fibre budget in physical support coordinates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical ENNReal

/-- Remove the finite input-label sum and transport the tree edges back
to the physical quotient supports. A single source hit pays the rooted
leg. Both signed rows keep one logarithmic factorial (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastModeUV_fibreMass_le_of_labelledRows
    {P X Y : Type*} {r : ℕ} (p : Fin (r + 1) → P)
    (support : P → Finset X) (e : X ≃ Y)
    (edge : Y → Y → ℝ≥0∞) (activity : P → ℝ≥0∞)
    (B : Fin (r + 1) → Type*) [∀ v, Fintype (B v)]
    (cost : ∀ v, B v → ℝ≥0∞)
    (hcost : ∀ v, (∑ b, cost v b) ≤ activity (p v))
    (torus plane : ℂ) (torusLabel planeLabel : (∀ v, B v) → ℂ)
    (hT : torus = ∑ b, torusLabel b) (hP : plane = ∑ b, planeLabel b)
    (gain I : ℝ≥0∞) (leg : X → ℝ≥0∞)
    (hleg : 1 ≤ ∑ v, ∑ x ∈ support (p v), leg x)
    (hlabel : ∀ b, ENNReal.ofReal ‖torusLabel b - planeLabel b‖ ≤ gain *
      (I * firstTreePatternTupleWeight (fun v => (support (p v)).image e)
        (fun v => cost v (b v)) edge id / ((r + 1).factorial : ℝ≥0∞))) :
    ENNReal.ofReal ‖torus - plane‖ ≤ (gain) *
      ((I * firstTreePatternTupleWeight support activity (fun x y => edge (e x) (e y)) p *
        ∑ v, ∑ x ∈ support (p v), leg x) / ((r + 1).factorial : ℝ≥0∞)) := by
  let supp v := (support (p v)).image e
  let pull x y := edge (e x) (e y)
  let mass (b : ∀ v, B v) := firstTreePatternTupleWeight supp (fun v => cost v (b v)) edge id
  have hmass : (∑ b, mass b) ≤ firstTreePatternTupleWeight support activity pull p := by
    unfold mass firstTreePatternTupleWeight firstTreePatternUnrootedTerm
    simp only [id_eq, supp, pull, firstTreeSupportEdge_image]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro tree _
    rw [← Finset.sum_mul, ← Fintype.prod_sum cost]
    exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun v _ => hcost v)) bot_le
  have hnorm : ENNReal.ofReal ‖torus - plane‖ ≤ ∑ b, ENNReal.ofReal ‖torusLabel b - planeLabel b‖ := by
    rw [hT, hP, ← Finset.sum_sub_distrib, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
  refine hnorm.trans ((Finset.sum_le_sum fun b _ => hlabel b).trans ?_)
  change (∑ b, gain * (I * mass b / ((r + 1).factorial : ℝ≥0∞))) ≤ _
  let legs := ∑ v, ∑ x ∈ support (p v), leg x
  have hmul : I * (∑ b, mass b) ≤
      I * firstTreePatternTupleWeight support activity pull p * legs :=
    (mul_le_mul_of_nonneg_left hmass bot_le).trans (le_mul_of_one_le_right bot_le hleg)
  calc
    _ = (gain) * ((I * ∑ b, mass b) / ((r + 1).factorial : ℝ≥0∞)) := by
      simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.div_le_div_right hmul _) bot_le

end TiltedIsing.Impl.Transfer
