-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceMarkedSpatialSum
import Mathlib.Tactic

/-! # Pointwise gluing of the telescoped selected row -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators

private theorem rgIntegerDisplacement_affine_box
    (reverse : Bool) {u a z : ℤ × ℤ}
    (hz : z ∈ Set.uIcc 0 (if reverse then u.1 - a.1 else a.1 - u.1) ×ˢ
      Set.uIcc 0 (if reverse then u.2 - a.2 else a.2 - u.2)) :
    rgIntegerDisplacement (if reverse then u - z else u + z) ∈
      Set.uIcc (rgIntegerDisplacement u).1 (rgIntegerDisplacement a).1 ×ˢ
      Set.uIcc (rgIntegerDisplacement u).2 (rgIntegerDisplacement a).2 := by
  have hinc (b c x : ℤ) (hx : x ∈ Set.uIcc 0 (c - b)) : b + x ∈ Set.uIcc b c := by
    have hm : Monotone (fun x : ℤ => b + x) := fun _ _ h => add_le_add_right h b
    simpa using hm.mapsTo_uIcc hx
  have hdec (b c x : ℤ) (hx : x ∈ Set.uIcc 0 (b - c)) : b - x ∈ Set.uIcc b c := by
    have hm : Antitone (fun x : ℤ => b - x) := fun _ _ h => sub_le_sub_left h b
    simpa using hm.mapsTo_uIcc hx
  have hcast : Monotone (fun z : ℤ => (z : ℝ)) := Int.cast_mono
  cases reverse
  · exact ⟨hcast.mapsTo_uIcc (hinc _ _ _ hz.1), hcast.mapsTo_uIcc (hinc _ _ _ hz.2)⟩
  · exact ⟨hcast.mapsTo_uIcc (hdec _ _ _ hz.1), hcast.mapsTo_uIcc (hdec _ _ _ hz.2)⟩

/-- The original tree's spatial weight times the absolute selected-entry
difference is bounded by the product of the unchanged child weights, the
other selected line weights, and the sum of the weighted unit differences.
The parent can be the black or white endpoint of the contraction. Each
summand uses the line length at the corresponding intermediate point in
the marked child, which preserves its diameter (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceSelectedLine_weighted_axis_sub_le
    {r : ℕ} (G : SimpleGraph (Fin (r + 1))) (hc : G.Connected) (root : Fin (r + 1))
    (X : Fin (r + 1) → Set (ℝ × ℝ)) (hX : ∀ i, Bornology.IsBounded (X i))
    (a b : {v : Fin (r + 1) // v ≠ root} → ℤ × ℤ)
    (ha : ∀ v, rgIntegerDisplacement (a v) ∈ X (renormalizedAnchorParent G hc root v))
    (hb : ∀ v, rgIntegerDisplacement (b v) ∈ X v.val)
    (v : {v : Fin (r + 1) // v ≠ root})
    (hv : renormalizedAnchorParent G hc root v = root)
    (u : ℤ × ℤ) (hu : rgIntegerDisplacement u ∈ X root)
    (reverse : Bool) (J : ℤ × ℤ → ℂ) (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    let y := if reverse then b v - u else u - b v
    let d := if reverse then u - a v else a v - u
    let C := (∏ i, Real.exp (κ * Real.sqrt (s * Metric.diam (X i)))) *
      ∏ i ∈ Finset.univ.erase v, jetKernelOneStepLineWeight κ s (a i - b i)
    let line (z w : ℤ × ℤ) := jetKernelOneStepLineWeight κ s (y + z) *
      ‖J (y + w) - J (y + z)‖
    Real.exp (κ * Real.sqrt (s * Metric.diam (⋃ i, X i))) * ‖J (y + d) - J y‖ ≤
      C * ((∑ k ∈ Finset.range d.1.natAbs,
        line (sourceDisplacementHorizontal d k) (sourceDisplacementHorizontal d (k + 1))) +
          ∑ k ∈ Finset.range d.2.natAbs,
            line (sourceDisplacementVertical d k) (sourceDisplacementVertical d (k + 1))) := by
  intro y d C line
  let W := Real.exp (κ * Real.sqrt (s * Metric.diam (⋃ i, X i)))
  have hnorm (p q : ℤ × ℤ) :
      dist (rgIntegerDisplacement p) (rgIntegerDisplacement q) = ‖rgIntegerDisplacement (p - q)‖ := by
    rw [dist_eq_norm]
    congr 1
    ext <;> simp [rgIntegerDisplacement]
  have hbase (z : ℤ × ℤ) (hz : z ∈ Set.uIcc 0 d.1 ×ˢ Set.uIcc 0 d.2) :
      W ≤ C * jetKernelOneStepLineWeight κ s (y + z) := by
    let p := if reverse then u - z else u + z
    have hz' : z ∈ Set.uIcc 0 (if reverse then u.1 - (a v).1 else (a v).1 - u.1) ×ˢ
        Set.uIcc 0 (if reverse then u.2 - (a v).2 else (a v).2 - u.2) := by
      cases reverse <;> exact hz
    have hp := rgIntegerDisplacement_affine_box reverse hz'
    have hg := sourceSelectedLine_weight_connected_tree G hc root X hX
      (rgIntegerDisplacement ∘ a) (rgIntegerDisplacement ∘ b) ha hb v hv hu hp κ s hκ hs
    refine hg.trans_eq ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
    have he (i : {v : Fin (r + 1) // v ≠ root}) (hi : i ∈ Finset.univ.erase v) :
        Real.exp (κ * Real.sqrt (s * dist
          (Function.update (rgIntegerDisplacement ∘ a) v (rgIntegerDisplacement p) i)
          ((rgIntegerDisplacement ∘ b) i))) =
        jetKernelOneStepLineWeight κ s (a i - b i) := by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      simp only [Function.comp_apply, hnorm, jetKernelOneStepLineWeight]
    have hmark : jetKernelOneStepLineWeight κ s (p - b v) =
        jetKernelOneStepLineWeight κ s (y + z) := by
      cases reverse
      · congr 1
        dsimp [p, y]
        abel
      · rw [← jetKernelOneStepLineWeight_neg κ s (y + z)]
        congr 1
        dsimp [p, y]
        abel
    have hprod :
        (∏ i ∈ Finset.univ.erase v, Real.exp (κ * Real.sqrt (s * dist
          (Function.update (rgIntegerDisplacement ∘ a) v (rgIntegerDisplacement p) i)
          ((rgIntegerDisplacement ∘ b) i)))) =
          ∏ i ∈ Finset.univ.erase v, jetKernelOneStepLineWeight κ s (a i - b i) :=
      Finset.prod_congr rfl he
    change _ * (_ * (∏ i ∈ Finset.univ.erase v, Real.exp (κ * Real.sqrt (s * dist
      (Function.update (rgIntegerDisplacement ∘ a) v (rgIntegerDisplacement p) i)
      ((rgIntegerDisplacement ∘ b) i))))) = _
    rw [hprod]
    simp only [Function.update_self, Function.comp_apply, hnorm]
    change _ * (jetKernelOneStepLineWeight κ s (p - b v) * _) = _
    rw [hmark]
    unfold C
    ac_rfl
  have hstep (z w : ℤ × ℤ) (hz : z ∈ Set.uIcc 0 d.1 ×ˢ Set.uIcc 0 d.2) :
      W * ‖J (y + w) - J (y + z)‖ ≤ C * line z w := by
    apply (mul_le_mul_of_nonneg_right (hbase z hz) (norm_nonneg _)).trans_eq
    unfold line
    ring
  rw [sourceShellLine_sub_eq_axis_sum J y d]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)).trans ?_
  rw [mul_add, mul_add]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_nonneg _)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => hstep _ _
      ((sourceDisplacementAxis_mem_box d).1 k (Nat.le_of_lt (Finset.mem_range.mp hk)))
  · refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.exp_nonneg _)).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk => hstep _ _
      ((sourceDisplacementAxis_mem_box d).2 k (Nat.le_of_lt (Finset.mem_range.mp hk)))

end TiltedIsing.Impl.RG
