-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowLiftProofs
import all TiltedIsing.Impl.RG.FiniteWindowLiftMajorant
import TiltedIsing.Impl.RG.ReferenceUVBranchingVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniform
import Mathlib.Tactic

/-! # Displacement control for the selected quadratic image lifts -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters MeasureTheory
open scoped ENNReal

private theorem quadraticTreeCost_eq (x : Pos 2 0)
    (t : Finset (ForestPair (Fin (2+0)))) (ht : t ∈ wickSpanningTrees) :
    cost t x = Real.sqrt (planeNorm (x (.inl 1) - x (.inl 0))) := by
  have hc : t.card = 1 := by
    have h := wickSpanningTrees_card ht
    simp only [Fintype.card_fin, Nat.add_zero] at h
    omega
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hc
  have hl : e.val.1 = 0 := by
    have h := e.property
    apply Fin.ext
    change e.val.1.val = 0
    omega
  have hr : e.val.2 = 1 := by
    have h := e.property
    apply Fin.ext
    change e.val.2.val = 1
    omega
  simp only [cost, Finset.sum_singleton, hl, hr]
  have h0 : (finSumFinEquiv (m := 2) (n := 0)).symm 0 = Sum.inl 0 := by
    exact finSumFinEquiv_symm_apply_castAdd 0
  have h1 : (finSumFinEquiv (m := 2) (n := 0)).symm 1 = Sum.inl 1 := by
    exact finSumFinEquiv_symm_apply_castAdd 1
  rw [Function.comp_apply, Function.comp_apply, h0, h1]
  congr 1
  unfold planeNorm
  congr 1
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring

private theorem planeNorm_le_sqrt_two_mul_norm (x : ℝ × ℝ) :
    planeNorm x ≤ Real.sqrt 2 * ‖x‖ := by
  have h₁ : |x.1| ≤ ‖x‖ := by rw [Prod.norm_def, ← Real.norm_eq_abs]; exact le_max_left _ _
  have h₂ : |x.2| ≤ ‖x‖ := by rw [Prod.norm_def, ← Real.norm_eq_abs]; exact le_max_right _ _
  calc
    planeNorm x ≤ Real.sqrt (2 * ‖x‖^2) := by
      apply Real.sqrt_le_sqrt
      nlinarith only [sq_abs x.1, sq_abs x.2, pow_le_pow_left₀ (abs_nonneg _) h₁ 2,
        pow_le_pow_left₀ (abs_nonneg _) h₂ 2]
    _ = Real.sqrt 2 * ‖x‖ := by
      rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_sq (norm_nonneg x)]

/-- Every minimizing image of a centered quadratic coefficient has its displacement
controlled by the quotient displacement. Re-pinning the configuration preserves
the displacement used here. -/
theorem quadraticWindowBest_displacement_le (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (o : Slots 2 0) (x : Pos 2 0) (a : Slots 2 0 → ℤ × ℤ)
    (ha : a ∈ best L o (referenceUV_wrapReanchor L o x)) :
    ‖moved L a (referenceUV_wrapReanchor L o x) (.inl 1) -
      moved L a (referenceUV_wrapReanchor L o x) (.inl 0)‖ ≤
      Real.sqrt 2 * ‖referenceUV_toSquareTorus L (x (.inl 1) - x (.inl 0))‖ := by
  classical
  generalize hy : referenceUV_wrapReanchor L o x = y at ha ⊢
  simp only [best, Finset.mem_filter] at ha
  obtain ⟨t, ht, hmin⟩ := ha.2
  have hzero : (fun _ : Slots 2 0 => (0 : ℤ × ℤ)) ∈ images o := by
    simp only [images, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_product, Finset.mem_Icc]
    norm_num
  have hmoved : moved L (fun _ : Slots 2 0 => 0) y = y := by
    funext i
    simp [moved, referenceUV_imageDisplacement]
  have hcost : Real.sqrt (planeNorm (moved L a y (.inl 1) - moved L a y (.inl 0))) ≤
      Real.sqrt (planeNorm (y (.inl 1) - y (.inl 0))) := by
    simpa only [hmoved, quadraticTreeCost_eq _ _ ht] using hmin (fun _ => 0) hzero t ht
  have hlength := (Real.sqrt_le_sqrt_iff (Real.sqrt_nonneg
    ((y (.inl 1) - y (.inl 0)).1^2 + (y (.inl 1) - y (.inl 0)).2^2))).mp hcost
  have hnorm : ‖y (.inl 1) - y (.inl 0)‖ =
      ‖referenceUV_toSquareTorus L (x (.inl 1) - x (.inl 0))‖ := by
    rw [← hy]
    rcases o with (i|i)
    · fin_cases i
      · change ‖referenceUV_wrapReanchor L (.inl 0 : Slots 2 0) x (.inl 1) -
          referenceUV_wrapReanchor L (.inl 0 : Slots 2 0) x (.inl 0)‖ = _
        simp only [referenceUV_wrapReanchor, Function.comp_apply, referenceUV_relativeTorusPositions]
        rw [sub_self, show referenceUV_toSquareTorus L (0 : ℝ × ℝ) = 0 from rfl,
          referenceUV_squareCellLift_zero, sub_zero, referenceUV_squareCellLift_norm L hL]
      · change ‖referenceUV_wrapReanchor L (.inl 1 : Slots 2 0) x (.inl 1) -
          referenceUV_wrapReanchor L (.inl 1 : Slots 2 0) x (.inl 0)‖ = _
        simp only [referenceUV_wrapReanchor, Function.comp_apply, referenceUV_relativeTorusPositions]
        rw [sub_self, show referenceUV_toSquareTorus L (0 : ℝ × ℝ) = 0 from rfl,
          referenceUV_squareCellLift_zero, zero_sub, norm_neg, referenceUV_squareCellLift_norm L hL]
        have hq : referenceUV_toSquareTorus L (x (.inl 0) - x (.inl 1)) =
            -referenceUV_toSquareTorus L (x (.inl 1) - x (.inl 0)) := by
          rw [← neg_sub]
          exact Prod.ext (AddCircle.coe_neg L) (AddCircle.coe_neg L)
        rw [hq, norm_neg]
    · exact Fin.elim0 i
  exact (norm_le_planeNorm _).trans (hlength.trans ((planeNorm_le_sqrt_two_mul_norm _).trans_eq
    (congrArg (Real.sqrt 2 * ·) hnorm)))

/-- The ordered quadratic tree lift transports the second displacement moment
from quotient positions to the plane. The signed image average is charged once. -/
theorem quadraticWindowTreeLift_displacementMass_le (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (o : Slots 2 0) (μ : VM 2 0) :
    let d (x : Pos 2 0) := x (.inl 1) - x (.inl 0)
    let ν := (treeLift L o (referenceUV_wrappedCoefficientReanchor L o μ)).map d
    (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂ν.variation) ≤
      ∫⁻ x, 1 + ENNReal.ofReal (2 * ‖referenceUV_toSquareTorus L (d x)‖^2) ∂μ.variation := by
  classical
  intro d ν
  let y := referenceUV_wrapReanchor L o
  let σ := referenceUV_wrappedCoefficientReanchor L o μ
  let w (z : ℝ × ℝ) := 1 + ENNReal.ofReal (‖z‖^2)
  let W (x : Pos 2 0) := 1 + ENNReal.ofReal (2 * ‖referenceUV_toSquareTorus L (d x)‖^2)
  let wt := packet9_liftWeight L o
  let v (a : Slots 2 0 → ℤ × ℤ) := σ.withDensity (wt a) (ContinuousLinearMap.mul ℝ ℂ)
  let term (a : Slots 2 0 → ℤ × ℤ) := (v a).map (moved L a)
  have hw : Measurable w := by unfold w; fun_prop
  have hd : Measurable d :=
    (measurable_pi_apply (.inl 1 : Slots 2 0)).sub (measurable_pi_apply (.inl 0 : Slots 2 0))
  have hy : Measurable y := referenceUV_wrapReanchor_measurable L o
  have hmove (a : Slots 2 0 → ℤ × ℤ) : Measurable (moved L a) := by
    apply Measurable.of_eval
    intro i
    exact (measurable_pi_apply i).add measurable_const
  have hwt (a : Slots 2 0 → ℤ × ℤ) : Measurable (fun x => ‖wt a x‖ₑ) :=
    measurable_enorm.comp (packet9_liftWeight_measurable L o a)
  have hterm (a : Slots 2 0 → ℤ × ℤ) :
      (∫⁻ z, w (d z) ∂(term a).variation) ≤
        ∫⁻ x, ‖wt a (y x)‖ₑ * W x ∂μ.variation := by
    have htrans : (σ.transpose (ContinuousLinearMap.mul ℝ ℂ)).variation = σ.variation :=
      VectorMeasure.variation_transpose_eq _ _ (by intro z c; simp [nnnorm_mul])
    have hwith : (v a).variation ≤ σ.variation.withDensity (fun x => ‖wt a x‖ₑ) := by
      simpa only [htrans] using
        (VectorMeasure.variation_WithDensity_le (μ := σ) (f := wt a)
          (B := ContinuousLinearMap.mul ℝ ℂ))
    calc
      _ ≤ ∫⁻ z, w (d z) ∂(v a).variation.map (moved L a) :=
        lintegral_mono' VectorMeasure.variation_map_le le_rfl
      _ = ∫⁻ z, w (d (moved L a z)) ∂(v a).variation :=
        lintegral_map (hw.comp hd) (hmove a)
      _ ≤ ∫⁻ z, w (d (moved L a z)) ∂σ.variation.withDensity (fun x => ‖wt a x‖ₑ) :=
        lintegral_mono' hwith le_rfl
      _ = ∫⁻ z, ‖wt a z‖ₑ * w (d (moved L a z)) ∂σ.variation :=
        lintegral_withDensity_eq_lintegral_mul _ (hwt a) (hw.comp (hd.comp (hmove a)))
      _ ≤ ∫⁻ z, ‖wt a z‖ₑ * w (d (moved L a z)) ∂μ.variation.map y :=
        lintegral_mono' (referenceUV_wrappedCoefficientReanchor_variation_le L o μ) le_rfl
      _ = ∫⁻ x, ‖wt a (y x)‖ₑ * w (d (moved L a (y x))) ∂μ.variation :=
        lintegral_map ((hwt a).mul (hw.comp (hd.comp (hmove a)))) hy
      _ ≤ _ := by
        apply lintegral_mono
        intro x
        by_cases h : a ∈ best L o (y x)
        · apply mul_le_mul' le_rfl
          apply add_le_add le_rfl
          apply ENNReal.ofReal_le_ofReal
          have hdist := quadraticWindowBest_displacement_le L hL o x a h
          have hsq := pow_le_pow_left₀ (norm_nonneg (d (moved L a (y x)))) hdist 2
          rwa [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))] at hsq
        · simp only [wt, packet9_liftWeight_enorm, if_neg h, zero_mul, le_refl]
  have htotal (z : Pos 2 0) : (∑ a ∈ images o, ‖wt a z‖ₑ) = 1 := by
    have hs : (images o).filter (fun a => a ∈ best L o z) = best L o z := by
      ext a
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
    have hn : (best L o z).card ≠ 0 := (Finset.card_pos.mpr (best_nonempty L o z)).ne'
    simp only [wt, packet9_liftWeight_enorm]
    rw [← Finset.sum_filter, hs, Finset.sum_const, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top _)]
  calc
    _ ≤ ∫⁻ z, w (d z) ∂(treeLift L o σ).variation := by
      refine (lintegral_mono' (VectorMeasure.variation_map_le
        (μ := treeLift L o σ) (φ := d)) le_rfl).trans_eq ?_
      exact lintegral_map hw hd
    _ ≤ ∑ a ∈ images o, ∫⁻ z, w (d z) ∂(term a).variation :=
      referenceUV_weightedVariation_finsetSum_le (images o) term (w ∘ d)
    _ ≤ ∑ a ∈ images o, ∫⁻ x, ‖wt a (y x)‖ₑ * W x ∂μ.variation :=
      Finset.sum_le_sum fun a _ => hterm a
    _ = _ := by
      have hW : Measurable W := by
        exact measurable_const.add (ENNReal.measurable_ofReal.comp
          (measurable_const.mul (((referenceUV_toSquareTorus_measurable L).comp hd).norm.pow_const 2)))
      rw [← lintegral_finsetSum' (images o) (f := fun a x => ‖wt a (y x)‖ₑ * W x)
        (fun a _ => (((hwt a).comp hy).mul hW).aemeasurable)]
      apply lintegral_congr
      intro x
      rw [← Finset.sum_mul, htotal, one_mul]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
