-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftRelabel
public import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftTorusMoment
public import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import all TiltedIsing.Impl.RG.FiniteWindowLiftProofs

/-! # Finite planar input mass at one physical window -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- Each signed finite-window lift has finite planar Steiner mass at
every fixed spatial price and dilation. This gives the finite input
moment for an auxiliary-period limit of a single prepared tuple. -/
theorem finiteWindowLift_planarSteinerMass_lt_top
    {f q : ℕ} (w : Window) (r : ℕ) (hL : 1 ≤ w.L) (hf : Even f) (κ a : ℝ)
    (η : Fin q → Bool) (β : Fin f → Bool × Bool) (o : Slots f q) :
    (∫⁻ x, referencePlanar_steinerWeight κ (a • x) ∂(lift w r η β o).plane.variation) < ⊤ := by
  classical
  letI : Fact (0 < w.L) := ⟨w.pos⟩
  letI : Nonempty (Slots f q) := ⟨o⟩
  let μ (j : Slots f q) := (lift w r η β j).torus
  have hFinite (j : Slots f q) : IsFiniteMeasure (μ j).variation := by
    let V (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :=
      let e := p.sumCongr t
      (p.sign : ℂ) • (referenceUV_wrappedCoefficientReanchor w.L (e j)
        (ordered w r (η ∘ t.symm) (β ∘ p.symm) (e j))).map (fun x => x ∘ e)
    have hV (p t) : IsFiniteMeasure (V p t).variation := by
      let e := p.sumCongr t
      let ρ := ordered w r (η ∘ t.symm) (β ∘ p.symm) (e j)
      letI := ordered_finiteVariation w r (η ∘ t.symm) (β ∘ p.symm) (e j) hL
      letI : IsFiniteMeasure (referenceUV_wrappedCoefficientReanchor w.L (e j) ρ).variation :=
        isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le _ _ _)
      haveI : IsFiniteMeasure (((referenceUV_wrappedCoefficientReanchor w.L (e j) ρ).map
        (fun x => x ∘ e)).variation) := isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
      dsimp only [V]
      rw [VectorMeasure.variation_smul]
      infer_instance
    haveI : IsFiniteMeasure (∑ p, ∑ t, V p t).variation :=
      nativeWindow_finsetSum_finiteVariation _ _ fun p =>
        nativeWindow_finsetSum_finiteVariation _ _ (hV p)
    change IsFiniteMeasure ((((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹ •
      ∑ p, ∑ t, V p t).variation)
    rw [VectorMeasure.variation_smul]
    infer_instance
  let R : ℕ := ⌈‖a‖ * (4*(f+q : ℝ)^2*(w.L/2))⌉₊
  obtain ⟨B,hB,hBox⟩ := referencePlanar_steinerWeight_bdd (I := Slots f q) κ R
  let G (x : Pos f q) := referencePlanar_steinerWeight κ (a • x)
  have hG : Measurable G := (referencePlanar_steinerWeight_measurable κ).comp (measurable_const_smul _)
  have hTest (j : Slots f q) :
      (∫⁻ x, G x ∂((treeLift w.L j (μ j)).map (referenceUV_reanchor o)).variation) < ⊤ := by
    letI := hFinite j
    have hWrap : referenceUV_wrappedCoefficientReanchor w.L j (μ j) = μ j := by
      simp only [μ,lift,referenceUV_symmetrizeCoefficient,
        referenceUV_wrappedCoefficientReanchor_smul,map_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
      rw [referenceUV_wrappedMeasure_map_permutations w.L j p t,
        referenceUV_wrappedCoefficientReanchor_comp_of_even w.L hf]
    have hG' := hG.comp (referenceUV_reanchor_measurable o)
    refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_lt ?_
    rw [lintegral_map hG (referenceUV_reanchor_measurable o)]
    have hBest (x : Pos f q) (b : Slots f q → ℤ × ℤ)
        (hb : b ∈ best w.L j (referenceUV_wrapReanchor w.L j x)) :
        (G ∘ referenceUV_reanchor o) (moved w.L b (referenceUV_wrapReanchor w.L j x)) ≤ B := by
      let x₀ := referenceUV_wrapReanchor w.L j x
      have hx (k : Slots f q) : ‖x₀ k‖ ≤ w.L/2 :=
        by simpa only [x₀, referenceUV_wrapReanchor, Function.comp_apply, dist_zero_right] using
          Metric.mem_closedBall.mp (referenceUV_squareCellLift_mem_closedBall w.L
            (referenceUV_relativeTorusPositions w.L j x k))
      apply hBox
      intro k _
      rw [Metric.mem_closedBall,dist_zero_right]
      change ‖a • (moved w.L b x₀ k - moved w.L b x₀ o)‖ ≤ (R : ℝ)
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (finiteWindowBest_displacement_le_of_wrappedRadius
        w.L j k o x₀ (w.L/2) (half_pos w.pos).le hx b hb) (norm_nonneg a)).trans (Nat.le_ceil _)
    have h := finiteWindowTreeLift_weightedVariation_le_of_best w.L j (μ j)
      (fun _ => B) (G ∘ referenceUV_reanchor o) measurable_const hG' hBest
    rw [hWrap,lintegral_const] at h
    exact h.trans_lt (ENNReal.mul_lt_top hB.lt_top (measure_lt_top _ _))
  rw [finiteWindowLift_plane_eq_lift_wrapped w r hL η β o,
    VectorMeasure.variation_smul,lintegral_smul_measure]
  refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
  exact (referenceUV_weightedVariation_finsetSum_le Finset.univ _ _).trans_lt
    (ENNReal.sum_lt_top.mpr fun j _ => hTest j)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
