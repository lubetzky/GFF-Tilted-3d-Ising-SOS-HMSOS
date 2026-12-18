-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardPlacedLineWinding
import TiltedIsing.Impl.RG.ReferencePlanarNoncentralTreeMass
import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import all TiltedIsing.Impl.Reference.ContinuumShellMass
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

private theorem ward_lintegral_product_noncentral_le {I : Type} [Fintype I] [DecidableEq I]
    (A : I → (ℝ × ℝ) → ℝ≥0∞) (hA : ∀ i, Measurable (A i)) (t : ℝ) :
    let S := {x : ℝ × ℝ | t ≤ ‖x‖}
    let central := Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) t)
    let M := Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
    (∫⁻ x in centralᶜ, ∏ i, A i (x i) ∂M) ≤
      ∑ k : I, ∏ i : I, if i = k then ∫⁻ x in S, A i x else ∫⁻ x, A i x := by
  classical
  intro S central M
  have hs : MeasurableSet central := MeasurableSet.univ_pi fun _ => measurableSet_closedBall
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_norm.measurable
  let F (k i : I) : (ℝ × ℝ) → ℝ≥0∞ := if i = k then S.indicator (A i) else A i
  have hF (k i : I) : Measurable (F k i) := by
    by_cases e : i = k
    · simpa only [F, ite_eq_left e] using (hA i).indicator hS
    · simpa only [F, ite_eq_right e] using hA i
  let J (k : I) (x : I → ℝ × ℝ) := ∏ i, F k i (x i)
  have hJ (k : I) : Measurable (J k) :=
    Finset.measurable_prod _ fun i _ => (hF k i).comp (measurable_pi_apply i)
  rw [← lintegral_indicator hs.compl]
  calc
    _ ≤ ∫⁻ x, ∑ k, J k x ∂M := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ central
      · simp only [Set.indicator_of_notMem (show x ∉ centralᶜ from fun h => h hx), zero_le]
      · have hex : ∃ k : I, x k ∉ Metric.closedBall (0 : ℝ × ℝ) t := by
          by_contra! H
          exact hx (fun i _ => H i)
        obtain ⟨k, hk⟩ := hex
        have hmem : x k ∈ S := by
          change t ≤ ‖x k‖
          exact (lt_of_not_ge (fun h => hk (by simpa [dist_zero_right] using h))).le
        rw [Set.indicator_of_mem (show x ∈ centralᶜ from hx)]
        have he : (∏ i, A i (x i)) = J k x := by
          apply Finset.prod_congr rfl
          intro i _
          by_cases e : i = k
          · subst i
            simp only [F, ite_true, Set.indicator_of_mem hmem]
          · simp only [F, ite_eq_right e]
        rw [he]
        exact Finset.single_le_sum (f := fun i => J i x) (fun _ _ => zero_le) (Finset.mem_univ k)
    _ = _ := by
      rw [lintegral_finsetSum _ fun k _ => hJ k]
      apply Finset.sum_congr rfl
      intro k _
      rw [show (∫⁻ x, J k x ∂M) = ∏ i, ∫⁻ z, F k i z from
        referencePlanar_lintegral_pi_prod _ _ (hF k)]
      apply Finset.prod_congr rfl
      intro i _
      by_cases e : i = k
      · simp only [F, ite_eq_left e, lintegral_indicator hS]
      · simp only [F, ite_eq_right e]

/-- The part of the differentiated planar tree outside the native
central translation domain gains one marked tail. Other lines keep
their engineering costs, including every contracted derivative. -/
theorem selectedWardPlanarTree_noncentralJetMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C a κ₀ : ℝ, 0 < C ∧ 0 < a ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        let σ := packet7InitialRadius D/2
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ (L κ : ℝ), 1 ≤ R*L → 0 ≤ κ → κ ≤ κ₀ →
        ∀ {I : Type} [Fintype I] [DecidableEq I] {q : ℕ}
          (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2)) (h k : I → Fin q),
          let n i := (d (h i)).length + (e (k i)).length
          (∀ i, n i ≤ 4) →
          let central := Set.univ.pi fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (σ*L/2)
          let M := Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
          let A i (x : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • x) 0) *
            ‖nativeSquarePlanarPlacementCovariance D g j χ ψ (fun _ => 0) (fun _ => x) d e (h i) (k i)‖ₑ
          (∫⁻ x in centralᶜ, ∏ i, A i (x i) ∂M) ≤
            ∑ k : I, ∏ i : I, if i = k then
              ENNReal.ofReal (C * R^(1+n i) / R^2 * Real.exp (-a*Real.sqrt (R*(σ*L/2))))
            else ENNReal.ofReal (C * R^(1+n i) / R^2) := by
  classical
  obtain ⟨B, d₀, hB, hd₀, hLine⟩ := selectedWardPlacedLine_windingEnvelope P
  obtain ⟨I₀, hI₀, hMass⟩ := weightedShellMass_of_decay (d := d₀/2) (half_pos hd₀)
  refine ⟨B*I₀, d₀/2, d₀/2/4, mul_pos hB hI₀, half_pos hd₀, by positivity, ?_⟩
  intro chart g j D R σ hz L κ hrL hκ hcap I _ _ q χ ψ d e h k n hn central M A
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hL : 0 < L := pos_of_mul_pos_right (zero_lt_one.trans_le hrL) hR.le
  have hσ : 0 < σ := by
    have hw := packet7C3SelectedChart_gaussianWidth_mem_compact P chart
    exact hw.1.trans_le hw.2.1
  have hA (i : I) : Measurable (A i) := by
    have hw : Continuous (fun x : ℝ × ℝ => referenceUV_steinerEdgeWeight κ (R • x) 0) := by
      simp only [referenceUV_steinerEdgeWeight, dist_zero_right]
      fun_prop
    have hZero : Measurable (fun _ : ℝ × ℝ => (0 : Fin q → ℝ × ℝ)) := measurable_const
    have hp := (measurable_nativePositionPlaneCovariance D g j hz χ ψ d e).comp
      (hZero.prodMk (Measurable.of_eval fun _ => measurable_id))
    exact hw.measurable.ennreal_ofReal.mul (((measurable_pi_apply (k i)).comp
      ((measurable_pi_apply (h i)).comp hp)).enorm)
  have hTail (i : I) (t : ℝ) :
      (∫⁻ x in {x : ℝ × ℝ | t ≤ ‖x‖}, A i x) ≤
        ENNReal.ofReal ((B*I₀)*R^(1+n i)/R^2*Real.exp (-(d₀/2)*Real.sqrt (R*t))) := by
    let H := B*R^(1+n i)
    let F (x : ℝ × ℝ) := ENNReal.ofReal (H*Real.exp (-(d₀/2)*Real.sqrt (R*‖x‖)))
    let c := Real.exp (-(d₀/2)*Real.sqrt (R*t))
    let W (x : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • x) 0)
    have hBound := hMass hR (show 0 ≤ H by dsimp only [H]; positivity) hκ hcap hR.le le_rfl F (fun _ => le_rfl)
    calc
      _ ≤ ∫⁻ x in {x : ℝ × ℝ | t ≤ ‖x‖}, W x * F x * ENNReal.ofReal c := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ)))
          (measurableSet_le measurable_const continuous_norm.measurable :
            MeasurableSet {x : ℝ × ℝ | t ≤ ‖x‖})] with x hx
        change W x * ‖nativeSquarePlanarPlacementCovariance D g j χ ψ
          (fun _ => 0) (fun _ => x) d e (h i) (k i)‖ₑ ≤ W x * F x * ENNReal.ofReal c
        rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
        refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
        have hP := (hLine chart g j hz L hrL χ ψ (fun _ => 0) (fun _ => x) d e (h i) (k i) (hn i)).1
        refine hP.trans ?_
        simp only [sub_zero]
        have hExp : Real.exp (-(d₀/2)*Real.sqrt (R*‖x‖)) ≤ c :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
            (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hx hR.le)) (by linarith))
        change H * Real.exp (-d₀*Real.sqrt (R*‖x‖)) ≤ _
        rw [show -d₀*Real.sqrt (R*‖x‖) = -(d₀/2)*Real.sqrt (R*‖x‖) + -(d₀/2)*Real.sqrt (R*‖x‖) by ring,
          Real.exp_add, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hExp (by dsimp only [H]; positivity)
      _ ≤ ∫⁻ x, W x*F x*ENNReal.ofReal c := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = (∫⁻ x, W x*F x)*ENNReal.ofReal c := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := (mul_le_mul' hBound le_rfl).trans_eq (by
        rw [← ENNReal.ofReal_mul (by positivity)]
        dsimp only [H, c]
        ring_nf)
  refine (ward_lintegral_product_noncentral_le A hA (σ*L/2)).trans ?_
  apply Finset.sum_le_sum
  intro k _
  apply Finset.prod_le_prod
  intro i _
  by_cases hEq : i = k
  · simp only [ite_eq_left hEq]
    exact hTail i (σ*L/2)
  · simp only [ite_eq_right hEq]
    simpa only [show {x : ℝ × ℝ | 0 ≤ ‖x‖} = Set.univ from
      Set.eq_univ_of_forall (fun _ => norm_nonneg _), Measure.restrict_univ, mul_zero,
      Real.sqrt_zero, Real.exp_zero, mul_one] using hTail i 0

end TiltedIsing.Impl.RG.Weak51.WardMerger
