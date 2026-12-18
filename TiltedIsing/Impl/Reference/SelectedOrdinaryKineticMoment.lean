-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryQuadraticSeries
import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import TiltedIsing.Impl.RG.ReferencePlanarLimitTransfer
import Mathlib.Tactic

/-! # Displacement moments from the signed quadratic coefficient budget -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private abbrev Positions := (Fin 2 ⊕ Fin 0) → ℝ × ℝ

private def displacement (x : Positions) : ℝ × ℝ := x (.inl 1) - x (.inl 0)

private theorem displacement_continuous : Continuous displacement :=
  (continuous_apply _).sub (continuous_apply _)

/-- The same finite-period envelope used for the kinetic stencil controls
the plane displacement's second moment. The bound requires convergence
of the signed coefficients in total variation. -/
theorem selectedOrdinaryQuadratic_secondMoment_le_of_weightedLimit
    (t r κ : ℝ) (ht : 0 < t) (hr : 0 < r) (hκ : 0 ≤ κ)
    (μ : ℝ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (ν : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hVar : Tendsto (fun L => VectorMeasure.etvDist (μ L) ν) atTop (𝓝 0))
    (M : ℝ≥0∞)
    (hMass : ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < t*L,
      letI : Fact (0 < r*(t*L)) := ⟨mul_pos hr hT⟩
      (∫⁻ x, referenceUV_torusSteinerWeight (r*(t*L)) κ (fun l => r • x l)
        ∂(μ L).variation) ≤ M) :
    (∫⁻ x, ENNReal.ofReal (‖r • (x (.inl 1) - x (.inl 0))‖^2) ∂ν.variation) ≤ M := by
  classical
  let side (k : ℕ) := referencePlanar_side k / (r*t)
  have hSide : Tendsto side atTop atTop :=
    referencePlanar_side_tendsto.atTop_div_const (mul_pos hr ht)
  have hPeriod (k : ℕ) : r * (t * side k) = referencePlanar_side k := by
    dsimp [side]
    field_simp
  let E (k : ℕ) : Set Positions := univ.pi (fun _ => Metric.closedBall 0 (k : ℝ))
  let W (x : Positions) := ENNReal.ofReal (‖r • displacement x‖^2)
  have hW : Measurable W :=
    (((continuous_const_smul r).comp displacement_continuous).norm.pow 2).measurable.ennreal_ofReal
  have hWPlane (x : Positions) : W x ≤ referencePlanar_steinerWeight κ (fun l => r • x l) := by
    let y (l : Fin 2 ⊕ Fin 0) := r • x l
    let S := Finset.univ.image y
    have hS : S.Nonempty := Finset.univ_nonempty.image _
    have hd : ‖displacement y‖ ≤ Metric.diam (↑S : Set (ℝ × ℝ)) := by
      rw [displacement, ← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem S.finite_toSet.isBounded
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    apply ENNReal.ofReal_le_ofReal
    change ‖r • displacement x‖^2 ≤ referenceUV_steinerWeight κ S
    rw [show r • displacement x = displacement y from smul_sub _ _ _]
    unfold referenceUV_steinerWeight
    exact (pow_le_pow_left₀ (norm_nonneg _) (show ‖displacement y‖ ≤ 1 + _ by linarith) 2).trans
      (le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp (by positivity [referenceUV_steinerLength_nonneg S hS])))
  have hconv : Tendsto (fun k => (ν - μ (side k)).variation univ) atTop (𝓝 0) :=
    (hVar.comp hSide).congr fun k => VectorMeasure.etvDist_comm (μ (side k)) ν
  change (∫⁻ x, W x ∂ν.variation) ≤ M
  refine referencePlanar_lintegral_variation_le_of_tendsto (fun k => μ (side k)) ν
    hconv W hW
    (fun k x => referencePlanar_torusSteinerWeight k κ (fun l => r • x l)) E
    (fun _ => MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet)
    (fun _ _ h => Set.pi_mono fun _ _ =>
      Metric.closedBall_subset_closedBall (by exact_mod_cast h)) ?_ ?_ ?_ M ?_
  · refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ?_
    obtain ⟨k, hk⟩ := exists_nat_ge (∑ l, ‖y l‖)
    exact ⟨k, fun l _ => mem_closedBall_zero_iff.mpr
      ((Finset.single_le_sum (fun l _ => norm_nonneg (y l)) (Finset.mem_univ l)).trans hk)⟩
  · intro k
    refine ⟨ENNReal.ofReal ((2*r*k)^2), ENNReal.ofReal_ne_top, fun x hx => ?_⟩
    apply ENNReal.ofReal_le_ofReal
    rw [displacement, smul_sub]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hnorm l : ‖r • x l‖ ≤ r*k := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hx l (mem_univ l))) hr.le
    exact (norm_sub_le _ _).trans ((add_le_add (hnorm _) (hnorm _)).trans_eq (by ring))
  · intro k
    obtain ⟨K, hK⟩ := exists_nat_ge (r * (k : ℝ))
    filter_upwards [referencePlanar_steinerWeight_eventually_le (I := Fin 2 ⊕ Fin 0) κ hκ K]
      with n hn x hx
    refine (hWPlane x).trans (hn _ fun l _ => mem_closedBall_zero_iff.mpr ?_)
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hx l (mem_univ l))) hr.le).trans hK
  · filter_upwards [hSide.eventually hMass] with k hk
    have hpos : 0 < t * side k := by
      rw [← mul_pos_iff_of_pos_left hr, hPeriod]
      exact referencePlanar_side_pos k
    simpa only [Function.comp_apply, hPeriod, referencePlanar_torusSteinerWeight] using hk hpos

/-- The plane quadratic coefficient has the second moment required for the
kinetic readout whenever its weighted finite-period envelope is finite. -/
theorem selectedOrdinaryQuadratic_secondMoment_integrable_of_weightedLimit
    (t r κ : ℝ) (ht : 0 < t) (hr : 0 < r) (hκ : 0 ≤ κ)
    (μ : ℝ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (ν : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hVar : Tendsto (fun L => VectorMeasure.etvDist (μ L) ν) atTop (𝓝 0))
    (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hMass : ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < t*L,
      letI : Fact (0 < r*(t*L)) := ⟨mul_pos hr hT⟩
      (∫⁻ x, referenceUV_torusSteinerWeight (r*(t*L)) κ (fun l => r • x l)
        ∂(μ L).variation) ≤ M) :
    Integrable (fun x => ‖x (.inl 1) - x (.inl 0)‖^2) ν.variation := by
  have h := selectedOrdinaryQuadratic_secondMoment_le_of_weightedLimit t r κ ht hr hκ
    μ ν hVar M hMass
  have hs : Integrable (fun x : Positions => ‖r • displacement x‖^2) ν.variation := by
    refine ⟨((continuous_const_smul r).comp displacement_continuous).norm.pow 2
      |>.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    simpa only [displacement, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)] using
      h.trans_lt (lt_top_iff_ne_top.mpr hM)
  have hscaled := hs.const_mul (r^2)⁻¹
  convert hscaled using 1
  funext x
  simp only [norm_smul, Real.norm_of_nonneg hr.le, mul_pow, displacement]
  field_simp

end TiltedIsing.Impl.Reference.Packet7R1
