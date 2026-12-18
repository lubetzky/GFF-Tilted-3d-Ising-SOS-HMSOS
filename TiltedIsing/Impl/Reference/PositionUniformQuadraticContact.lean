-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionUniformContactTests
import TiltedIsing.Impl.Reference.PositionUniformSpatialTail
import TiltedIsing.Impl.Reference.PositionHistorySlopeLimit
import TiltedIsing.Impl.Reference.PositionWrapEventually
import TiltedIsing.Impl.RG.ReferencePlanarLocalReadoutFromVariation
import Mathlib.Tactic

/-! # Uniform signed quadratic Taylor tests -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

local notation "Quad" => ((Fin 2 ⊕ Fin 0) → ℝ × ℝ)

open scoped Classical in
/-- The signed wrapped test of a quadratic coefficient approaches its
planar test uniformly under weighted incoming comparison and a common
stronger moment. The constant test and either slope component are included. -/
theorem nativePositionQuadraticTest_sub_tendsto_of_spatialReserve
    {ι : Type*} {l : Filter ι} (T : ι → Ioi (0 : ℝ))
    (hT : Tendsto (fun i => (T i).val) l atTop)
    (r κ κ' : ℝ) (hr : 0 < r) (hκ : 0 ≤ κ) (hReserve : κ < κ')
    (U V : ι → VectorMeasure Quad ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation]
    (test : ℝ × ℝ → ℂ) (hTest : Measurable test) (hNorm : ∀ y, ‖test y‖ ≤ 1 + ‖y‖)
    (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hStrong : ∀ᶠ i in l,
      (∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂(V i).variation) ≤ M)
    (hVar : Tendsto (fun i =>
      haveI : Fact (0 < r*(T i).val) := ⟨mul_pos hr (T i).property⟩
      ∫⁻ x, referenceUV_torusSteinerWeight (r*(T i).val) κ (r • x)
        ∂(U i - V i).variation) l (𝓝 0)) :
    (∀ᶠ i in l, (V i).Integrable (fun x => test (x (.inl 1) - x (.inl 0)))) ∧
    Tendsto (fun i =>
      haveI : Fact (0 < (T i).val) := ⟨(T i).property⟩
      let sgn := referenceUV_positiveWrap (T i).val (.inl 0 : Fin 2 ⊕ Fin 0)
      let F x := test (nativeSquareQuadraticDisplacement (T i).val x)
      (∫ᵛ x, sgn.piecewise F (-F) x ∂[ContinuousLinearMap.mul ℝ ℂ; U i]) -
        (∫ᵛ x, test (x (.inl 1) - x (.inl 0)) ∂[ContinuousLinearMap.mul ℝ ℂ; V i])) l (𝓝 0) := by
  classical
  let pin : Fin 2 ⊕ Fin 0 := .inl 0
  let slot : Fin 2 ⊕ Fin 0 := .inl 1
  let t (i : ι) := (T i).val
  let ht (i : ι) : Fact (0 < t i) := ⟨(T i).property⟩
  let hrt (i : ι) : Fact (0 < r*t i) := ⟨mul_pos hr (T i).property⟩
  let S (i : ι) := {x : Quad | ∀ j, ‖x j - x pin‖ ≤ t i / 4}
  let v (x : Quad) := referencePlanar_steinerWeight κ (r • x)
  let w (i : ι) (x : Quad) :=
    have := hrt i
    referenceUV_torusSteinerWeight (r*t i) κ (r • x)
  let d (i : ι) : Quad → ℝ × ℝ :=
    have := ht i
    nativeSquareQuadraticDisplacement (t i)
  let F (i : ι) : Quad → ℂ :=
    have := ht i
    (referenceUV_positiveWrap (t i) pin).piecewise (test ∘ d i) (-(test ∘ d i))
  let G (x : Quad) := test (x slot - x pin)
  let c := max 1 r⁻¹
  have hc : 0 ≤ c := zero_le_one.trans (le_max_left _ _)
  have hvMeas : Measurable v :=
    (referencePlanar_steinerWeight_measurable κ).comp (measurable_const_smul r)
  have hwMeas (i : ι) : Measurable (w i) := by
    have := hrt i
    exact (referenceUV_torusSteinerWeight_measurable (r*t i) κ).comp (measurable_const_smul r)
  have hS (i : ι) : MeasurableSet (S i) := by
    rw [show S i = ⋂ j : Fin 2 ⊕ Fin 0, {x : Quad | ‖x j - x pin‖ ≤ t i/4} by
      ext x
      simp [S]]
    exact MeasurableSet.iInter fun j => measurableSet_le
      (((measurable_pi_apply j : Measurable (fun x : Quad => x j)).sub
        (measurable_pi_apply pin)).norm) measurable_const
  have hTail := receivingPlane_steinerTail_tendsto_of_spatialReserve V S hS
    r κ κ' hReserve M hM hStrong (fun B => by
      filter_upwards [hT.eventually (eventually_ge_atTop (4 * B^2 / r))] with i hi x hx
      obtain ⟨j, hj⟩ : ∃ j, t i / 4 < ‖x j - x pin‖ := by
        simpa only [S, mem_setOf_eq, not_forall, not_le] using hx
      let y := r • x
      have hDist := referenceUV_sqrt_dist_le_steinerLength
        (Finset.mem_image_of_mem y (Finset.mem_univ j))
        (Finset.mem_image_of_mem y (Finset.mem_univ pin))
      refine le_trans ?_ hDist
      have hScale : dist (y j) (y pin) = r * ‖x j - x pin‖ := by
        change dist (r • x j) (r • x pin) = _
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
      rw [hScale]
      exact Real.le_sqrt_of_sq_le (by
        have h₁ := (div_le_iff₀ hr).mp hi
        nlinarith [mul_le_mul_of_nonneg_left hj.le hr.le]))
  have hEq (i : ι) (x : Quad) (hx : x ∈ S i) : F i x = G x := by
    have := ht i
    obtain ⟨he, him⟩ := referencePlanar_wrapReanchor_eq_of_close (t i) pin x hx
    have hp : x ∈ referenceUV_positiveWrap (t i) pin := by
      change referenceUV_liftSign (referenceUV_wrapImages (t i) pin x) = 1
      rw [him, referenceUV_liftSign_zero]
    simp only [F, piecewise_eq_of_mem _ _ _ hp, Function.comp_apply, d,
      nativeSquareQuadraticDisplacement, G]
    change test (referenceUV_wrapReanchor (t i) pin x slot) = _
    rw [he]
    rfl
  have hFn (i : ι) (x : Quad) : ‖F i x‖ ≤ 1 + ‖d i x‖ := by
    have := ht i
    by_cases hx : x ∈ referenceUV_positiveWrap (t i) pin
    · simpa only [F, piecewise_eq_of_mem _ _ _ hx, Function.comp_apply] using hNorm (d i x)
    · simpa only [F, piecewise_eq_of_notMem _ _ _ hx, Pi.neg_apply, norm_neg,
        Function.comp_apply] using hNorm (d i x)
  have hwBound (i : ι) (x : Quad) : ‖F i x‖ₑ ≤ ENNReal.ofReal c * w i x := by
    have := ht i
    have := hrt i
    let q (j : Fin 2 ⊕ Fin 0) := referenceUV_toSquareTorus (r*t i) (r • x j)
    have hsub (L : ℝ) (y z : ℝ × ℝ) :
        referenceUV_toSquareTorus L y - referenceUV_toSquareTorus L z =
          referenceUV_toSquareTorus L (y-z) :=
      Prod.ext (AddCircle.coe_sub L y.1 z.1).symm (AddCircle.coe_sub L y.2 z.2).symm
    have hScale (y : ℝ × ℝ) :
        ‖referenceUV_toSquareTorus (r*t i) (r • y)‖ =
          r * ‖referenceUV_toSquareTorus (t i) y‖ := by
      simp only [referenceUV_toSquareTorus, Prod.norm_def, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, AddCircle.norm_coe_mul, abs_of_pos hr, mul_max_of_nonneg _ _ hr.le]
    have he : ‖referenceUV_squareCellLift (r*t i) (q slot - q pin)‖ = r * ‖d i x‖ := by
      rw [referenceUV_squareCellLift_norm _ Fact.out, show q slot - q pin =
        referenceUV_toSquareTorus (r*t i) (r • (x slot - x pin)) by
          rw [smul_sub]; exact hsub .., hScale]
      change _ = r * ‖referenceUV_wrapReanchor (t i) pin x slot‖
      change _ = r * ‖referenceUV_squareCellLift (t i)
        (referenceUV_toSquareTorus (t i) (x slot - x pin))‖
      rw [referenceUV_squareCellLift_norm _ Fact.out]
    have h₂ := referencePlanar_scaledTorus_localTest_le_weight (t i) r κ hκ x slot pin
    change ENNReal.ofReal (1 + ‖referenceUV_squareCellLift (r*t i) (q slot-q pin)‖) ≤ w i x at h₂
    rw [he] at h₂
    rw [← ofReal_norm]
    refine le_trans ?_ (mul_le_mul' le_rfl h₂)
    rw [← ENNReal.ofReal_mul hc]
    apply ENNReal.ofReal_le_ofReal
    refine (hFn i x).trans ?_
    have hcr : 1 ≤ c * r := (inv_le_iff_one_le_mul₀ hr).mp (le_max_right 1 r⁻¹)
    nlinarith [mul_le_mul_of_nonneg_right hcr (norm_nonneg (d i x)), le_max_left 1 r⁻¹]
  have hG (x : Quad) : ‖G x‖ₑ ≤ ENNReal.ofReal (c+1) * v x := by
    let a := referencePlanar_steinerWeight 0 (r • x)
    have ha : a ≠ ⊤ := ENNReal.ofReal_ne_top
    have ha1 : 1 ≤ a.toReal := by
      have h := referencePlanar_steinerWeight_one_le 0 le_rfl (r • x)
      exact_mod_cast ENNReal.toReal_mono ha h
    have hd := norm_sub_le_inv_mul_steinerWeight_zero hr x pin slot
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (hNorm _)).trans ?_
    have hd' : 1 + ‖x slot - x pin‖ ≤ (c+1) * a.toReal := by
      nlinarith [mul_le_mul_of_nonneg_right (le_max_right 1 r⁻¹) (ENNReal.toReal_nonneg (a := a))]
    refine (ENNReal.ofReal_le_ofReal hd').trans ?_
    rw [ENNReal.ofReal_mul (show 0 ≤ c + 1 by positivity), ENNReal.ofReal_toReal ha]
    exact mul_le_mul' le_rfl (referencePlanar_steinerWeight_mono_parameter κ 0 hκ (r • x))
  have hGInt : ∀ᶠ i in l, (V i).Integrable G := by
    filter_upwards [hStrong] with i hi
    refine ⟨(hTest.comp ((measurable_pi_apply slot).sub (measurable_pi_apply pin))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine (lintegral_mono hG).trans_lt ?_
    rw [lintegral_const_mul _ hvMeas]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (((lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ' κ
        hReserve.le (r • x)).trans hi).trans_lt hM.lt_top)
  have hFInt (i : ι) (μ : VectorMeasure Quad ℂ) [IsFiniteMeasure μ.variation] :
      μ.Integrable (F i) := by
    have := ht i
    have hm : Measurable (d i) := (measurable_pi_apply slot).comp
      (referenceUV_wrapReanchor_measurable (t i) pin)
    have hFm : Measurable (F i) := (hTest.comp hm).piecewise (referenceUV_positiveWrap_measurable (t i) pin)
      (hTest.comp hm).neg
    exact Integrable.of_bound hFm.aestronglyMeasurable (1 + t i/2) (ae_of_all _ fun x =>
      (hFn i x).trans (add_le_add_right (show ‖d i x‖ ≤ t i/2 from
        mem_closedBall_zero_iff.mp (referenceUV_squareCellLift_mem_closedBall (t i)
          (referenceUV_relativeTorusPositions (t i) pin x slot))) 1))
  refine ⟨hGInt, ?_⟩
  refine vectorMeasure_movingTest_sub_tendsto_of_envelopes U V F G w v S
    (2 * ENNReal.ofReal (c+1)) (by finiteness)
    (hGInt.mono fun i hi => ⟨hFInt i (U i), hFInt i (V i), hi⟩)
    hS (fun i x => (hwBound i x).trans (mul_le_mul' ?_ le_rfl)) (fun i x => ?_)
    hvMeas hwMeas hEq hVar hTail
  · rw [two_mul]
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans le_self_add
  · calc
      _ ≤ ‖F i x‖ₑ + ‖G x‖ₑ := enorm_sub_le
      _ ≤ ENNReal.ofReal (c+1) * v x + ENNReal.ofReal (c+1) * v x := by
        have := hrt i
        refine add_le_add ((hwBound i x).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith))
          (referencePlanar_torusSteinerWeight_le_planar (r*t i) κ hκ (r • x)))) (hG x)
      _ = _ := by rw [← add_mul, ← two_mul, mul_assoc]

end TiltedIsing.Impl.Reference.Packet7R1
