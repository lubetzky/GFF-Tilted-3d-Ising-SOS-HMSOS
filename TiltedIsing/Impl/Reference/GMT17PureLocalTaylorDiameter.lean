-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TiltedIsing.Impl.RG.RenormalizedTreeVertexEstimate
import Mathlib.Tactic

/-! # Diameter reserve for a field on a Taylor segment

An interpolation point can lie outside the original diameter ball on a
quotient torus. The two bounds from the ends of the segment together
spend at most three halves of the original diameter. The dyadic scale
change then leaves a strict spatial reserve for the Taylor moment.
-/

public section

namespace TiltedIsing.Impl.Reference

open Set

/-- The diameter cost of replacing one point by a sampled point near a
Taylor segment, using distance inequalities along the segment. -/
theorem diam_insert_le_of_taylorSegment {E : Type*} [PseudoMetricSpace E] {X : Set E}
    (hX : Bornology.IsBounded X) {x y p u : E} (hx : x ∈ X) (hy : y ∈ X)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hxp : dist x p ≤ τ * dist x y) (hyp : dist y p ≤ (1 - τ) * dist x y) :
    Metric.diam (insert u X) ≤ 3 / 2 * Metric.diam X + dist u p := by
  have hD : 0 ≤ Metric.diam X := Metric.diam_nonneg
  have hxy := Metric.dist_le_diam_of_mem hX hx hy
  have hclose (z : E) (hz : z ∈ X) : dist u z ≤ 3 / 2 * Metric.diam X + dist u p := by
    have hbound : dist p z ≤ 3 / 2 * Metric.diam X := by
      by_cases h : τ ≤ 1 / 2
      · have hp := dist_triangle p x z
        rw [dist_comm p x] at hp
        have h' := mul_le_mul_of_nonneg_left hxy hτ.1
        have hhalf := mul_le_mul_of_nonneg_right h hD
        linarith [Metric.dist_le_diam_of_mem hX hx hz]
      · have hp := dist_triangle p y z
        rw [dist_comm p y] at hp
        have h' := mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hτ.2)
        have hhalf := mul_le_mul_of_nonneg_right (show 1 - τ ≤ 1 / 2 by linarith) hD
        linarith [Metric.dist_le_diam_of_mem hX hy hz]
    linarith [dist_triangle u p z]
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro a ha b hb
  rcases Set.mem_insert_iff.mp ha with hae | ha
  · subst a
    rcases Set.mem_insert_iff.mp hb with hbe | hb
    · subst b
      rw [dist_self]
      positivity
    · exact hclose b hb
  · rcases Set.mem_insert_iff.mp hb with hbe | hb
    · subst b
      rw [dist_comm a u]
      exact hclose a ha
    · linarith [Metric.dist_le_diam_of_mem hX ha hb, dist_nonneg (x := u) (y := p)]

/-- After the dyadic scale change the Taylor subtraction spends at most
three quarters of the input diameter in the exponential, plus the
sampling displacement. -/
theorem taylorDiameterWeight_succ_le {E : Type*} [PseudoMetricSpace E] {X : Set E}
    (hX : Bornology.IsBounded X) {x y p u : E} (hx : x ∈ X) (hy : y ∈ X)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hxp : dist x p ≤ τ * dist x y) (hyp : dist y p ≤ (1 - τ) * dist x y)
    {s κ : ℝ} (hs : 0 ≤ s) (hκ : 0 ≤ κ) :
    Real.exp (κ * Real.sqrt ((s / 2) * Metric.diam (insert u X))) ≤
      Real.exp (κ * Real.sqrt ((3 * s / 4) * Metric.diam X)) *
      Real.exp (κ * Real.sqrt ((s / 2) * dist u p)) := by
  have hdiam := mul_le_mul_of_nonneg_left (diam_insert_le_of_taylorSegment (u := u) hX hx hy hτ hxp hyp)
    (show 0 ≤ s / 2 by positivity)
  have hparts : s / 2 * (3 / 2 * Metric.diam X + dist u p) =
      3 * s / 4 * Metric.diam X + s / 2 * dist u p := by ring
  rw [hparts] at hdiam
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [← mul_add]
  have hab (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb]
  exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hdiam).trans
    (hab _ _ (by positivity) (by positivity))) hκ

/-- The diameter reserve pays up to two Taylor moments with the
dyadic factor appearing explicitly, uniformly in the scale. -/
theorem taylorDiameterWeight_succ_moment_le (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type} [PseudoMetricSpace E] {X : Set E},
      Bornology.IsBounded X → ∀ {x y p u : E}, x ∈ X → y ∈ X →
      ∀ {τ : ℝ}, τ ∈ Set.Icc (0 : ℝ) 1 →
      dist x p ≤ τ * dist x y → dist y p ≤ (1 - τ) * dist x y →
      ∀ {s : ℝ}, 0 ≤ s → ∀ r : ℕ, r ≤ 2 →
      ((s / 2) * dist x y)^r * Real.exp (κ * Real.sqrt ((s / 2) * Metric.diam (insert u X))) ≤
        C * (1 / 2 : ℝ)^r * Real.exp (κ * Real.sqrt (s * Metric.diam X)) *
          Real.exp (κ * Real.sqrt ((s / 2) * dist u p)) := by
  obtain ⟨C, hC, hp⟩ :=
    RG.shortMemory_polynomial_le_stretched_exp (κ / 8) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro E _ X hX x y p u hx hy τ hτ hxp hyp s hs r hr
  let D := s * Metric.diam X
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hd : (s / 2) * dist x y ≤ (1 / 2 : ℝ) * D := by
    dsimp [D]
    linarith [mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hX hx hy) hs]
  have hm : D^r ≤ C * Real.exp (κ / 8 * Real.sqrt D) := by
    refine (pow_le_pow_left₀ hD (show D ≤ 1 + D by linarith) r).trans ?_
    exact (pow_le_pow_right₀ (show 1 ≤ 1 + D by linarith) hr).trans (hp D hD)
  have hroot : Real.sqrt ((3 * s / 4) * Metric.diam X) ≤ (7 / 8 : ℝ) * Real.sqrt D := by
    have h : (3 * s / 4) * Metric.diam X = (3 / 4 : ℝ) * D := by dsimp [D]; ring
    rw [h, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (Real.sqrt_nonneg _)
  have he : Real.exp (κ / 8 * Real.sqrt D) *
      Real.exp (κ * Real.sqrt ((3 * s / 4) * Metric.diam X)) ≤ Real.exp (κ * Real.sqrt D) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hroot hκ.le])
  calc
    _ ≤ ((1 / 2 : ℝ) * D)^r *
        (Real.exp (κ * Real.sqrt ((3 * s / 4) * Metric.diam X)) *
          Real.exp (κ * Real.sqrt ((s / 2) * dist u p))) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hd r)
        (taylorDiameterWeight_succ_le hX hx hy hτ hxp hyp hs hκ.le) (by positivity) (by positivity)
    _ ≤ (1 / 2 : ℝ)^r * (C * Real.exp (κ / 8 * Real.sqrt D)) *
        (Real.exp (κ * Real.sqrt ((3 * s / 4) * Metric.diam X)) *
          Real.exp (κ * Real.sqrt ((s / 2) * dist u p))) := by
      rw [mul_pow]
      gcongr
    _ = C * (1 / 2 : ℝ)^r *
        (Real.exp (κ / 8 * Real.sqrt D) * Real.exp (κ * Real.sqrt ((3 * s / 4) * Metric.diam X))) *
        Real.exp (κ * Real.sqrt ((s / 2) * dist u p)) := by ring
    _ ≤ _ := by gcongr

/-- The geometric bound retains a positive decay rate about the input
anchor after paying for the Taylor moment and the output diameter.
This rate is available to bound the column of the sampled replacement. -/
theorem taylorDiameterWeight_succ_moment_anchor_le (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type} [PseudoMetricSpace E] {X : Set E},
      Bornology.IsBounded X → ∀ {x y p u : E}, x ∈ X → y ∈ X →
      ∀ {τ : ℝ}, τ ∈ Set.Icc (0 : ℝ) 1 →
      dist x p ≤ τ * dist x y → dist y p ≤ (1 - τ) * dist x y →
      ∀ {s : ℝ}, 0 ≤ s → ∀ r : ℕ, r ≤ 2 →
      ((s / 2) * dist x y)^r * Real.exp (κ * Real.sqrt ((s / 2) * Metric.diam (insert u X))) *
          Real.exp (κ / 16 * Real.sqrt ((s / 2) * dist x u)) ≤
        C * (1 / 2 : ℝ)^r * Real.exp (κ * Real.sqrt (s * Metric.diam X)) *
          Real.exp (17 * κ / 16 * Real.sqrt ((s / 2) * dist u p)) := by
  obtain ⟨C, hC, hmoment⟩ := taylorDiameterWeight_succ_moment_le (κ / 2) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro E _ X hX x y p u hx hy τ hτ hxp hyp s hs r hr
  let D := Real.sqrt (s * Metric.diam X)
  let e := Real.sqrt ((s / 2) * dist u p)
  let T := ((s / 2) * dist x y)^r
  let W := Real.exp (κ / 2 * Real.sqrt ((s / 2) * Metric.diam (insert u X)))
  have hW : W ≤ Real.exp (κ / 2 * ((7 / 8 : ℝ) * D)) * Real.exp (κ / 2 * e) := by
    refine (taylorDiameterWeight_succ_le hX hx hy hτ hxp hyp hs
      (show 0 ≤ κ / 2 by positivity)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show 3 * s / 4 * Metric.diam X = (3 / 4 : ℝ) * (s * Metric.diam X) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (Real.sqrt_nonneg _)
  have hxp' : dist x p ≤ Metric.diam X :=
    hxp.trans ((mul_le_of_le_one_left dist_nonneg hτ.2).trans
      (Metric.dist_le_diam_of_mem hX hx hy))
  have hxu : (s / 2) * dist x u ≤ s * Metric.diam X + (s / 2) * dist u p := by
    have h := dist_triangle x p u
    rw [dist_comm p u] at h
    calc
      _ ≤ (s / 2) * (Metric.diam X + dist u p) :=
        mul_le_mul_of_nonneg_left (h.trans (add_le_add hxp' le_rfl)) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hs (Metric.diam_nonneg (s := X))]
  have hanchor : Real.exp (κ / 16 * Real.sqrt ((s / 2) * dist x u)) ≤
      Real.exp (κ / 16 * D) * Real.exp (κ / 16 * e) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (Real.sqrt_le_sqrt hxu).trans ?_
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (mul_nonneg hs (Metric.diam_nonneg (s := X))),
      Real.sq_sqrt (show 0 ≤ s / 2 * dist u p by positivity),
      mul_nonneg (Real.sqrt_nonneg (s * Metric.diam X))
        (Real.sqrt_nonneg (s / 2 * dist u p))]
  have hT : T * W ≤ C * (1 / 2 : ℝ)^r * Real.exp (κ / 2 * D) * Real.exp (κ / 2 * e) :=
    hmoment hX hx hy hτ hxp hyp hs r hr
  have hW₂ : W * W = Real.exp (κ * Real.sqrt ((s / 2) * Metric.diam (insert u X))) := by
    dsimp only [W]
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (T * W) * W * Real.exp (κ / 16 * Real.sqrt ((s / 2) * dist x u)) := by
      rw [mul_assoc T W W, hW₂]
    _ ≤ (C * (1 / 2 : ℝ)^r * Real.exp (κ / 2 * D) * Real.exp (κ / 2 * e)) *
        (Real.exp (κ / 2 * ((7 / 8 : ℝ) * D)) * Real.exp (κ / 2 * e)) *
        (Real.exp (κ / 16 * D) * Real.exp (κ / 16 * e)) :=
      mul_le_mul (mul_le_mul hT hW (by dsimp [W]; positivity) (by positivity))
        hanchor (Real.exp_nonneg _) (by positivity)
    _ = _ := by
      rw [show κ * D = κ / 2 * D + κ / 2 * ((7 / 8 : ℝ) * D) + κ / 16 * D by ring,
        show (17 * κ / 16) * e = κ / 2 * e + κ / 2 * e + κ / 16 * e by ring]
      simp only [Real.exp_add]
      ring

end TiltedIsing.Impl.Reference
