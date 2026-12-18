-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionVariationHolomorphy
import all TiltedIsing.Impl.Reference.PositionReceivingCompactBudget
import Mathlib.Tactic

/-! # Uniform period tails for signed receiving coefficients -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- Setwise holomorphy and a common variation bound upgrade fixed-coupling
variation convergence of a signed coefficient to a common period threshold
on each compact subset of the disc. -/
theorem receivingVariation_uniform_tendsto_of_bounded
    {X : Type*} [MeasurableSpace X]
    (U : ℝ → ℂ → VectorMeasure X ℂ) (Y : ℂ → VectorMeasure X ℂ)
    {d r B : ℝ} (hrd : r < d) (hB : 0 ≤ B)
    {K : Set ℂ} (hK : IsCompact K) (hSub : K ⊆ ball 0 r)
    (hFinite : ∀ᶠ L : ℝ in atTop,
      (∀ S, MeasurableSet S → DifferentiableOn ℂ (fun g => U L g S) (ball 0 d)) ∧
      ∀ g ∈ ball (0 : ℂ) d, (U L g).variation univ ≤ ENNReal.ofReal B)
    (hLimit : ∀ g ∈ K, Tendsto (fun L => VectorMeasure.etvDist (U L g) (Y g)) atTop (𝓝 0)) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ g ∈ K,
      VectorMeasure.etvDist (U L g) (Y g) ≤ ε := by
  let C := B / (d-r)
  have hC : 0 ≤ C := div_nonneg hB (sub_nonneg.mpr hrd.le)
  let err (L : ℝ) (g : ℂ) := VectorMeasure.etvDist (U L g) (Y g)
  have hLip : ∀ᶠ L : ℝ in atTop, ∀ g ∈ K, ∀ h ∈ K,
      VectorMeasure.etvDist (U L g) (U L h) ≤ ENNReal.ofReal (C * dist g h) :=
    hFinite.mono fun L hL g hg h hh =>
      receivingVariation_sub_le_of_differentiableOn (U L) hrd hB hL.1 hL.2 (hSub hg) (hSub hh)
  have hY (g : ℂ) (hg : g ∈ K) (h : ℂ) (hh : h ∈ K) :
      VectorMeasure.etvDist (Y g) (Y h) ≤ ENNReal.ofReal (C * dist g h) := by
    have hFirst := (hLimit g hg).add (tendsto_const_nhds (x := ENNReal.ofReal (C * dist g h)))
    have hLim := hFirst.add (hLimit h hh)
    simp only [zero_add, add_zero] at hLim
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hLim
    filter_upwards [hLip] with L hL
    rw [← VectorMeasure.etvDist_comm (Y g) (U L g)]
    refine (VectorMeasure.etvDist_triangle (Y g) (U L g) (Y _)).trans ?_
    exact (add_le_add le_rfl ((VectorMeasure.etvDist_triangle (U L g) (U L h) (Y h)).trans
      (add_le_add (hL g hg h hh) le_rfl))).trans_eq (add_assoc _ _ _).symm
  apply eventually_comparison_le_on_compact hK err hLimit
  intro g hg ε hε
  let e := min ε 1
  have he : 0 < e := lt_min hε zero_lt_one
  have heFin : e ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  let δ := e.toReal / (2*C+1)
  have hδ : 0 < δ := div_pos (ENNReal.toReal_pos he.ne' heFin) (by positivity)
  refine ⟨ball g δ, isOpen_ball, mem_ball_self hδ, ?_⟩
  filter_upwards [hLip] with L hL z hz
  have hDist : dist z g < δ := mem_ball.mp hz.1
  have hRate : 2 * (C * dist z g) ≤ e.toReal := by
    have h := (lt_div_iff₀ (show 0 < 2*C+1 by positivity)).mp hDist
    nlinarith only [h, dist_nonneg (x := z) (y := g)]
  have hErr : ENNReal.ofReal (C * dist z g) + ENNReal.ofReal (C * dist z g) ≤ ε := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← two_mul]
    exact (ENNReal.ofReal_le_ofReal hRate).trans ((ENNReal.ofReal_toReal heFin).le.trans (min_le_left _ _))
  calc
    err L z ≤ VectorMeasure.etvDist (U L z) (U L g) +
        (err L g + VectorMeasure.etvDist (Y g) (Y z)) :=
      (VectorMeasure.etvDist_triangle _ (U L g) _).trans (add_le_add le_rfl
        (VectorMeasure.etvDist_triangle _ (Y g) _))
    _ ≤ ENNReal.ofReal (C * dist z g) + (err L g + ENNReal.ofReal (C * dist z g)) := by
      refine add_le_add (hL z hz.2 g hg) (add_le_add le_rfl ?_)
      rw [VectorMeasure.etvDist_comm]
      exact hY z hz.2 g hg
    _ ≤ err L g + ε := by
      rw [add_left_comm]
      exact add_le_add le_rfl hErr

end TiltedIsing.Impl.Reference.Packet7R1
