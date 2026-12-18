-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic

/-! # Finite representatives for bounded coefficient heads with uniform tails -/

public section

open Filter Metric
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Approximate a family by representatives in the original set. This
allows the centers to keep the exact algebraic and primitive Gram
admissibility of the data. The coefficient map can include the weights. -/
theorem exists_finite_representatives_of_uniform_coefficient_tails
    {X I : Type*} (U : Set X) (f : X → I → ℂ) (B : ℝ)
    (hB : ∀ x ∈ U, ∀ i, ‖f x i‖ ≤ B)
    (hTail : ∀ η : ℝ, 0 < η → ∃ H : Finset I, ∀ x ∈ U,
      (∑' i : {i // i ∉ H}, ENNReal.ofReal ‖f x i.val‖) ≤ ENNReal.ofReal η)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : Set X, T ⊆ U ∧ T.Finite ∧ ∀ x ∈ U, ∃ y ∈ T,
      (∑' i, ENNReal.ofReal ‖f x i - f y i‖) < ENNReal.ofReal ε := by
  classical
  obtain ⟨H, hH⟩ := hTail (ε / 4) (by positivity)
  let R : ℝ := max B 0
  let a : ℝ := ε / (4 * ((H.card : ℝ) + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  let head (x : X) : H → ℂ := fun i => f x i.val
  have hSubset : head '' U ⊆ closedBall 0 R := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
    exact fun i => (hB x hx _).trans (le_max_left _ _)
  obtain ⟨S, hS, hSfinite, hCover⟩ :=
    exists_finite_cover_balls_of_isCompact_closure
      ((isBounded_closedBall.subset hSubset).isCompact_closure) ha
  let finiteCenters : Finite S := hSfinite.to_subtype
  let pick (v : S) : X := (hS v.property).choose
  have hPick (v : S) : pick v ∈ U ∧ head (pick v) = v.val :=
    (hS v.property).choose_spec
  refine ⟨Set.range pick, ?_, Set.finite_range _, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact (hPick z).1
  · intro x hx
    obtain ⟨v, hv, hvx⟩ := Set.mem_iUnion₂.mp (hCover (Set.mem_image_of_mem _ hx))
    let y := pick ⟨v, hv⟩
    have hy : y ∈ U := (hPick ⟨v, hv⟩).1
    refine ⟨y, Set.mem_range_self (⟨v, hv⟩ : S), ?_⟩
    have hb : ‖head x - head y‖ < a := by
      change ‖head x - head (pick ⟨v, hv⟩)‖ < a
      rw [(hPick ⟨v, hv⟩).2, ← dist_eq_norm]
      exact hvx
    have hPoint (i : I) (hi : i ∈ H) : ‖f x i - f y i‖ ≤ a :=
      (norm_le_pi_norm (head x - head y) ⟨i, hi⟩).trans hb.le
    let d := fun i => ENNReal.ofReal ‖f x i - f y i‖
    rw [← ENNReal.sum_add_tsum_compl H d]
    have hHead : ∑ i ∈ H, d i ≤ ENNReal.ofReal (ε / 4) := by
      calc
        _ ≤ ∑ _ ∈ H, ENNReal.ofReal a :=
          Finset.sum_le_sum (fun i hi => ENNReal.ofReal_le_ofReal (hPoint i hi))
        _ = ENNReal.ofReal ((H.card : ℝ) * a) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          dsimp [a]
          rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hε]
    have hOut : (∑' i : {i // i ∉ H}, d i.val) ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := by
      calc
        _ ≤ ∑' i : {i // i ∉ H}, (ENNReal.ofReal ‖f x i.val‖ + ENNReal.ofReal ‖f y i.val‖) := by
          apply ENNReal.tsum_le_tsum
          intro i
          rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
        _ ≤ _ := ENNReal.tsum_add.trans_le (add_le_add (hH x hx) (hH y hy))
    apply (add_le_add hHead hOut).trans_lt
    have hq : 0 ≤ ε / 4 := by positivity
    rw [← ENNReal.ofReal_add hq hq, ← ENNReal.ofReal_add hq (add_nonneg hq hq)]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by linarith only [hε])

/-- Pointwise exhaustion is uniform on a family that has finite
representatives for the finite and limiting evaluations simultaneously. -/
theorem tendstoUniformlyOn_of_finite_observation_representatives
    {ι X Y : Type*} [PseudoMetricSpace Y] {L : Filter ι}
    {U : Set X} {F : ι → X → Y} {G : X → Y}
    (hPoint : ∀ x ∈ U, Filter.Tendsto (fun k => F k x) L (nhds (G x)))
    (hNet : ∀ e : ℝ, 0 < e → ∃ S ⊆ U, S.Finite ∧ ∀ x ∈ U, ∃ y ∈ S,
      (∀ k, dist (F k x) (F k y) ≤ e) ∧ dist (G x) (G y) ≤ e) :
    TendstoUniformlyOn F G L U := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hq : 0 < ε / 4 := by positivity
  obtain ⟨S, hSub, hFinite, hClose⟩ := hNet (ε / 4) hq
  have hS : ∀ᶠ k in L, ∀ y ∈ S, dist (F k y) (G y) < ε / 4 := by
    apply (eventually_all_finite hFinite).mpr
    intro y hy
    exact Metric.tendsto_nhds.mp (hPoint y (hSub hy)) _ hq
  filter_upwards [hS] with k hk x hx
  obtain ⟨y, hy, hFin, hLim⟩ := hClose x hx
  rw [dist_comm]
  calc
    dist (F k x) (G x) ≤ dist (F k x) (F k y) +
        (dist (F k y) (G y) + dist (G y) (G x)) :=
      (dist_triangle (F k x) (F k y) (G x)).trans
        (add_le_add le_rfl (dist_triangle (F k y) (G y) (G x)))
    _ < ε := by
      rw [dist_comm (G y) (G x)]
      linarith only [hFin k, hLim, hk y hy, hε]

end TiltedIsing.Impl.RG.Packet3
