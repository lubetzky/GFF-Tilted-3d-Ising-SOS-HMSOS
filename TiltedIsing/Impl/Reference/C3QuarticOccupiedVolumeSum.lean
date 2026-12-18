-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedVolumeCarrier
import Mathlib.Tactic

/-! # Passage from finite-carrier occupied sums to all labelled plane rows -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

/-- A degree cutoff tending to infinity retains each fixed occupied word
in the volume limit. The joint bound counts all degrees and labels before
passing the limit through the sum. -/
theorem packet7C3OccupiedVertex_volumeSum_tendsto_of_geometric
    {n : ℕ} (D : ℝ → ℕ) (hD : Tendsto D atTop atTop)
    (a u C : ℝ) (ha : 0 ≤ a) (hu : 0 ≤ u) (hC : 0 ≤ C) (ha₁ : 4*a < 1) (hu₁ : u < 1)
    (F : ℝ → (Fin n → Packet7C3UnboundedOccupiedVertex) → ℂ)
    (hEach : ∀ x, Tendsto (fun L => F L x) atTop (𝓝 (limUnder atTop fun L => F L x)))
    (hDom : ∀ᶠ L in atTop, ∀ x, ‖F L x‖ ≤ C * ∏ i, a^(x i).1.val * u^(x i).2.2) :
    Tendsto (fun L => ∑' x : Fin n → Packet7C3OccupiedVertex (D L),
      F L (fun i => (packet7C3OccupiedVertex_equivRestricted (D L) (x i)).val)) atTop
      (𝓝 (∑' x : Fin n → Packet7C3UnboundedOccupiedVertex, limUnder atTop fun L => F L x)) := by
  classical
  let S (L : ℝ) (x : Fin n → Packet7C3UnboundedOccupiedVertex) :=
    if ∀ i, (x i).1.val ≤ D L then F L x else 0
  have hFilter (x : Fin n → Packet7C3UnboundedOccupiedVertex) :
      ∀ᶠ L in atTop, ∀ i, (x i).1.val ≤ D L :=
    Filter.eventually_all.mpr fun i => hD.eventually (eventually_ge_atTop (x i).1.val)
  have hLimit (x : Fin n → Packet7C3UnboundedOccupiedVertex) :
      Tendsto (fun L => S L x) atTop (𝓝 (limUnder atTop fun L => F L x)) :=
    (hEach x).congr' ((hFilter x).mono fun L h => (ite_eq_left h).symm)
  have hBound : ∀ᶠ L in atTop, ∀ x, ‖S L x‖ ≤ C * ∏ i, a^(x i).1.val * u^(x i).2.2 := by
    filter_upwards [hDom] with L hL
    intro x
    by_cases hx : ∀ i, (x i).1.val ≤ D L
    · simpa only [S, ite_eq_left hx] using hL x
    · simp only [S, ite_eq_right hx, norm_zero]
      positivity
  refine (packet7C3OccupiedVertex_tuple_tsum_tendsto_of_geometric a u C ha hu hC ha₁ hu₁ S _
    hLimit hBound).congr' (Eventually.of_forall fun L => ?_)
  let E := packet7C3OccupiedVertex_equivRestricted (D L)
  change (∑' x : Fin n → Packet7C3UnboundedOccupiedVertex, S L x) =
    ∑' x : Fin n → Packet7C3OccupiedVertex (D L), F L (fun i => (E (x i)).val)
  refine Eq.trans (tsum_congr fun x => ?_)
    (packet7C3OccupiedVertex_tuple_tsum_eq (D L) n
      (fun x => F L (fun i => (E (x i)).val))).symm
  by_cases hx : ∀ i, (x i).1.val ≤ D L
  · simp only [S, ite_eq_left hx, dite_eq_left hx]
    congr 1
    funext i
    exact (congrArg Subtype.val (E.apply_symm_apply ⟨x i,hx i⟩)).symm
  · simp only [S, ite_eq_right hx, dite_eq_right hx]

/-- Coupling factors restore the geometric reserves spent on the degree
and position-moment bounds, vertex by vertex. -/
theorem packet7C3OccupiedWeightedProduct_le_of_moments
    {n : ℕ} (x : Fin n → Packet7C3UnboundedOccupiedVertex) (t : ℂ)
    (A γ B : ℝ) (hA : 0 < A) (hγ : 0 < γ) (hB : 0 ≤ B)
    (m : Fin n → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hBound : ∀ i, m i ≤ B / ((8*A)^(x i).1.val * γ^((x i).2.2+1))) :
    ‖∏ i, t^((x i).2.2+1)‖ * (A^(∑ i, (x i).1.val) * ∏ i, m i) ≤
      (B * (‖t‖/γ))^n * ∏ i, (1/8 : ℝ)^(x i).1.val * (‖t‖/γ)^(x i).2.2 := by
  have hFactor : (B * (‖t‖/γ))^n = ∏ _ : Fin n, B * (‖t‖/γ) := by simp
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib, hFactor, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity [hm i]) fun i _ => ?_
  rw [norm_pow]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hBound i) (by positivity))
      (by positivity)).trans_eq ?_
  have hEight : (8 : ℝ) ≠ 0 := by norm_num
  rw [mul_pow, div_pow, one_pow, div_pow, pow_succ ‖t‖, pow_succ γ]
  field_simp [pow_ne_zero _ hEight, pow_ne_zero _ hA.ne', pow_ne_zero _ hγ.ne', hγ.ne']
  <;> ring

end TiltedIsing.Impl.Reference
