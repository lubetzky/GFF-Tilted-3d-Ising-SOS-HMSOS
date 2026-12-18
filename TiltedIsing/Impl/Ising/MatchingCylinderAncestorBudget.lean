-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.MatchingCylinderContours
import Mathlib.Tactic

/-! # Uniform ancestor estimate on infinite matching cylinders

The animal estimate for §6.6.1 [`sec:ising-bubbles`] is proved on every translation
quotient, with constants preceding all lattice and height parameters.
-/

@[expose] public section
namespace TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A plaquette and all plaquettes sharing one of its edges. -/
def closedNeighbors {L : AddSubgroup Cube} (p : Plaquette L) : Finset (Plaquette L) :=
  insert p (neighborSet_finite_card_le L p).1.toFinset

/-- The closed local neighborhood has at most 19 plaquettes in every sector. -/
theorem closedNeighbors_card_le {L : AddSubgroup Cube} (p : Plaquette L) :
    (closedNeighbors p).card ≤ 19 := by
  calc
    _ ≤ ((neighborSet_finite_card_le L p).1.toFinset).card + 1 := Finset.card_insert_le _ _
    _ ≤ 18 + 1 := by
      gcongr
      rw [← Set.ncard_eq_toFinset_card _ (neighborSet_finite_card_le L p).1]
      exact (neighborSet_finite_card_le L p).2

@[simp] theorem mem_closedNeighbors {L : AddSubgroup Cube} (p q : Plaquette L) :
    q ∈ closedNeighbors p ↔ p = q ∨ (graph L).Adj p q := by
  simp [closedNeighbors, eq_comm, SimpleGraph.mem_neighborSet]

/-- Finite partial sums of incompatible contour weights, without a height cutoff. -/
theorem incompatibleWeight_sum_le {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (s : Finset (Contour L height)) (γ : Contour L height) (α : ℝ)
    (hr : 324 * Real.exp (-α) ≤ 1 / 2) :
    (∑ δ ∈ s with Incompatible γ δ, Real.exp (-α * (mass δ : ℝ))) ≤
      (38 * Real.exp (-α)) * (mass γ : ℝ) := by
  let w := fun δ : Contour L height => Real.exp (-α * (mass δ : ℝ))
  have hδ (δ : Contour L height) :
      (if Incompatible γ δ then w δ else 0) ≤
        ∑ p ∈ γ.val, ∑ q ∈ closedNeighbors p, if q ∈ δ.val then w δ else 0 := by
    by_cases hi : Incompatible γ δ
    · rw [if_pos hi]
      rcases hi with ⟨p, hp, q, hq, hnear⟩
      have hq' : q ∈ closedNeighbors p := (mem_closedNeighbors p q).2 hnear
      have hinner : w δ ≤ ∑ q' ∈ closedNeighbors p, if q' ∈ δ.val then w δ else 0 := by
        simpa only [if_pos hq] using
          (Finset.single_le_sum (f := fun q' => if q' ∈ δ.val then w δ else 0)
            (fun _ _ => by split_ifs <;> positivity) hq')
      exact hinner.trans (Finset.single_le_sum
        (f := fun p => ∑ q ∈ closedNeighbors p, if q ∈ δ.val then w δ else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) hp)
    · rw [if_neg hi]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs <;> positivity
  calc
    _ = ∑ δ ∈ s, if Incompatible γ δ then w δ else 0 := by
      simp [w, Finset.sum_filter]
    _ ≤ ∑ δ ∈ s, ∑ p ∈ γ.val, ∑ q ∈ closedNeighbors p,
        if q ∈ δ.val then w δ else 0 := Finset.sum_le_sum fun δ _ => hδ δ
    _ = ∑ p ∈ γ.val, ∑ q ∈ closedNeighbors p, ∑ δ ∈ s,
        if q ∈ δ.val then w δ else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ γ.val, ∑ _q ∈ closedNeighbors p, 2 * Real.exp (-α) := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro q hq
      simpa [w, Finset.sum_filter] using rootWeight_sum_le s q α hr
    _ ≤ ∑ _p ∈ γ.val, (19 : ℝ) * (2 * Real.exp (-α)) := by
      apply Finset.sum_le_sum
      intro p hp
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast closedNeighbors_card_le p
    _ = _ := by simp [mass]; ring

/-- Absorbing the mass factor into one unit of exponential decay. -/
theorem activity_mass_le {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (β : ℝ) (δ : Contour L height) :
    activity β δ * Real.exp (β / 8 * (mass δ : ℝ)) * (mass δ : ℝ) ≤
      Real.exp (-(7 * β / 8 - 1) * (mass δ : ℝ)) := by
  have hm : (mass δ : ℝ) ≤ Real.exp (mass δ : ℝ) := by
    linarith [Real.add_one_le_exp (mass δ : ℝ)]
  calc
    _ ≤ activity β δ * Real.exp (β / 8 * (mass δ : ℝ)) *
        Real.exp (mass δ : ℝ) := mul_le_mul_of_nonneg_left hm (by unfold activity; positivity)
    _ = _ := by
      unfold activity
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

/-- Uniform infinite-cylinder ancestor budget, valid even on the larger family
of all zero-end contours without interface restrictions (§6.6.1 [`sec:ising-bubbles`]).
The real series is controlled through all its finite partial sums. -/
theorem ancestorBudget_allLattices :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ κβ : ℝ, 0 ≤ κβ ∧ κβ < 1 / 2 ∧
        ∀ (L : AddSubgroup Cube) (height : CubeClass L → ℝ) (γ : Contour L height),
          Summable (fun δ : {δ : Contour L height // Incompatible γ δ} =>
            activity β δ.val * Real.exp (β / 8 * (mass δ.val : ℝ)) * (mass δ.val : ℝ)) ∧
          (∑' δ : {δ : Contour L height // Incompatible γ δ},
            activity β δ.val * Real.exp (β / 8 * (mass δ.val : ℝ)) * (mass δ.val : ℝ)) ≤
            κβ * (mass γ : ℝ) := by
  refine ⟨1000, by norm_num, ?_⟩
  intro β hβ
  let α := 7 * β / 8 - 1
  have hα : 874 ≤ α := by dsimp [α]; linarith
  have he : 875 ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
  have hsmall : Real.exp (-α) ≤ 1 / 875 := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) he
  have hr : 324 * Real.exp (-α) ≤ 1 / 2 := by linarith
  refine ⟨38 * Real.exp (-α), by positivity, by linarith, ?_⟩
  intro L height γ
  let f := fun δ : {δ : Contour L height // Incompatible γ δ} =>
    activity β δ.val * Real.exp (β / 8 * (mass δ.val : ℝ)) * (mass δ.val : ℝ)
  have hf : 0 ≤ f := fun δ => by dsimp [f, activity]; positivity
  have hsum (s : Finset {δ : Contour L height // Incompatible γ δ}) :
      ∑ δ ∈ s, f δ ≤ (38 * Real.exp (-α)) * (mass γ : ℝ) := by
    let t := s.image Subtype.val
    have ht : t.filter (Incompatible γ) = t := by
      apply Finset.filter_eq_self.mpr
      intro δ hδ
      rcases Finset.mem_image.mp hδ with ⟨δ, _, rfl⟩
      exact δ.property
    calc
      _ ≤ ∑ δ ∈ s, Real.exp (-α * (mass δ.val : ℝ)) := by
        apply Finset.sum_le_sum
        intro δ hδ
        exact activity_mass_le β δ.val
      _ = ∑ δ ∈ t, Real.exp (-α * (mass δ : ℝ)) := by
        rw [Finset.sum_image]
        exact fun _ _ _ _ h => Subtype.ext h
      _ = ∑ δ ∈ t with Incompatible γ δ, Real.exp (-α * (mass δ : ℝ)) := by rw [ht]
      _ ≤ _ := incompatibleWeight_sum_le t γ α hr
  exact ⟨summable_of_sum_le hf hsum, Real.tsum_le_of_sum_le hf hsum⟩

end
end TiltedIsing.Impl.Ising.MatchingCylinder
end
