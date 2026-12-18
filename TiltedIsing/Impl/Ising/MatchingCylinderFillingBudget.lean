-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.MatchingSectorContours
public import TiltedIsing.Impl.Ising.MatchingCylinderFillingRoots
public import TiltedIsing.Impl.Ising.AnimalSeriesSum
import Mathlib.Tactic

/-! # Fixed-cube contour budget from filling geometry

§6.6.1 [`sec:ising-bubbles`]. This module isolates the filling
geometry as an explicit geometric hypothesis, rather than assuming a
contour count or the desired activity estimate.
-/

@[expose] public section
namespace TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Finite partial-sum version of the filling budget, conditional only on
linear-distance filling-root geometry (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem fillingWeight_sum_le_of_geometry {L : AddSubgroup Cube} {height : CubeClass L → ℝ}
    (K : ℕ) (hgeometry : HasFillingRootGeometry (L := L) (height := height) K)
    (s : Finset (Contour L height)) (v : CubeClass L) (β : ℝ) (hβ : 1000 ≤ β) :
    (∑ γ ∈ s with filling γ v = true,
      activity β γ * Real.exp (β / 8 * (mass γ : ℝ)) * (mass γ : ℝ)) ≤
      (6 * (2 * (K : ℝ) + 1) ^ 3) * Real.exp (-β / 2) := by
  let t := s.filter fun γ => filling γ v = true
  let D : ℝ := 3 * (2 * (K : ℝ) + 1) ^ 3
  let α : ℝ := 7 * β / 8 - 4
  have hα : 871 ≤ α := by dsimp [α]; linarith
  have he : 872 ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
  have hsmall : Real.exp (-α) ≤ 1 / 872 := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) he
  have hr : 324 * Real.exp (-α) ≤ 1 / 2 := by linarith
  have hslice (m : ℕ) :
      (∑ γ ∈ t with mass γ = m,
        activity β γ * Real.exp (β / 8 * (mass γ : ℝ)) * (mass γ : ℝ)) ≤
      D * ((324 : ℝ) ^ (m - 1) * Real.exp (-α * (m : ℝ))) := by
    have hc : ((t.filter fun γ => mass γ = m).card : ℝ) ≤
        D * (m : ℝ) ^ 3 * (324 : ℝ) ^ (m - 1) := by
      have hn := fillingRootCount_of_geometry K hgeometry s v m
      have hp : (18 : ℝ) ^ (2 * (m - 1)) = (324 : ℝ) ^ (m - 1) := by
        rw [show (324 : ℝ) = 18 ^ 2 by norm_num, ← pow_mul]
      have hn' : ((s.filter fun γ => filling γ v = true ∧ mass γ = m).card : ℝ) ≤
          (3 : ℝ) * (2 * (K : ℝ) + 1) ^ 3 * (m : ℝ) ^ 3 *
            (18 : ℝ) ^ (2 * (m - 1)) := by exact_mod_cast hn
      simpa only [t, Finset.filter_filter, hp, D] using hn'
    have hmexp : (m : ℝ) ^ 3 ≤ Real.exp (3 * (m : ℝ)) := by
      have h : (m : ℝ) ≤ Real.exp (m : ℝ) := by
        linarith [Real.add_one_le_exp (m : ℝ)]
      calc
        _ ≤ (Real.exp (m : ℝ)) ^ 3 := by gcongr
        _ = _ := by rw [← Real.exp_nat_mul]; norm_num
    have hpoly : (m : ℝ) ^ 3 * Real.exp (-(7 * β / 8 - 1) * (m : ℝ)) ≤
        Real.exp (-α * (m : ℝ)) := by
      calc
        _ ≤ Real.exp (3 * (m : ℝ)) *
            Real.exp (-(7 * β / 8 - 1) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hmexp (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [α]; ring
    calc
      _ ≤ ∑ γ ∈ t with mass γ = m, Real.exp (-(7 * β / 8 - 1) * (m : ℝ)) := by
        apply Finset.sum_le_sum
        intro γ hγ
        have hm := (Finset.mem_filter.mp hγ).2
        simpa only [hm] using activity_mass_le β γ
      _ = ((t.filter fun γ => mass γ = m).card : ℝ) *
          Real.exp (-(7 * β / 8 - 1) * (m : ℝ)) := by simp
      _ ≤ (D * (m : ℝ) ^ 3 * (324 : ℝ) ^ (m - 1)) *
          Real.exp (-(7 * β / 8 - 1) * (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)
      _ = (D * (324 : ℝ) ^ (m - 1)) *
          ((m : ℝ) ^ 3 * Real.exp (-(7 * β / 8 - 1) * (m : ℝ))) := by ring
      _ ≤ (D * (324 : ℝ) ^ (m - 1)) * Real.exp (-α * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hpoly (by dsimp [D]; positivity)
      _ = _ := by ring
  have hsum := finiteMassWeight_sum_le t mass
    (fun γ => activity β γ * Real.exp (β / 8 * (mass γ : ℝ)) * (mass γ : ℝ))
    (fun γ _ => mass_pos γ) D (by dsimp [D]; positivity) α hr hslice
  calc
    _ ≤ D * (2 * Real.exp (-α)) := hsum
    _ ≤ D * (2 * Real.exp (-β / 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [D]; positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      dsimp [α]
      linarith
    _ = _ := by dsimp [D]; ring

/-- The infinite real filling series is genuinely summable, with a uniform
bound; the hypothesis is the linear-distance geometric statement only. -/
theorem fillingBudget_of_fillingRootGeometry {L : AddSubgroup Cube}
    {height : CubeClass L → ℝ} (K : ℕ)
    (hgeometry : HasFillingRootGeometry (L := L) (height := height) K)
    (v : CubeClass L) (β : ℝ) (hβ : 1000 ≤ β) :
    Summable (fun γ : {γ : Contour L height // filling γ v = true} =>
      activity β γ.val * Real.exp (β / 8 * (mass γ.val : ℝ)) * (mass γ.val : ℝ)) ∧
    (∑' γ : {γ : Contour L height // filling γ v = true},
      activity β γ.val * Real.exp (β / 8 * (mass γ.val : ℝ)) * (mass γ.val : ℝ)) ≤
      (6 * (2 * (K : ℝ) + 1) ^ 3) * Real.exp (-β / 2) := by
  let f := fun γ : {γ : Contour L height // filling γ v = true} =>
    activity β γ.val * Real.exp (β / 8 * (mass γ.val : ℝ)) * (mass γ.val : ℝ)
  have hf : 0 ≤ f := fun γ => by dsimp [f, activity]; positivity
  have hs (s : Finset {γ : Contour L height // filling γ v = true}) :
      ∑ γ ∈ s, f γ ≤ (6 * (2 * (K : ℝ) + 1) ^ 3) * Real.exp (-β / 2) := by
    let t := s.image Subtype.val
    have ht : t.filter (fun γ => filling γ v = true) = t := by
      apply Finset.filter_eq_self.mpr
      intro γ hγ
      obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hγ
      exact γ.property
    have heq : ∑ γ ∈ s, f γ = ∑ γ ∈ t,
        activity β γ * Real.exp (β / 8 * (mass γ : ℝ)) * (mass γ : ℝ) := by
      rw [Finset.sum_image]
      exact fun _ _ _ _ h => Subtype.ext h
    rw [heq, ← ht]
    exact fillingWeight_sum_le_of_geometry K hgeometry t v β hβ
  exact ⟨summable_of_sum_le hf hs, Real.tsum_le_of_sum_le hf hs⟩

end
end TiltedIsing.Impl.Ising.MatchingCylinder
end
