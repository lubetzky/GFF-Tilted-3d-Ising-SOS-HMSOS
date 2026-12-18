-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.JointCutoffRemoveMultipleSurfacesFinal
import all TiltedIsing.Impl.Ising.MultipleSurfacesCutoffTV
import Mathlib.Tactic

/-! # Multiple sheets in the outer cylinder for the flat-walls comparison -/

public section

namespace TiltedIsing.V2

open MeasureTheory
open TiltedIsing.Impl.Ising TiltedIsing.Impl.Tetris

/-- The exceptional mass of the outer tilted cylinder decays exponentially in `n²`
uniformly for compact positive slopes and all heights at most `⌈exp (b * n²)⌉`.
This is the arbitrary-height estimate in `prop:ising-multiple-surfaces`. -/
theorem isingOuterNotOneSheetProbability_le (S : Set (ℝ × ℝ))
    (hS : IsCompactPositiveSlopeSet S) (b : ℝ) (hb : 0 < b) :
    ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧
      ∀ (n Θ₁ Θ₂ : ℕ+) (B : ℕ) (β : ℝ), β₀ ≤ β →
        multipleSurfacesSlope n Θ₁ Θ₂ ∈ S →
        B ≤ ⌈Real.exp (b * ((n : ℕ) : ℝ) ^ 2)⌉₊ →
        (isingFiniteCylinderConfigGibbsLaw β n Θ₁ Θ₂ B).real
          {σ | TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ B σ ≠ 1} ≤
          C * Real.exp (-(((n : ℕ) : ℝ) ^ 2)) := by
  obtain ⟨A, _, hA⟩ := compactSlope_component_bound S hS
  obtain ⟨C, hC, hpair⟩ := pairRemoval_probability_bound
  let t := b + 1
  let D : ℝ := 3 * (8 * (A : ℝ) + 9)
  have ht : 1 ≤ t := by dsimp [t]; linarith
  refine ⟨C * D ^ 2, C + 2 * t + 1, by dsimp [D]; positivity, by linarith, ?_⟩
  intro n Θ₁ Θ₂ B β hβ hS' hB
  obtain ⟨h₁, h₂⟩ := hA n Θ₁ Θ₂ hS'
  let x : ℝ := ((n : ℕ) : ℝ) ^ 2
  have hn : 1 ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hx : 0 ≤ x := sq_nonneg _
  have hnt : ((n : ℕ) : ℝ) ≤ x := by dsimp [x]; nlinarith
  have hxt : x ≤ t * x := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) hx]
  have he : 1 + x ≤ Real.exp (t * x) := by linarith [Real.add_one_le_exp (t * x)]
  have hB' : (B : ℝ) ≤ 2 * Real.exp (t * x) := by
    have hcast : (B : ℝ) ≤ (⌈Real.exp (b * x)⌉₊ : ℝ) := Nat.cast_le.mpr hB
    have hceil := Nat.ceil_lt_add_one (Real.exp_nonneg (b * x))
    have hmono : Real.exp (b * x) ≤ Real.exp (t * x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by dsimp [t]; linarith) hx)
    linarith
  have hwind {Θ : ℕ+} (hw : (Θ : ℕ) ≤ A * (n : ℕ)) :
      ((Θ : ℕ) : ℝ) ≤ (A : ℝ) * Real.exp (t * x) := calc
    _ ≤ (A : ℝ) * ((n : ℕ) : ℝ) := by exact_mod_cast hw
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hheight : 2 * ((B : ℝ) + 2 * ((Θ₁ : ℕ) : ℝ) + 2 * ((Θ₂ : ℕ) : ℝ) + 2) + 1 ≤
      (8 * (A : ℝ) + 9) * Real.exp (t * x) := by
    nlinarith [hwind h₁, hwind h₂]
  have hbox : (pairRemovalCylinderVolume n Θ₁ Θ₂ B : ℝ) ≤
      x * (2 * ((B : ℝ) + 2 * ((Θ₁ : ℕ) : ℝ) + 2 * ((Θ₂ : ℕ) : ℝ) + 2) + 1) * 3 := by
    have h := pairRemovalCylinderVolume_le_box n Θ₁ Θ₂ B
    dsimp [x]
    rw [pow_two]
    exact_mod_cast h
  have hvol : (pairRemovalCylinderVolume n Θ₁ Θ₂ B : ℝ) ≤ D * Real.exp (2 * (t * x)) := by
    calc
      _ ≤ x * (2 * ((B : ℝ) + 2 * ((Θ₁ : ℕ) : ℝ) + 2 * ((Θ₂ : ℕ) : ℝ) + 2) + 1) * 3 := hbox
      _ ≤ Real.exp (t * x) * ((8 * (A : ℝ) + 9) * Real.exp (t * x)) * 3 := by
        gcongr
        linarith
      _ = _ := by rw [two_mul, Real.exp_add]; dsimp [D]; ring
  have harea : x ≤ (sectorArea n Θ₁ Θ₂ : ℝ) := by
    dsimp [x, sectorArea]
    push_cast
    nlinarith [show 0 ≤ (Θ₁ : ℝ) * n by positivity,
      show 0 ≤ (Θ₂ : ℝ) * n by positivity]
  have hdecay : Real.exp (-2 * (β - C) * (sectorArea n Θ₁ Θ₂ : ℝ)) ≤
      Real.exp (-(4 * (t * x) + x)) := by
    apply Real.exp_le_exp.mpr
    have hcoef : 4 * t + 1 ≤ 2 * (β - C) := by linarith
    have h₃ := mul_le_mul_of_nonneg_right hcoef hx
    have h₄ := mul_le_mul_of_nonneg_left harea (show 0 ≤ 2 * (β - C) by linarith)
    linarith
  rw [isingFiniteCylinder_notOneSheet_real_eq_multipleSurfacesTV β n Θ₁ Θ₂ B
    (multipleSurfacesKOneWeight_pos n Θ₁ Θ₂ B β), multipleSurfacesTV_eq_kge3Probability]
  calc
    _ ≤ C * (pairRemovalCylinderVolume n Θ₁ Θ₂ B : ℝ) ^ 2 *
        Real.exp (-2 * (β - C) * (sectorArea n Θ₁ Θ₂ : ℝ)) :=
      hpair n Θ₁ Θ₂ B β (by linarith)
    _ ≤ C * (D * Real.exp (2 * (t * x))) ^ 2 * Real.exp (-(4 * (t * x) + x)) := by
      gcongr
    _ = C * D ^ 2 * Real.exp (-x) := by
      have hcancel :
          Real.exp (2 * (t * x)) ^ 2 * Real.exp (-(4 * (t * x) + x)) = Real.exp (-x) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [mul_pow, ← mul_assoc C, mul_assoc (C * D ^ 2), hcancel]

/-- The outer band with the margin for literal representatives satisfies the same uniform
multiple-sheet estimate. -/
theorem flatIsingOuterNotOneSheetProbability_le (S : Set (ℝ × ℝ))
    (hS : IsCompactPositiveSlopeSet S) :
    ∃ C β₀ : ℝ, 0 < C ∧ 0 < β₀ ∧
      ∀ (n Θ₁ Θ₂ : ℕ+) (β : ℝ), β₀ ≤ β →
        multipleSurfacesSlope n Θ₁ Θ₂ ∈ S →
        let B := multipleSurfacesCutoff n + (2 * ((Θ₁ : ℕ) + (Θ₂ : ℕ)) + 2)
        (isingFiniteCylinderConfigGibbsLaw β n Θ₁ Θ₂ B).real
          {σ | TiltedIsing.Impl.Erasure.endSeparatingCount n Θ₁ Θ₂ B σ ≠ 1} ≤
          C * Real.exp (-(((n : ℕ) : ℝ) ^ 2)) := by
  obtain ⟨A, _, hA⟩ := compactSlope_component_bound S hS
  let k : ℝ := 4 * (A : ℝ) + 3
  have hk : 0 ≤ k := by dsimp [k]; positivity
  obtain ⟨C, β₀, hC, hβ₀, hbound⟩ :=
    isingOuterNotOneSheetProbability_le S hS (k + 1) (by linarith)
  refine ⟨C, β₀, hC, hβ₀, ?_⟩
  intro n Θ₁ Θ₂ β hβ hs B
  apply hbound n Θ₁ Θ₂ B β hβ hs
  obtain ⟨h₁, h₂⟩ := hA n Θ₁ Θ₂ hs
  let x : ℝ := ((n : ℕ) : ℝ) ^ 2
  have hn : 1 ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hx : ((n : ℕ) : ℝ) ≤ x := by dsimp [x]; nlinarith
  have h₁' : ((Θ₁ : ℕ) : ℝ) ≤ (A : ℝ) * ((n : ℕ) : ℝ) := by exact_mod_cast h₁
  have h₂' : ((Θ₂ : ℕ) : ℝ) ≤ (A : ℝ) * ((n : ℕ) : ℝ) := by exact_mod_cast h₂
  have hmargin : 2 * (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)) + 3 ≤ k * x := by
    calc
      _ ≤ k * ((n : ℕ) : ℝ) := by dsimp [k]; nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hx hk
  have hB : (B : ℝ) ≤ Real.exp x + k * x := by
    have hceil := Nat.ceil_lt_add_one (Real.exp_nonneg x)
    dsimp [B, multipleSurfacesCutoff]
    push_cast
    change (⌈Real.exp x⌉₊ : ℝ) + (2 * (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)) + 2) ≤ _
    linarith
  have hExp : Real.exp x + k * x ≤ Real.exp ((k + 1) * x) := by
    have hx' : 0 ≤ x := sq_nonneg _
    have he : 1 ≤ Real.exp x := Real.one_le_exp hx'
    calc
      _ ≤ Real.exp x * (1 + k * x) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr he) (mul_nonneg hk hx')]
      _ ≤ Real.exp x * Real.exp (k * x) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (k * x)]) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  exact Nat.cast_le.mp ((hB.trans hExp).trans (Nat.le_ceil _))

end TiltedIsing.V2

