-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgTorusShape

/-! # Bounded shape for the physical periods

Definition 4.3 [`def:rg-admissible`]. Constants are chosen from the compact
slope range before the positive integer periods.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge
noncomputable section

/-- The Frobenius norm is bounded by the entrywise absolute sum. -/
theorem rgMatrixFrobenius_le_abs_sum (a b c d : ℝ) :
    rgMatrixFrobenius a b c d ≤ |a|+|b|+|c|+|d| := by
  unfold rgMatrixFrobenius
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  nlinarith [sq_abs a,sq_abs b,sq_abs c,sq_abs d,
    mul_nonneg (abs_nonneg a) (abs_nonneg b),
    mul_nonneg (abs_nonneg a) (abs_nonneg c),
    mul_nonneg (abs_nonneg a) (abs_nonneg d),
    mul_nonneg (abs_nonneg b) (abs_nonneg c),
    mul_nonneg (abs_nonneg b) (abs_nonneg d),
    mul_nonneg (abs_nonneg c) (abs_nonneg d)]

/-- An explicit uniform shape bound in the physical slope coordinates. -/
theorem hmsosRgTorusShape_norm_le (n Θ₁ Θ₂ : ℕ+) (C : ℝ)
    (h₁ : ((Θ₁ : ℕ) : ℝ)/(n : ℕ) ≤ C)
    (h₂ : ((Θ₂ : ℕ) : ℝ)/(n : ℕ) ≤ C) :
    rgTorusShapeNorm (hmsosRgTorusShape n Θ₁ Θ₂) ≤ 6+4*C := by
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have ht₁ : (0 : ℝ) < (Θ₁ : ℕ) := by exact_mod_cast Θ₁.pos
  have ht₂ : (0 : ℝ) < (Θ₂ : ℕ) := by exact_mod_cast Θ₂.pos
  let N : ℝ := (n : ℕ)
  let X : ℝ := (Θ₁ : ℕ)
  let Y : ℝ := (Θ₂ : ℕ)
  have hsum : 0 < N+X+Y := by dsimp [N,X,Y]; positivity
  have he₁ : N*((N+Y)/(N*(N+X+Y))) = (N+Y)/(N+X+Y) := by
    dsimp [N]; field_simp
  have he₂ : N*(-Y/(N*(N+X+Y))) = -(Y/(N+X+Y)) := by
    dsimp [N]; field_simp
  have he₃ : N*(-X/(N*(N+X+Y))) = -(X/(N+X+Y)) := by
    dsimp [N]; field_simp
  have he₄ : N*((N+X)/(N*(N+X+Y))) = (N+X)/(N+X+Y) := by
    dsimp [N]; field_simp
  have hi₁ : (N+Y)/(N+X+Y) ≤ 1 := (div_le_one hsum).mpr (by dsimp [N,X,Y]; linarith)
  have hi₂ : Y/(N+X+Y) ≤ 1 := (div_le_one hsum).mpr (by dsimp [N,X,Y]; linarith)
  have hi₃ : X/(N+X+Y) ≤ 1 := (div_le_one hsum).mpr (by dsimp [N,X,Y]; linarith)
  have hi₄ : (N+X)/(N+X+Y) ≤ 1 := (div_le_one hsum).mpr (by dsimp [N,X,Y]; linarith)
  dsimp only [rgTorusShapeNorm,hmsosRgTorusShape,hmsosRgPeriodBasis]
  push_cast
  change rgMatrixFrobenius ((N+X)/N) (Y/N) (X/N) ((N+Y)/N) +
    rgMatrixFrobenius (N*((N+Y)/(N*(N+X+Y)))) (N*(-Y/(N*(N+X+Y))))
      (N*(-X/(N*(N+X+Y)))) (N*((N+X)/(N*(N+X+Y)))) ≤ _
  rw [he₁,he₂,he₃,he₄]
  have hb := add_le_add (rgMatrixFrobenius_le_abs_sum ((N+X)/N) (Y/N) (X/N) ((N+Y)/N))
    (rgMatrixFrobenius_le_abs_sum ((N+Y)/(N+X+Y)) (-(Y/(N+X+Y)))
      (-(X/(N+X+Y))) ((N+X)/(N+X+Y)))
  simp only [abs_neg] at hb
  have hN : 0 < N := hn
  have hX : 0 < X := ht₁
  have hY : 0 < Y := ht₂
  simp only [abs_of_nonneg (by positivity : 0 ≤ (N+X)/N),
    abs_of_nonneg (by positivity : 0 ≤ Y/N),abs_of_nonneg (by positivity : 0 ≤ X/N),
    abs_of_nonneg (by positivity : 0 ≤ (N+Y)/N),
    abs_of_nonneg (by positivity : 0 ≤ (N+Y)/(N+X+Y)),
    abs_of_nonneg (by positivity : 0 ≤ Y/(N+X+Y)),
    abs_of_nonneg (by positivity : 0 ≤ X/(N+X+Y)),
    abs_of_nonneg (by positivity : 0 ≤ (N+X)/(N+X+Y))] at hb
  have ha : (N+X)/N = 1+X/N := by rw [add_div,div_self (ne_of_gt hN)]
  have hd : (N+Y)/N = 1+Y/N := by rw [add_div,div_self (ne_of_gt hN)]
  rw [ha,hd] at hb ⊢
  linarith

/-- Uniform bounded shape, with the constant scoped before all periods. -/
theorem hmsosRgTorusShape_bounded (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n Θ₁ Θ₂ : ℕ+,
      (((Θ₁ : ℕ) : ℝ)/(n : ℕ),((Θ₂ : ℕ) : ℝ)/(n : ℕ)) ∈ K →
      rgTorusShapeNorm (hmsosRgTorusShape n Θ₁ Θ₂) ≤ C := by
  obtain ⟨c,C,hc,hc₁,hC,hbound⟩ := compactPositiveSlopes_bounds K hK
  refine ⟨6+4*C,by positivity,?_⟩
  intro n Θ₁ Θ₂ hs
  exact hmsosRgTorusShape_norm_le n Θ₁ Θ₂ C (hbound _ hs).2.1 (hbound _ hs).2.2

end
end TiltedIsing.Impl.RG
