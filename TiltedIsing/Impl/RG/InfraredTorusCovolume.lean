-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusDistance
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! # Normalized counting mass from direct-period separation

See the proof of Corollary 5.35 [`cor:infrared-torus`]. A small integer square injects into the actual quotient.
This proves the normalization bound without assuming a density of modes
or an index–determinant identity.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- Direct periods of length at least `b*n` force at least `(b*n/2)^2`
fundamental lattice cells. The constant is independent of lattice shape.
-/
theorem infraredTorus_card_lower_of_separation
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (b n : ℝ) (hb : 0 < b) (hn : 0 < n)
    (hsep : ∀ γ : Γ, γ.val ≠ 0 → b * n ≤ momentumNorm (γ.val.1, γ.val.2)) :
    (b * n / 2) ^ 2 ≤ Fintype.card ((ℤ × ℤ) ⧸ Γ) := by
  let N := ⌊b * n / 2⌋₊ + 1
  let lift : Fin N × Fin N → ℤ × ℤ := fun x => (x.1.val, x.2.val)
  let q : Fin N × Fin N → (ℤ × ℤ) ⧸ Γ := fun x => (lift x : (ℤ × ℤ) ⧸ Γ)
  have hi : Function.Injective q := by
    intro x y hxy
    have hm : lift x - lift y ∈ Γ := QuotientAddGroup.eq_iff_sub_mem.mp hxy
    by_contra hne
    have hd : lift x - lift y ≠ 0 := by
      intro h
      have he := sub_eq_zero.mp h
      apply hne
      apply Prod.ext
      · apply Fin.ext
        have h₁ := congrArg Prod.fst he
        change (x.1.val : ℤ) = (y.1.val : ℤ) at h₁
        exact_mod_cast h₁
      · apply Fin.ext
        have h₂ := congrArg Prod.snd he
        change (x.2.val : ℤ) = (y.2.val : ℤ) at h₂
        exact_mod_cast h₂
    have hlow := hsep ⟨lift x - lift y, hm⟩ hd
    have hfloor : (⌊b * n / 2⌋₊ : ℝ) ≤ b * n / 2 := Nat.floor_le (by positivity)
    have hcoord (i : Fin N) : (i.val : ℝ) ≤ b * n / 2 := by
      have hnat : i.val ≤ ⌊b * n / 2⌋₊ := by have := i.isLt; dsimp [N] at this; omega
      exact (Nat.cast_le.mpr hnat).trans hfloor
    have hx₁ := hcoord x.1
    have hx₂ := hcoord x.2
    have hy₁ := hcoord y.1
    have hy₂ := hcoord y.2
    have ha : |(x.1.val : ℝ) - y.1.val| ≤ b * n / 2 := by
      apply abs_le.mpr
      constructor <;> linarith [(Nat.cast_nonneg x.1.val : (0 : ℝ) ≤ x.1.val), (Nat.cast_nonneg y.1.val : (0 : ℝ) ≤ y.1.val)]
    have hc : |(x.2.val : ℝ) - y.2.val| ≤ b * n / 2 := by
      apply abs_le.mpr
      constructor <;> linarith [(Nat.cast_nonneg x.2.val : (0 : ℝ) ≤ x.2.val), (Nat.cast_nonneg y.2.val : (0 : ℝ) ≤ y.2.val)]
    have ha₂ := sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ b * n / 2) |>.mpr ha
    have hc₂ := sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ b * n / 2) |>.mpr hc
    rw [sq_abs] at ha₂ hc₂
    have hs : momentumNorm (((lift x - lift y).1 : ℝ), ((lift x - lift y).2 : ℝ)) < b * n := by
      unfold momentumNorm
      apply (Real.sqrt_lt' (by positivity)).mpr
      dsimp [lift]
      push_cast
      nlinarith [sq_pos_of_pos (mul_pos hb hn)]
    exact (not_lt_of_ge hlow) hs
  have hcard := Fintype.card_le_of_injective q hi
  have hc : (N : ℝ) ^ 2 ≤ Fintype.card ((ℤ × ℤ) ⧸ Γ) := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, ← pow_two] using
      (Nat.cast_le (α := ℝ)).mpr hcard
  have hN : b * n / 2 ≤ (N : ℝ) := by
    simpa only [N, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (b * n / 2)).le
  exact (pow_le_pow_left₀ (by positivity) hN 2).trans hc

/-- The actual normalized counting mass is at most `4/(b² n²)`,
with no normalization premise added to the torus covariance. -/
theorem infraredTorus_normalization_of_separation
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (b n : ℝ) (hb : 0 < b) (hn : 0 < n)
    (hsep : ∀ γ : Γ, γ.val ≠ 0 → b * n ≤ momentumNorm (γ.val.1, γ.val.2)) :
    (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ)⁻¹ * n ^ 2 ≤ 4 / b ^ 2 := by
  have hcard : (0 : ℝ) < Fintype.card ((ℤ × ℤ) ⧸ Γ) := Nat.cast_pos.mpr Fintype.card_pos
  have hh := infraredTorus_card_lower_of_separation Γ b n hb hn hsep
  apply (le_div_iff₀ (sq_pos_of_pos hb)).mpr
  rw [inv_mul_eq_div]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hcard).mpr
  nlinarith

end TiltedIsing.Impl.RG
