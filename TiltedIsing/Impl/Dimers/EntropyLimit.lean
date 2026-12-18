-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.SquareEntropyInfimum
public import Mathlib.Analysis.Subadditive
import Mathlib.Tactic

/-!
# Two-dimensional subadditivity and specific entropy

A rectangle entropy is subadditive in each side and bounded by a constant times its
area. Tiling by fixed squares and retaining the two residual strips proves the square
limit in the proof of Lemma 5.3 [`lem:entropy-patch`], without a convergence rate assumption.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open Filter Set
open scoped Topology

/-- A tiling estimate retaining the corner and both boundary strips. -/
theorem rectangleSubadditive_tile (H : ℕ → ℕ → ℝ)
    (h₁ : ∀ b, Subadditive (fun a => H a b))
    (h₂ : ∀ a, Subadditive (H a)) (q n r : ℕ) :
    H (q*n+r) (q*n+r) ≤ (q : ℝ)^2 * H n n +
      q * H n r + q * H r n + H r r := by
  have h := (h₁ (q*n+r)).apply_mul_add_le q n r
  have hn := (h₂ n).apply_mul_add_le q n r
  have hr := (h₂ r).apply_mul_add_le q n r
  calc
    _ ≤ q * H n (q*n+r) + H r (q*n+r) := h
    _ ≤ q * (q * H n n + H n r) + (q * H r n + H r r) :=
      add_le_add (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)) hr
    _ = _ := by ring

/-- Explicit residual-strip bound for the normalized square entropy. -/
theorem rectangleSubadditive_normalized_le (H : ℕ → ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h₁ : ∀ b, Subadditive (fun a => H a b))
    (h₂ : ∀ a, Subadditive (H a))
    (hpos : ∀ a b, 0 ≤ H a b) (hbound : ∀ a b, H a b ≤ C * a * b)
    (n N : ℕ) (hn : 0 < n) (hN : 0 < N) :
    H N N / (N : ℝ)^2 ≤ H n n / (n : ℝ)^2 +
      (2*C*n) / N + (C*n^2) / (N : ℝ)^2 := by
  let q := N / n
  let r := N % n
  have he : q*n+r = N := by simpa [q, r, Nat.mul_comm] using Nat.div_add_mod N n
  have hqn : q*n ≤ N := Nat.div_mul_le_self N n
  have hr : r ≤ n := (Nat.mod_lt N hn).le
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hqn' : (q : ℝ) * n ≤ N := by exact_mod_cast hqn
  have hr' : (r : ℝ) ≤ n := by exact_mod_cast hr
  have hq : (q : ℝ)^2 ≤ (N : ℝ)^2 / (n : ℝ)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hn')).mpr
    calc
      (q : ℝ)^2 * (n : ℝ)^2 = ((q : ℝ)*n)^2 := by ring
      _ ≤ (N : ℝ)^2 := by gcongr
  have hb₁ : (q : ℝ) * H n r ≤ C * N * n := by
    calc
      _ ≤ q * (C*n*r) := mul_le_mul_of_nonneg_left (hbound n r) (Nat.cast_nonneg _)
      _ = C * (q*n) * r := by ring
      _ ≤ C * N * n := by gcongr
  have hb₂ : (q : ℝ) * H r n ≤ C * N * n := by
    calc
      _ ≤ q * (C*r*n) := mul_le_mul_of_nonneg_left (hbound r n) (Nat.cast_nonneg _)
      _ = C * (q*n) * r := by ring
      _ ≤ C * N * n := by gcongr
  have hb₃ : H r r ≤ C * (n : ℝ)^2 := by
    calc
      _ ≤ C*r*r := hbound r r
      _ ≤ C*n*n := by gcongr
      _ = _ := by ring
  have ht := rectangleSubadditive_tile H h₁ h₂ q n r
  rw [he] at ht
  have ht' : H N N ≤ ((N : ℝ)^2 / (n : ℝ)^2) * H n n +
      2*C*N*n + C*n^2 := by
    have hm := mul_le_mul_of_nonneg_right hq (hpos n n)
    linarith
  apply (div_le_iff₀ (sq_pos_of_pos hN')).mpr
  calc
    _ ≤ _ := ht'
    _ = _ := by field_simp <;> ring

/-- Two-dimensional Fekete lemma for a nonnegative rectangle function bounded by area.
The limit is the infimum of normalized square values, and every square dominates it. -/
theorem rectangleSubadditive_square_limit (H : ℕ → ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h₁ : ∀ b, Subadditive (fun a => H a b))
    (h₂ : ∀ a, Subadditive (H a))
    (hpos : ∀ a b, 0 ≤ H a b) (hbound : ∀ a b, H a b ≤ C*a*b) :
    Tendsto (fun N : ℕ => H N N / (N : ℝ)^2) atTop (𝓝 (squareEntropyInfimum H)) ∧
      ∀ n : ℕ, 0 < n → squareEntropyInfimum H * (n : ℝ)^2 ≤ H n n := by
  have hB : BddBelow ((fun n : ℕ => H n n / (n : ℝ)^2) '' Ici 1) :=
    ⟨0, by rintro _ ⟨n, _, rfl⟩; exact div_nonneg (hpos n n) (sq_nonneg _)⟩
  have hne : (((fun n : ℕ => H n n / (n : ℝ)^2) '' Ici 1) : Set ℝ).Nonempty :=
    ⟨_, ⟨1, by simp, rfl⟩⟩
  have hle (n : ℕ) (hn : 0 < n) : squareEntropyInfimum H ≤ H n n / (n : ℝ)^2 :=
    csInf_le hB ⟨n, hn, rfl⟩
  refine ⟨tendsto_order.mpr ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with N hN
    exact ha.trans_le (hle N hN)
  · intro b hb
    obtain ⟨_, ⟨n, hn, rfl⟩, hnb⟩ := exists_lt_of_csInf_lt hne hb
    have hn' : 0 < n := hn
    have hlim : Tendsto (fun N : ℕ => H n n / (n : ℝ)^2 +
        (2*C*n) / N + (C*n^2) / (N : ℝ)^2) atTop (𝓝 (H n n / (n : ℝ)^2)) := by
      have hi : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [div_eq_mul_inv, inv_pow, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] using
        (tendsto_const_nhds.add (hi.const_mul (2*C*n))).add
          ((hi.pow 2).const_mul (C*n^2))
    filter_upwards [hlim.eventually (gt_mem_nhds hnb), eventually_gt_atTop 0] with N hNb hN
    exact (rectangleSubadditive_normalized_le H C hC h₁ h₂ hpos hbound n N hn' hN).trans_lt hNb
  · intro n hn
    exact (le_div_iff₀ (sq_pos_of_pos (by exact_mod_cast hn : (0 : ℝ) < n))).mp (hle n hn)

end TiltedIsing.Impl.Dimers

end
