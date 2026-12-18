-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceReferenceCube
public import TiltedIsing.Frozen.Defs.TiltedConfigs

/-! # The occupied locus of a tilted periodic configuration

Definition 1.1 [`def:3dIsing`] (the tilted sector `𝒞_{n,Θ,M}`): a configuration of
the tilted sector is `true` in the bottom slab and `false` in the top slab.  Hence every diagonal
fibre `{x + k(1,1,1)}` contains occupied cubes (`k` very negative) and is bounded above (`k` very
positive), so the reference cube over every site is well defined (`referenceCube_occupied`) and
`referenceCube_add_period` applies at every site.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris

theorem referenceOccupiedParams_nonempty_of_tilted {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {σ : Cube → Bool}
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (x : ℤ × ℤ) :
    (referenceOccupiedParams σ x).Nonempty := by
  have hN : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have ha : (0 : ℝ) ≤ ((Θ₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ ((Θ₂ : ℕ) : ℝ) := Nat.cast_nonneg _
  set N : ℝ := ((n : ℕ) : ℝ)
  set a : ℝ := ((Θ₁ : ℕ) : ℝ)
  set b : ℝ := ((Θ₂ : ℕ) : ℝ)
  have hA : 0 < N + a + b := by linarith
  set C : ℝ := N / 2 + a * ((x.1 : ℝ) + 1 / 2) + b * ((x.2 : ℝ) + 1 / 2) + (M : ℝ) * N with hC
  obtain ⟨k, hk⟩ := exists_int_lt (-C / (N + a + b))
  have hk' : (k : ℝ) * (N + a + b) < -C := (lt_div_iff₀ hA).mp hk
  refine ⟨k, ?_⟩
  have hslab : TiltedIsing.InBottomSlab n Θ₁ Θ₂ M (diagonalFibrePoint x k) := by
    unfold TiltedIsing.InBottomSlab diagonalFibrePoint
    simp only [Int.cast_add]
    have h2 : (a * ((x.1 : ℝ) + k + 1 / 2) + b * ((x.2 : ℝ) + k + 1 / 2)) / N <
        -(M : ℝ) - ((k : ℝ) + 1 / 2) := by
      rw [div_lt_iff₀ hN]
      nlinarith [hk', hC]
    linarith
  exact hσ.2.1 _ hslab

theorem referenceOccupiedParams_bddAbove_of_tilted {n Θ₁ Θ₂ : ℕ+} {M : ℕ} {σ : Cube → Bool}
    (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (x : ℤ × ℤ) :
    BddAbove (referenceOccupiedParams σ x) := by
  have hN : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have ha : (0 : ℝ) ≤ ((Θ₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ ((Θ₂ : ℕ) : ℝ) := Nat.cast_nonneg _
  set N : ℝ := ((n : ℕ) : ℝ)
  set a : ℝ := ((Θ₁ : ℕ) : ℝ)
  set b : ℝ := ((Θ₂ : ℕ) : ℝ)
  have hA : 0 < N + a + b := by linarith
  set C : ℝ := (M : ℝ) * N - a * ((x.1 : ℝ) + 1 / 2) - b * ((x.2 : ℝ) + 1 / 2) - N / 2 with hC
  refine ⟨⌈C / (N + a + b)⌉, fun k hk => ?_⟩
  by_contra hlt
  have hlt' : ⌈C / (N + a + b)⌉ < k := not_le.mp hlt
  have h1 : C / (N + a + b) < (k : ℝ) :=
    (Int.le_ceil _).trans_lt (by exact_mod_cast hlt')
  have h1' : C < (k : ℝ) * (N + a + b) := (div_lt_iff₀ hA).mp h1
  have hslab : TiltedIsing.InTopSlab n Θ₁ Θ₂ M (diagonalFibrePoint x k) := by
    unfold TiltedIsing.InTopSlab diagonalFibrePoint
    simp only [Int.cast_add]
    have h2 : (M : ℝ) - ((k : ℝ) + 1 / 2) <
        (a * ((x.1 : ℝ) + k + 1 / 2) + b * ((x.2 : ℝ) + k + 1 / 2)) / N := by
      rw [lt_div_iff₀ hN]
      nlinarith [h1', hC]
    linarith
  have hfalse := hσ.2.2 _ hslab
  have htrue : σ (diagonalFibrePoint x k) = true := hk
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

end TiltedIsing.Impl.Interface

end
