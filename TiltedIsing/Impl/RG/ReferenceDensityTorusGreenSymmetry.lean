-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusGreenDecay
import Mathlib.Tactic

/-!
# Quarter-turn symmetry and vertical shell decay

The antiperiodic quarter-turn permutes the retained modes and multiplies a chiral shell by a
unit complex phase. This transfers the horizontal discrete-Fourier estimate to the vertical
coordinate, then combines both coordinate estimates into a centered-square distance bound.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The raw Fourier phase is covariant under the antiperiodic quarter-turn, with the spatial
lift rotated in the opposite direction. -/
theorem referenceDensityTorusRawFourierPhase_quarterTurn
    (L : ℝ) (k : ℤ × ℤ) (x : ℝ × ℝ) :
    referenceDensityTorusRawFourierPhase L (referenceDensityQuarterTurn k) x =
      referenceDensityTorusRawFourierPhase L k (x.2, -x.1) := by
  unfold referenceDensityTorusRawFourierPhase
  rw [referenceDensityShellMomentum_quarterTurn]
  congr 1
  simp only [referenceDensityTurnVector]
  push_cast
  ring

/-- The full shifted-lattice Fourier shell transforms by the chiral unit phase under a
quarter-turn. The sum is absolutely convergent because the shell multiplier has finite support. -/
theorem referenceDensityTorusShellFourierSum_quarterTurn
    (L : ℝ) (hL : 0 < L) (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) :
    (∑' k : ℤ × ℤ,
      referenceDensityShellPropagator L h chirality k *
        Complex.exp (referenceDensityTorusRawFourierPhase L k x)) =
      (-(if chirality then Complex.I else -Complex.I)) *
        ∑' k : ℤ × ℤ,
          referenceDensityShellPropagator L h chirality k *
            Complex.exp (referenceDensityTorusRawFourierPhase L k (x.2, -x.1)) := by
  let F : ℤ × ℤ → ℂ := fun k =>
    referenceDensityShellPropagator L h chirality k *
      Complex.exp (referenceDensityTorusRawFourierPhase L k x)
  let c : ℂ := -(if chirality then Complex.I else -Complex.I)
  have hphase (k : ℤ × ℤ) :
      referenceDensityTorusRawFourierPhase L (referenceDensityQuarterTurn k) x =
        referenceDensityTorusRawFourierPhase L k (x.2, -x.1) :=
    referenceDensityTorusRawFourierPhase_quarterTurn L k x
  have hprop (k : ℤ × ℤ) :
      referenceDensityShellPropagator L h chirality (referenceDensityQuarterTurn k) =
        c * referenceDensityShellPropagator L h chirality k := by
    simpa [c] using referenceDensityShellPropagator_quarterTurn L hL h chirality k
  have hsum := referenceDensityQuarterTurnEquiv.tsum_eq F
  calc
    _ = ∑' k : ℤ × ℤ, F (referenceDensityQuarterTurn k) := by
      simpa [F, referenceDensityQuarterTurnEquiv] using hsum.symm
    _ = ∑' k : ℤ × ℤ,
        c * (referenceDensityShellPropagator L h chirality k *
          Complex.exp (referenceDensityTorusRawFourierPhase L k (x.2, -x.1))) := by
      apply tsum_congr
      intro k
      dsimp [F]
      rw [hprop, hphase]
      ring
    _ = c * ∑' k : ℤ × ℤ,
        referenceDensityShellPropagator L h chirality k *
          Complex.exp (referenceDensityTorusRawFourierPhase L k (x.2, -x.1)) := by
      rw [tsum_mul_left]

/-- The finite torus shell has the same norm at a lift and at its quarter-turn. -/
theorem referenceDensityFiniteTorusShellKernel_norm_quarterTurn
    (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ) (hN : h ≤ (N : ℤ))
    (chirality : Bool) (x : ℝ × ℝ) :
    ‖referenceDensityFiniteTorusShellKernel L hL N h chirality x‖ =
      ‖referenceDensityFiniteTorusShellKernel L hL N h chirality (x.2, -x.1)‖ := by
  rw [referenceDensityFiniteTorusShellKernel_eq_full_tsum L hL N h hN chirality x,
    referenceDensityFiniteTorusShellKernel_eq_full_tsum L hL N h hN chirality
      (x.2, -x.1), referenceDensityTorusShellFourierSum_quarterTurn L hL h chirality x]
  have hc : ‖-(if chirality then Complex.I else -Complex.I)‖ = 1 := by
    cases chirality <;> simp
  simp only [norm_mul]
  rw [hc]
  simp

/-- Vertical off-collision decay follows from horizontal decay after quarter-turning the spatial
lift. Its constants are independent of the torus UV cutoff. -/
theorem referenceDensityFiniteTorusShellKernel_vertical_decay
    (L : ℝ) (hL : 1 ≤ L) (hLpos : 0 < L) (N : ℕ) (h : ℤ)
    (hN : h ≤ (N : ℤ)) (chirality : Bool) (x : ℝ × ℝ)
    (hx : |x.2| ≤ L / 2) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      ‖referenceDensityFiniteTorusShellKernel L hLpos N h chirality x‖ ≤
        A * (2 : ℝ) ^ h * Real.exp (-c * Real.sqrt ((2 : ℝ) ^ h * |x.2|)) := by
  let y : ℝ × ℝ := (x.2, -x.1)
  have hy : |y.1| ≤ L / 2 := by simpa [y] using hx
  obtain ⟨A, c, hA, hc, hbound⟩ :=
    referenceDensityFiniteTorusShellKernel_horizontal_decay
      L hL hLpos N h hN chirality y hy
  have hrot := referenceDensityFiniteTorusShellKernel_norm_quarterTurn
    L hLpos N h hN chirality x
  refine ⟨A, c, hA, hc, ?_⟩
  calc
    ‖referenceDensityFiniteTorusShellKernel L hLpos N h chirality x‖ =
        ‖referenceDensityFiniteTorusShellKernel L hLpos N h chirality y‖ := by
          simpa [y] using hrot
    _ ≤ A * (2 : ℝ) ^ h * Real.exp (-c * Real.sqrt ((2 : ℝ) ^ h * |x.2|)) := by
          simpa only [y] using hbound

/-- The centered-square torus distance measured in the maximum coordinate norm. -/
def referenceDensityTorusLinfDistance (x : ℝ × ℝ) : ℝ := max |x.1| |x.2|

/-- A finite torus shell has a uniform off-collision envelope in the centered fundamental
square, with distance measured in the maximum coordinate norm. -/
theorem referenceDensityFiniteTorusShellKernel_offCollision_decay
    (L : ℝ) (hL : 1 ≤ L) (hLpos : 0 < L) (N : ℕ) (h : ℤ)
    (hN : h ≤ (N : ℤ)) (chirality : Bool) (x : ℝ × ℝ)
    (hx₁ : |x.1| ≤ L / 2) (hx₂ : |x.2| ≤ L / 2) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      ‖referenceDensityFiniteTorusShellKernel L hLpos N h chirality x‖ ≤
        A * (2 : ℝ) ^ h * Real.exp
          (-c * Real.sqrt ((2 : ℝ) ^ h * referenceDensityTorusLinfDistance x)) := by
  obtain ⟨A₁, c₁, hA₁, hc₁, hb₁⟩ :=
    referenceDensityFiniteTorusShellKernel_horizontal_decay
      L hL hLpos N h hN chirality x hx₁
  obtain ⟨A₂, c₂, hA₂, hc₂, hb₂⟩ :=
    referenceDensityFiniteTorusShellKernel_vertical_decay
      L hL hLpos N h hN chirality x hx₂
  let A := max A₁ A₂
  let c := min c₁ c₂
  have hA : 0 < A := by dsimp [A]; exact lt_of_lt_of_le hA₁ (le_max_left _ _)
  have hc : 0 < c := by dsimp [c]; exact lt_min hc₁ hc₂
  by_cases hcoord : |x.1| ≤ |x.2|
  · have hdist : referenceDensityTorusLinfDistance x = |x.2| := by
      simp [referenceDensityTorusLinfDistance, max_eq_right hcoord]
    refine ⟨A, c, hA, hc, ?_⟩
    rw [hdist]
    have hcoef : A₂ ≤ A := by dsimp [A]; exact le_max_right _ _
    have hexp : Real.exp (-c₂ * Real.sqrt ((2 : ℝ) ^ h * |x.2|)) ≤
        Real.exp (-c * Real.sqrt ((2 : ℝ) ^ h * |x.2|)) := by
      apply Real.exp_le_exp.mpr
      have hcmin : c ≤ c₂ := by dsimp [c]; exact min_le_right _ _
      nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ h * |x.2|),
        mul_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) h)
          (abs_nonneg x.2)]
    calc
      _ ≤ A * (2 : ℝ) ^ h *
          Real.exp (-c₂ * Real.sqrt ((2 : ℝ) ^ h * |x.2|)) := by
        have hscale : 0 ≤ (2 : ℝ) ^ h := zpow_nonneg (by norm_num) h
        calc
          _ ≤ A₂ * (2 : ℝ) ^ h *
              Real.exp (-c₂ * Real.sqrt ((2 : ℝ) ^ h * |x.2|)) := hb₂
          _ ≤ A * (2 : ℝ) ^ h *
              Real.exp (-c₂ * Real.sqrt ((2 : ℝ) ^ h * |x.2|)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hcoef hscale) (Real.exp_nonneg _)
      _ ≤ A * (2 : ℝ) ^ h *
          Real.exp (-c * Real.sqrt ((2 : ℝ) ^ h * |x.2|)) :=
            mul_le_mul_of_nonneg_left hexp
              (mul_nonneg (le_of_lt hA) (zpow_nonneg (by norm_num) h))
  · have hcoord' : |x.2| ≤ |x.1| := le_of_not_ge hcoord
    have hdist : referenceDensityTorusLinfDistance x = |x.1| := by
      simp [referenceDensityTorusLinfDistance, max_eq_left hcoord']
    refine ⟨A, c, hA, hc, ?_⟩
    rw [hdist]
    have hcoef : A₁ ≤ A := by dsimp [A]; exact le_max_left _ _
    have hexp : Real.exp (-c₁ * Real.sqrt ((2 : ℝ) ^ h * |x.1|)) ≤
        Real.exp (-c * Real.sqrt ((2 : ℝ) ^ h * |x.1|)) := by
      apply Real.exp_le_exp.mpr
      have hcmin : c ≤ c₁ := by dsimp [c]; exact min_le_left _ _
      nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ h * |x.1|),
        mul_nonneg (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) h)
          (abs_nonneg x.1)]
    calc
      _ ≤ A * (2 : ℝ) ^ h *
          Real.exp (-c₁ * Real.sqrt ((2 : ℝ) ^ h * |x.1|)) := by
        have hscale : 0 ≤ (2 : ℝ) ^ h := zpow_nonneg (by norm_num) h
        calc
          _ ≤ A₁ * (2 : ℝ) ^ h *
              Real.exp (-c₁ * Real.sqrt ((2 : ℝ) ^ h * |x.1|)) := hb₁
          _ ≤ A * (2 : ℝ) ^ h *
              Real.exp (-c₁ * Real.sqrt ((2 : ℝ) ^ h * |x.1|)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hcoef hscale) (Real.exp_nonneg _)
      _ ≤ A * (2 : ℝ) ^ h *
          Real.exp (-c * Real.sqrt ((2 : ℝ) ^ h * |x.1|)) :=
            mul_le_mul_of_nonneg_left hexp
              (mul_nonneg (le_of_lt hA) (zpow_nonneg (by norm_num) h))

/-! ### Quarter-turn transferred vertical shell bound

```lean
theorem referenceDensityFiniteTorusShellKernel_vertical_decay
    (L : ℝ) (hL : 1 ≤ L) (hLpos : 0 < L) (N : ℕ) (h : ℤ)
    (hN : h ≤ (N : ℤ)) (chirality : Bool) (x : ℝ × ℝ)
    (hx : |x.2| ≤ L / 2) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      ‖referenceDensityFiniteTorusShellKernel L hLpos N h chirality x‖ ≤
        A * (2 : ℝ) ^ h * Real.exp (-c * Real.sqrt ((2 : ℝ) ^ h * |x.2|))
```

- Torus size and UV cutoff: `L ≥ 1`, `N`, and `h ≤ N` put the shell inside the retained modes.
- Chirality and spatial lift: the kernel is evaluated at `x`; the centered-square condition is
  imposed on its vertical coordinate.
- Conclusion: the shell has the same stretched-exponential envelope in `|x₂|` as in `|x₁|`, by
  antiperiodic quarter-turn covariance.
 -/

/-- One pair of constants bounds every retained shell uniformly in its scale and torus size. -/
theorem referenceDensityFiniteTorusShellKernel_offCollision_decay_uniform
    (chirality : Bool) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ (L : ℝ), 1 ≤ L →
      ∀ (hLpos : 0 < L) (N : ℕ) (h : ℤ), h ≤ (N : ℤ) →
      ∀ x : ℝ × ℝ, |x.1| ≤ L / 2 → |x.2| ≤ L / 2 →
      ‖referenceDensityFiniteTorusShellKernel L hLpos N h chirality x‖ ≤
        A * (2 : ℝ) ^ h * Real.exp
          (-c * Real.sqrt ((2 : ℝ) ^ h * referenceDensityTorusLinfDistance x)) := by
  obtain ⟨A, c, hA, hc, hhorizontal⟩ :=
    referenceDensityFiniteTorusShellKernel_horizontal_decay_uniform chirality
  refine ⟨A, c, hA, hc, ?_⟩
  intro L hL hLpos N h hN x hx₁ hx₂
  have hhorizontal_x := hhorizontal L hL hLpos N h hN x hx₁
  let y : ℝ × ℝ := (x.2, -x.1)
  have hy : |y.1| ≤ L / 2 := by simpa [y] using hx₂
  have hhorizontal_y := hhorizontal L hL hLpos N h hN y hy
  have hrot := referenceDensityFiniteTorusShellKernel_norm_quarterTurn
    L hLpos N h hN chirality x
  have hvertical :
      ‖referenceDensityFiniteTorusShellKernel L hLpos N h chirality x‖ ≤
        A * (2 : ℝ) ^ h * Real.exp (-c * Real.sqrt ((2 : ℝ) ^ h * |x.2|)) := by
    calc
      _ = ‖referenceDensityFiniteTorusShellKernel L hLpos N h chirality y‖ := by
        simpa [y] using hrot
      _ ≤ A * (2 : ℝ) ^ h *
          Real.exp (-c * Real.sqrt ((2 : ℝ) ^ h * |x.2|)) := by
        simpa [y] using hhorizontal_y
  by_cases hcoord : |x.1| ≤ |x.2|
  · have hdist : referenceDensityTorusLinfDistance x = |x.2| := by
      simp [referenceDensityTorusLinfDistance, max_eq_right hcoord]
    rw [hdist]
    exact hvertical
  · have hcoord' : |x.2| ≤ |x.1| := le_of_not_ge hcoord
    have hdist : referenceDensityTorusLinfDistance x = |x.1| := by
      simp [referenceDensityTorusLinfDistance, max_eq_left hcoord']
    rw [hdist]
    exact hhorizontal_x

end TiltedIsing.Impl.RG
