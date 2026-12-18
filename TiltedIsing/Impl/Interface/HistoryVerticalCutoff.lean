-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.FiberPartition
public import TiltedIsing.Impl.Sos.SosHistoryFiber

/-! # Exhaustion of the vertical inverse fiber

The slab tails make the third inverse-step cutoff vacuous for large J
(§3.3 [`sec:interface`]), uniformly in the physical column.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos Filter
open scoped Classical ENNReal
noncomputable section

/-- In a fixed tilted cylinder, every candidate agrees with a graph reference
outside distance `2*M+5` of its vertical height. This does not assume that
the candidate is a graph or that its transitions stay near that height. -/
theorem interfaceVerticalCutoff_of_slab (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I S : Cube → Bool)
    (hI : I ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hS : S ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hg : IsGraphConfiguration S) :
    FiberTruncation (fun z => TiltedIsing.columnHeight S z) (2 * M + 5) (column I) := by
  intro z k hk
  let off : ℝ := ((((Θ₁ : ℕ) : ℝ) * ((z.1 : ℝ) + 1 / 2) +
    ((Θ₂ : ℕ) : ℝ) * ((z.2 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) + 1 / 2
  let lo : ℝ := -(M : ℝ) - off
  let hi : ℝ := (M : ℝ) - off
  have tails (σ : Cube → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) :
      (∀ l : ℤ, (l : ℝ) < lo → σ (z.1, z.2, l) = true) ∧
      (∀ l : ℤ, hi < (l : ℝ) → σ (z.1, z.2, l) = false) := by
    constructor
    · intro l hl
      apply hσ.2.1
      unfold TiltedIsing.InBottomSlab
      dsimp [lo, off] at hl
      linarith
    · intro l hl
      apply hσ.2.2
      unfold TiltedIsing.InTopSlab
      dsimp [hi, off] at hl
      linarith
  have hs := tails S hS
  have hi' := tails I hI
  have hlo : Int.floor lo ≤ TiltedIsing.columnHeight S z := by
    have hr : ((Int.floor lo - 1 : ℤ) : ℝ) < lo := by
      have hf := Int.floor_le lo
      push_cast
      linarith
    have ht := hs.1 _ hr
    rw [hg] at ht
    have := of_decide_eq_true ht
    omega
  have hhi : TiltedIsing.columnHeight S z ≤ Int.ceil hi + 1 := by
    have hr : hi < ((Int.ceil hi + 1 : ℤ) : ℝ) := by
      have hc := Int.le_ceil hi
      push_cast
      linarith
    have ht := hs.2 _ hr
    rw [hg] at ht
    have := of_decide_eq_false ht
    omega
  have hwidth : hi - lo = 2 * (M : ℝ) := by dsimp [hi, lo]; ring
  by_cases hkh : k < TiltedIsing.columnHeight S z
  · have hnat : ((k - TiltedIsing.columnHeight S z).natAbs : ℤ) =
        TiltedIsing.columnHeight S z - k := by
      rw [show k - TiltedIsing.columnHeight S z =
        -(TiltedIsing.columnHeight S z - k) by omega,
        Int.natAbs_neg, Int.natAbs_of_nonneg (by omega)]
    have hk' : ((2 * M + 5 : ℕ) : ℤ) < TiltedIsing.columnHeight S z - k := by
      have hh : ((2 * M + 5 : ℕ) : ℤ) <
          ((k - TiltedIsing.columnHeight S z).natAbs : ℤ) := by exact_mod_cast hk
      simpa [hnat] using hh
    have hkR : 2 * (M : ℝ) + 5 < (TiltedIsing.columnHeight S z : ℝ) - k := by
      exact_mod_cast hk'
    have hceil := Int.ceil_lt_add_one hi
    have hheight : (TiltedIsing.columnHeight S z : ℝ) ≤ (Int.ceil hi : ℝ) + 1 := by
      exact_mod_cast hhi
    have hklo : (k : ℝ) < lo := by linarith
    simpa [column, fiber, setCubeCoord, hkh] using hi'.1 k hklo
  · have hnat : ((k - TiltedIsing.columnHeight S z).natAbs : ℤ) =
        k - TiltedIsing.columnHeight S z := Int.natAbs_of_nonneg (by omega)
    have hk' : ((2 * M + 5 : ℕ) : ℤ) < k - TiltedIsing.columnHeight S z := by
      have hh : ((2 * M + 5 : ℕ) : ℤ) <
          ((k - TiltedIsing.columnHeight S z).natAbs : ℤ) := by exact_mod_cast hk
      simpa [hnat] using hh
    have hkR : 2 * (M : ℝ) + 5 < (k : ℝ) - TiltedIsing.columnHeight S z := by
      exact_mod_cast hk'
    have hfloor := Int.lt_floor_add_one lo
    have hheight : (Int.floor lo : ℝ) ≤ TiltedIsing.columnHeight S z := by
      exact_mod_cast hlo
    have hkhi : hi < (k : ℝ) := by linarith
    simpa [column, fiber, setCubeCoord, hkh] using hi'.2 k hkhi

end
end TiltedIsing.Impl.Interface
