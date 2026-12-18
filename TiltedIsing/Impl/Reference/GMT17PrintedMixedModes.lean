-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedMomentum
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic

/-! # The mixed quadratic sector on the inner slow modes -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Function MeasureTheory Set
open scoped BigOperators

/-- The inner cutoff of (C.3), p. 86, has coordinate radius at most
π/3 at the first inner scale. The active set omits the boundary. -/
theorem inner_allowedModes_abs_lt (j : ℕ) {p : Momentum}
    (hp : p ∈ allowedModes (j + 1)) :
    |p.1| < Real.pi / 3 ∧ |p.2| < Real.pi / 3 := by
  let r := TiltedIsing.Impl.RG.momentumNorm p
  have hr : r < Real.pi / 3 := by
    by_contra! h
    apply hp
    change GMT17NativeShell.theta GMT17NativeShell.width ((2 : ℝ) ^ (j + 1) * r) = 0
    apply GMT17NativeShell.theta_zero GMT17NativeShell.width_pos GMT17NativeShell.width_le_half_pi
    have hpw : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hpw (TiltedIsing.Impl.RG.momentumNorm_nonneg p)
    rw [pow_succ]
    unfold GMT17NativeShell.width
    change 1 * r ≤ _ at hmul
    linarith
  obtain ⟨h₁, h₂⟩ := GMT17Native.coord_le_momentumNorm p
  exact ⟨h₁.trans_lt hr, h₂.trans_lt hr⟩

private theorem fermiPoint_injective : Function.Injective GMT17Native.fermiPoint := by
  intro i k h
  fin_cases i <;> fin_cases k <;>
    simp_all [GMT17Native.fermiPoint, Real.pi_ne_zero, Ne.symm Real.pi_ne_zero]

private theorem fermiPoint_coord (i : Fin 4) :
    ((GMT17Native.fermiPoint i).1 = 0 ∨ (GMT17Native.fermiPoint i).1 = Real.pi) ∧
    ((GMT17Native.fermiPoint i).2 = 0 ∨ (GMT17Native.fermiPoint i).2 = Real.pi) := by
  fin_cases i <;> simp [GMT17Native.fermiPoint]

private theorem coord_sum_eq_pi_of_ne {x y : ℝ}
    (hx : x = 0 ∨ x = Real.pi) (hy : y = 0 ∨ y = Real.pi) (hne : x ≠ y) :
    x + y = Real.pi := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

private theorem wrap_pi_sub_not_small {x : ℝ} (hx : |x| < Real.pi / 3) :
    ¬ |toIocMod (p := 2 * Real.pi) (by positivity) (-Real.pi) (Real.pi - x)| < Real.pi / 3 := by
  let A := toIocMod (p := 2 * Real.pi) (by positivity) (-Real.pi) (Real.pi - x)
  intro hA
  obtain ⟨_, m, hm⟩ := (toIocMod_eq_iff (by positivity : 0 < 2 * Real.pi)).mp (rfl : _ = A)
  rw [zsmul_eq_mul] at hm
  have h₁ := abs_lt.mp hx
  have h₂ := abs_lt.mp hA
  rcases le_or_gt m 0 with hm₀ | hm₀
  · have hmr : (m : ℝ) ≤ 0 := by exact_mod_cast hm₀
    have hmul := mul_nonpos_of_nonpos_of_nonneg hmr (by positivity : 0 ≤ 2 * Real.pi)
    linarith [Real.pi_pos]
  · have hm₁ : (1 : ℤ) ≤ m := by omega
    have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
    have hmul := mul_le_mul_of_nonneg_right hmr (by positivity : 0 ≤ 2 * Real.pi)
    linarith [Real.pi_pos]

/-- At an inner depth, two distinct Majorana colors cannot both be
active on the conserving surface of (6.17), p. 49. This is the support
and conservation argument used in Claim 1. -/
theorem mixed_inner_no_conserving_modes (j : ℕ) {color : Fin 2 → Fin 4}
    (hcolor : color 0 ≠ color 1) (p : FreeMomenta 1)
    (h₁ : p 0 ∈ allowedModes (j + 1)) :
    torusConservingMomenta color p 0 ∉ allowedModes (j + 1) := by
  intro h₀
  have hn : GMT17Native.fermiPoint (color 0) ≠ GMT17Native.fermiPoint (color 1) :=
    fun he => hcolor (fermiPoint_injective he)
  obtain ⟨hp₁, hp₂⟩ := inner_allowedModes_abs_lt j h₁
  obtain ⟨hq₁, hq₂⟩ := inner_allowedModes_abs_lt j h₀
  let P := GMT17Native.fermiPoint (color 0)
  let Q := GMT17Native.fermiPoint (color 1)
  have hsum : (∑ i, GMT17Native.fermiPoint (color i)) - ∑ k, p k = P + Q - p 0 := by
    simp only [Fin.sum_univ_two, Fin.sum_univ_one]
    rfl
  by_cases he : P.1 = Q.1
  · have he₂ : P.2 ≠ Q.2 := fun h => hn (Prod.ext he h)
    have hπ := coord_sum_eq_pi_of_ne (fermiPoint_coord (color 0)).2
      (fermiPoint_coord (color 1)).2 he₂
    change |(wrapMomentum ((∑ i, GMT17Native.fermiPoint (color i)) - ∑ k, p k)).2| <
      Real.pi / 3 at hq₂
    rw [hsum] at hq₂
    change |toIocMod _ (-Real.pi) (P.2 + Q.2 - (p 0).2)| < Real.pi / 3 at hq₂
    change P.2 + Q.2 = Real.pi at hπ
    rw [hπ] at hq₂
    exact wrap_pi_sub_not_small hp₂ hq₂
  · have hπ := coord_sum_eq_pi_of_ne (fermiPoint_coord (color 0)).1
      (fermiPoint_coord (color 1)).1 he
    change |(wrapMomentum ((∑ i, GMT17Native.fermiPoint (color i)) - ∑ k, p k)).1| <
      Real.pi / 3 at hq₁
    rw [hsum] at hq₁
    change |toIocMod _ (-Real.pi) (P.1 + Q.1 - (p 0).1)| < Real.pi / 3 at hq₁
    change P.1 + Q.1 = Real.pi at hπ
    rw [hπ] at hq₁
    exact wrap_pi_sub_not_small hp₁ hq₁

/-- The mixed mass-independent bilinear pairs to zero on every inner
slow test, even if a representative has a nonzero mixed symbol.
This is the vanishing stipulated in Claim 1, pp. 49–50. -/
theorem mixed_inner_torusPairing_zero (j : ℕ) (q : Probe (j + 1) 2)
    (hcolor : q.color 0 ≠ q.color 1) (F : (Fin 2 → Momentum) → ℂ) :
    torusPairing q F = 0 := by
  have hprod (p : FreeMomenta 1) :
      (∏ i, (q.packet i).density (torusConservingMomenta q.color p i)) = 0 := by
    by_cases hp : p 0 ∈ allowedModes (j + 1)
    · have hz : (q.packet 0).density (torusConservingMomenta q.color p 0) = 0 := by
        by_contra h
        exact mixed_inner_no_conserving_modes j hcolor p hp ((q.packet 0).supported h)
      exact Finset.prod_eq_zero (Finset.mem_univ 0) hz
    · have hz : (q.packet 1).density (p 0) = 0 := by
        by_contra h
        exact hp ((q.packet 1).supported h)
      exact Finset.prod_eq_zero (Finset.mem_univ 1) hz
  simp [torusPairing, hprod]

end TiltedIsing.Impl.Reference.GMT17Printed
