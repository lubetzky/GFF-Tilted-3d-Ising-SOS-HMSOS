-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeSineLocalization
import Mathlib.Tactic

/-! # Flavor separation on the massless slow cutoff

At (h le -1), two momenta on the slow support differ by less than
`2π/3` in each coordinate. The conservation relation in (6.17) can
therefore hold only when the two Fermi points agree. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG

/-- On the centered momentum cell, every inner cutoff in (C.3) is
supported within radius π/3. This bound uses the fixed width π/6. -/
theorem inner_norm_lt_of_cutoff_ne (j : ℕ) {p : ℝ × ℝ}
    (h₁ : |p.1| ≤ Real.pi) (h₂ : |p.2| ≤ Real.pi)
    (hp : cutoff (j + 1) p ≠ 0) : momentumNorm p < Real.pi / 3 := by
  have hπ : Real.pi < 7 * Real.pi / 6 := by linarith [Real.pi_pos]
  rw [cutoff_eq_cutoffLift _ (h₁.trans_lt hπ) (h₂.trans_lt hπ), cutoffLift] at hp
  by_contra! hn
  have hj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hpow : (2 : ℝ) ≤ 2 ^ (j + 1) := by rw [pow_succ]; linarith
  apply hp
  unfold GMT17NativeShell.cutoff
  apply GMT17NativeShell.theta_zero GMT17NativeShell.width_pos GMT17NativeShell.width_le_half_pi
  unfold GMT17NativeShell.width
  nlinarith [mul_le_mul_of_nonneg_right hpow (momentumNorm_nonneg p)]

private theorem fermiPoint_values (γ : Fin 4) :
    ((fermiPoint γ).1 = 0 ∨ (fermiPoint γ).1 = Real.pi) ∧
      ((fermiPoint γ).2 = 0 ∨ (fermiPoint γ).2 = Real.pi) := by
  fin_cases γ <;> simp [fermiPoint]

private theorem fermiPoint_injective : Function.Injective fermiPoint := by
  intro a b h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  fin_cases a <;> fin_cases b <;>
    simp [fermiPoint, Real.pi_ne_zero, Ne.symm Real.pi_ne_zero] at *

private theorem axis_separation {p q a b : ℝ}
    (hp : |p| < Real.pi / 3) (hq : |q| < Real.pi / 3)
    (ha : a = 0 ∨ a = Real.pi) (hb : b = 0 ∨ b = Real.pi)
    (m : ℤ) (h : p + a = q + b + 2 * Real.pi * (m : ℝ)) : a = b := by
  obtain ⟨hpl, hpu⟩ := abs_lt.mp hp
  obtain ⟨hql, hqu⟩ := abs_lt.mp hq
  have hsplit : m ≤ 0 ∨ 1 ≤ m := by omega
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · rcases hsplit with hm | hm
    · have h' : (m : ℝ) ≤ 0 := by exact_mod_cast hm
      by_cases h₀ : m = 0
      · subst m
        norm_num at h
        linarith [Real.pi_pos]
      · have h' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        nlinarith [mul_le_mul_of_nonneg_left h' Real.pi_pos.le]
    · have h' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith [mul_le_mul_of_nonneg_left h' Real.pi_pos.le]
  · rcases hsplit with hm | hm
    · have h' : (m : ℝ) ≤ 0 := by exact_mod_cast hm
      nlinarith [mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le h']
    · have h' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith [mul_le_mul_of_nonneg_left h' Real.pi_pos.le]
  · rfl

/-- The conservation delta in (6.17) excludes mixed-flavor quadratic
localization on the inner support. The conservation equation is stated
modulo an explicit reciprocal-lattice shift. -/
theorem quadratic_flavor_eq_of_conservation (j : ℕ) (a b : Fin 4) {p q : ℝ × ℝ}
    (hpCell : |p.1| ≤ Real.pi ∧ |p.2| ≤ Real.pi)
    (hqCell : |q.1| ≤ Real.pi ∧ |q.2| ≤ Real.pi)
    (hp : cutoff (j + 1) p ≠ 0) (hq : cutoff (j + 1) q ≠ 0)
    (m : ℤ × ℤ) (h : p + fermiPoint a = q + fermiPoint b + momentumShift m) :
    a = b := by
  have hp' := inner_norm_lt_of_cutoff_ne j hpCell.1 hpCell.2 hp
  have hq' := inner_norm_lt_of_cutoff_ne j hqCell.1 hqCell.2 hq
  apply fermiPoint_injective
  exact Prod.ext
    (axis_separation ((coord_le_momentumNorm p).1.trans_lt hp')
      ((coord_le_momentumNorm q).1.trans_lt hq')
      (fermiPoint_values a).1 (fermiPoint_values b).1 m.1 (congrArg Prod.fst h))
    (axis_separation ((coord_le_momentumNorm p).2.trans_lt hp')
      ((coord_le_momentumNorm q).2.trans_lt hq')
      (fermiPoint_values a).2 (fermiPoint_values b).2 m.2 (congrArg Prod.snd h))

end TiltedIsing.Impl.Reference.GMT17Native
