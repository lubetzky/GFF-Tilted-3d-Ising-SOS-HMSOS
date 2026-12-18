-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeKernel
import TiltedIsing.Impl.Reference.GMT17NativeTwistedLifts
import Mathlib.Tactic

/-! # Uniform multiplicity of centered readout lifts

In each centered coordinate, two lifts of the same site can coincide
modulo the period only at opposite sides of the cell. The sign pair
is therefore injective on the possible centered lifts of a fixed site.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

private theorem centered_axis_eq_of_sign (n : ℕ) (a b : ℤ)
    (ha : |a| ≤ (n : ℤ) + 2) (hb : |b| ≤ (n : ℤ) + 2)
    (hsign : (a < 0) ↔ (b < 0)) (heq : (a : ZMod (side n)) = b) : a = b := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b (side n)).mp heq
  have hL : 0 < (side n : ℤ) := by exact_mod_cast NeZero.pos (side n)
  have hL' : (side n : ℤ) = 2 * ((n : ℤ) + 2) := by simp [side]
  have hab : |b - a| < (side n : ℤ) := by
    rw [abs_lt, hL']
    have h := abs_le.mp ha
    have h' := abs_le.mp hb
    by_cases ht : a < 0
    · have ht' := hsign.mp ht
      constructor <;> omega
    · have ht' := mt hsign.mpr ht
      constructor <;> omega
  have hka : |(side n : ℤ) * k| < (side n : ℤ) := hk ▸ hab
  have ham : |(side n : ℤ) * k| = (side n : ℤ) * |k| := by rw [abs_mul, abs_of_pos hL]
  rw [ham] at hka
  have hzero : |k| < 1 := by
    exact (mul_lt_mul_iff_right₀ hL).mp (by simpa only [mul_comm |k|, mul_one] using hka)
  have hk₀ : k = 0 := Int.abs_lt_one_iff.mp hzero
  rw [hk₀, mul_zero, sub_eq_zero] at hk
  exact hk.symm

/-- At most four lifts enter the finite centered readout for a given
site, including corners on both half-period boundaries. -/
theorem relativePositions_fiber_card_le (n : ℕ) (y : Site n) :
    ((relativePositions n).filter (fun x => reduceSite n x = y)).card ≤ 4 := by
  classical
  let f (x : Position) : Bool × Bool := (decide (x.1 < 0), decide (x.2 < 0))
  have hcard : (Finset.univ : Finset (Bool × Bool)).card = 4 := by simp
  rw [← hcard]
  apply Finset.card_le_card_of_injOn f (by simp [Set.MapsTo])
  intro a ha b hb h
  have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
  have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
  have hab := ha'.2.trans hb'.2.symm
  have h₁ := Finset.mem_product.mp ha'.1
  have h₂ := Finset.mem_product.mp hb'.1
  apply Prod.ext
  · exact centered_axis_eq_of_sign n _ _
      (abs_le.mpr (Finset.mem_Icc.mp h₁.1)) (abs_le.mpr (Finset.mem_Icc.mp h₂.1))
      (by simpa [f] using congrArg (fun t : Bool × Bool => t.1) h)
      (congrArg (fun t : Site n => t.1) hab)
  · exact centered_axis_eq_of_sign n _ _
      (abs_le.mpr (Finset.mem_Icc.mp h₁.2)) (abs_le.mpr (Finset.mem_Icc.mp h₂.2))
      (by simpa [f] using congrArg (fun t : Bool × Bool => t.2) h)
      (congrArg (fun t : Site n => t.2) hab)

end TiltedIsing.Impl.Reference.GMT17Native
