-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.HexCoord

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.GCD

/-! # Geometry of lifted matching cycles

In the coordinates `(x - y, x)`, each nonconstant honeycomb step advances
the first coordinate by one and increments the second by zero or one.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open scoped BigOperators Classical

noncomputable section

variable {A : Type*} [AddCommGroup A]

/-- Time on a lifted honeycomb walk. -/
def freeSectorCycleTime : HexCoord →+ ℤ where
  toFun p := p.1 - p.2
  map_zero' := by simp
  map_add' p q := by change (p.1 + q.1) - (p.2 + q.2) = (p.1 - p.2) + (q.1 - q.2); ring

/-- Recover a lattice point from its column and time. -/
def freeSectorWalkPosition (x t : ℤ) : HexCoord := (x, x - t)

/-- A spatial translation advances the time by its time coordinate. -/
theorem freeSectorWalkPosition_add (x t : ℤ) (p : HexCoord) :
    freeSectorWalkPosition (x + p.1) (t + freeSectorCycleTime p) = freeSectorWalkPosition x t + p := by
  refine Prod.ext rfl ?_
  change x + p.1 - (t + (p.1 - p.2)) = x - t + p.2
  ring

/-- A successor-invariant predicate on integer time holds everywhere once it holds once. -/
theorem freeSector_int_induction_at (P : ℤ → Prop) (t : ℤ) (h : P t)
    (hs : ∀ n, P n ↔ P (n + 1)) : ∀ n, P n := by
  intro n
  have h' (k : ℤ) : P (t + k) := by
    induction k using Int.induction_on with
    | zero => simpa using h
    | succ k ih =>
      rw [← add_assoc]
      exact (hs _).mp ih
    | pred k ih =>
      rw [← add_sub_assoc]
      exact (hs _).mpr (by simpa only [sub_add_cancel] using ih)
  simpa using h' (n - t)

private theorem int_step_same_sign {f g : ℤ → ℤ}
    (hf : ∀ n, 0 ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ 1)
    (hg : ∀ n, 0 ≤ g (n + 1) - g n ∧ g (n + 1) - g n ≤ 1)
    (hne : ∀ n, f n ≠ g n) :
    (∀ n, f n < g n) ∨ (∀ n, g n < f n) := by
  have h (n : ℤ) : f n < g n ↔ f (n + 1) < g (n + 1) := by
    have h₀ := hne n
    have h₁ := hne (n + 1)
    have h₂ := hf n
    have h₃ := hg n
    omega
  rcases lt_or_gt_of_ne (hne 0) with hl | hl
  · exact Or.inl (freeSector_int_induction_at _ 0 hl h)
  · exact Or.inr (freeSector_int_induction_at (fun n => g n < f n) 0 hl fun k => by
      have h₀ := hne k
      have h₁ := hne (k + 1)
      have hh := h k
      omega)

private theorem iterate_shift (f : ℤ → ℤ) (d k : ℤ)
    (h : ∀ n, f (n + d) = f n + k) (t m : ℤ) :
    f (t + m * d) = f t + m * k := by
  refine freeSector_int_induction_at (fun m => f (t + m * d) = f t + m * k) 0 (by simp) ?_ m
  intro n
  rw [add_mul, one_mul, ← add_assoc, h, add_mul, one_mul, ← add_assoc, add_left_inj]

private theorem same_drift_of_separated {f g : ℤ → ℤ} (d k l : ℤ)
    (hf : ∀ t, f (t + d) = f t + k) (hg : ∀ t, g (t + d) = g t + l)
    (h : ∀ t, f t < g t) : k = l := by
  have aux (m : ℤ) : f 0 + m * k < g 0 + m * l := by
    simpa only [iterate_shift f d k hf, iterate_shift g d l hg] using h (0 + m * d)
  have ha : 0 < g 0 - f 0 := sub_pos.mpr (h 0)
  rcases lt_trichotomy k l with hkl | he | hlk
  · have hm := aux (-(g 0 - f 0))
    have hp := mul_le_mul_of_nonneg_left (show 1 ≤ l - k by omega) ha.le
    nlinarith
  · exact he
  · have hm := aux (g 0 - f 0)
    have hp := mul_le_mul_of_nonneg_left (show 1 ≤ k - l by omega) ha.le
    nlinarith

/-- A lifted cycle with successive lattice points following one orbit in
the quotient. Its integer width is the length of that orbit. -/
structure FreeSectorLiftedCycle (q : HexCoord →+ A) where
  column : ℤ → ℤ
  width : ℤ
  width_pos : 0 < width
  period : HexCoord
  period_time : freeSectorCycleTime period = width
  step : ∀ t, 0 ≤ column (t + 1) - column t ∧ column (t + 1) - column t ≤ 1
  shift : ∀ t, column (t + width) = column t + period.1
  minimal : ∀ t d, q (freeSectorWalkPosition (column (t + d)) (t + d)) =
      q (freeSectorWalkPosition (column t) t) → width ∣ d

namespace FreeSectorLiftedCycle

variable {q : HexCoord →+ A}

/-- A quotient period strictly shorter than one circuit cannot be parallel
to the total displacement of a simple monotone cycle. -/
theorem no_short_parallel_period (f : FreeSectorLiftedCycle q) (p : HexCoord)
    (hq : q p = 0) (hp : 0 < freeSectorCycleTime p)
    (hs : f.width * p.1 = freeSectorCycleTime p * f.period.1) :
    f.width ≤ freeSectorCycleTime p := by
  let d := freeSectorCycleTime p
  by_contra! hshort
  let g (t : ℤ) := f.column (t + d) - p.1
  have hne (t : ℤ) : f.column t ≠ g t := by
    intro he
    have hw : freeSectorWalkPosition (f.column (t + d)) (t + d) =
        freeSectorWalkPosition (f.column t) t + p := by
      rw [← freeSectorWalkPosition_add]
      congr 1
      dsimp [g] at he
      omega
    have hdiv := f.minimal t d (by rw [hw, map_add, hq, add_zero])
    exact (not_le_of_gt hshort) (Int.le_of_dvd hp hdiv)
  have hg (t : ℤ) : 0 ≤ g (t + 1) - g t ∧ g (t + 1) - g t ≤ 1 := by
    have h := f.step (t + d)
    simp only [g, add_right_comm t 1 d]
    omega
  have hend := iterate_shift f.column f.width f.period.1 f.shift 0 d
  have he : f.column (f.width * d) = f.column 0 + f.width * p.1 := by
    change f.width * p.1 = d * f.period.1 at hs
    simpa only [zero_add, mul_comm d f.width, ← hs] using hend
  have hiter (a : ℤ → ℤ) (k : ℤ) (h : ∀ t, a t + k < a (t + d))
      (n : ℕ) (hn : 0 < n) : a 0 + (n : ℤ) * k < a ((n : ℤ) * d) := by
    induction n with
    | zero => omega
    | succ n ih =>
      have hstep := h ((n : ℤ) * d)
      push_cast
      rw [add_mul, one_mul, add_mul, one_mul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using hstep
      · have hi := ih hn
        omega
  rcases int_step_same_sign f.step hg hne with h | h
  · have hc := hiter f.column p.1 (fun t => by
      have hh := h t
      dsimp [g] at hh
      omega) f.width.toNat (by omega)
    rw [Int.toNat_of_nonneg f.width_pos.le, he] at hc
    exact lt_irrefl _ hc
  · have hc := hiter (fun t => -f.column t) (-p.1) (fun t => by
      have hh := h t
      dsimp [g] at hh ⊢
      omega) f.width.toNat (by omega)
    rw [Int.toNat_of_nonneg f.width_pos.le, he, mul_neg, neg_add_rev] at hc
    omega

/-- Disjoint simple monotone cycles have the same total period. Integer
walks cannot cross between vertices because each column increment is zero
or one. The Bézout period of two parallel walks then has to be at least
as long as either of the two simple cycles. -/
theorem period_eq_of_disjoint (f g : FreeSectorLiftedCycle q)
    (hf : q f.period = 0) (hg : q g.period = 0)
    (hdis : ∀ t, q (freeSectorWalkPosition (f.column t) t) ≠ q (freeSectorWalkPosition (g.column t) t)) :
    f.period = g.period := by
  have hne (t : ℤ) : f.column t ≠ g.column t := by
    intro h
    exact hdis t (by rw [h])
  have hf' (t : ℤ) : f.column (t + f.width * g.width) = f.column t + g.width * f.period.1 := by
    rw [mul_comm f.width g.width]
    exact iterate_shift f.column _ _ f.shift t _
  have hg' (t : ℤ) : g.column (t + f.width * g.width) = g.column t + f.width * g.period.1 :=
    iterate_shift g.column _ _ g.shift t _
  have hparallel : g.width * f.period.1 = f.width * g.period.1 := by
    rcases int_step_same_sign f.step g.step hne with h | h
    · exact same_drift_of_separated _ _ _ hf' hg' h
    · exact (same_drift_of_separated _ _ _ hg' hf' h).symm
  let a := Int.gcdA f.width g.width
  let b := Int.gcdB f.width g.width
  let p : HexCoord := a • f.period + b • g.period
  have hd : freeSectorCycleTime p = (Int.gcd f.width g.width : ℤ) := by
    rw [map_add, map_zsmul, map_zsmul, f.period_time, g.period_time, Int.gcd_eq_gcd_ab]
    change a * f.width + b * g.width = f.width * a + g.width * b
    ring
  have hpos : 0 < freeSectorCycleTime p := by
    rw [hd]
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left g.width f.width_pos.ne')
  have hp : q p = 0 := by
    rw [show p = a • f.period + b • g.period from rfl, map_add, map_zsmul, map_zsmul, hf, hg]
    simp
  have hx : p.1 = a * f.period.1 + b * g.period.1 := rfl
  have ht : freeSectorCycleTime p = a * f.width + b * g.width := by
    rw [show p = a • f.period + b • g.period from rfl, map_add, map_zsmul, map_zsmul,
      f.period_time, g.period_time]
    rfl
  have hfp : f.width * p.1 = freeSectorCycleTime p * f.period.1 := by
    rw [hx, ht]
    linear_combination -b * hparallel
  have hgp : g.width * p.1 = freeSectorCycleTime p * g.period.1 := by
    rw [hx, ht]
    linear_combination a * hparallel
  have hflen := f.no_short_parallel_period p hp hpos hfp
  have hglen := g.no_short_parallel_period p hp hpos hgp
  have hflen' : freeSectorCycleTime p ≤ f.width := by
    rw [hd]
    exact Int.le_of_dvd f.width_pos (Int.gcd_dvd_left _ _)
  have hglen' : freeSectorCycleTime p ≤ g.width := by
    rw [hd]
    exact Int.le_of_dvd g.width_pos (Int.gcd_dvd_right _ _)
  have hwidth : f.width = g.width := by omega
  rw [← hwidth] at hparallel
  have hx := mul_left_cancel₀ f.width_pos.ne' hparallel
  have hft := f.period_time
  have hgt := g.period_time
  change f.period.1 - f.period.2 = f.width at hft
  change g.period.1 - g.period.2 = g.width at hgt
  exact Prod.ext hx (by omega)

end FreeSectorLiftedCycle

end

end TiltedIsing.Impl.RG

end
