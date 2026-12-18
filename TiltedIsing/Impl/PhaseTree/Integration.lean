-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.PhaseTree.Cochain
import Mathlib.Tactic

/-!
# Integration of binary cochains on the integer lattice

Integer-line integrals toggle at each marked bond. The square condition
allows these integrals to be combined along a canonical three-coordinate path.
-/

public section

namespace TiltedIsing.Impl

/-- The binary integral along a nonnegative integer segment. -/
@[expose] def natIntegral (g : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => natIntegral g n ^^ g n

/-- The binary integral from zero to an arbitrary integer. -/
@[expose] def lineIntegral (g : ℤ → Bool) : ℤ → Bool
  | .ofNat n => natIntegral (fun k ↦ g k) n
  | .negSucc n => natIntegral (fun k ↦ g (-(k : ℤ) - 1)) (n + 1)

/-- The integral is zero at its starting point. -/
theorem lineIntegral_zero (g : ℤ → Bool) : lineIntegral g 0 = false := rfl

/-- The integral changes across exactly the prescribed bond. -/
theorem lineIntegral_step (g : ℤ → Bool) (z : ℤ) :
    lineIntegral g (z + 1) = (lineIntegral g z ^^ g z) := by
  cases z with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero => simp [lineIntegral, natIntegral]
    | succ n =>
      have he : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      rw [he]
      simp only [lineIntegral, natIntegral]
      have hz : -(↑(n + 1) : ℤ) - 1 = Int.negSucc (n + 1) := by omega
      rw [hz, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- A binary square identity, written as a difference of its two parallel edges. -/
theorem xor_difference_identity (a b c d : Bool) (h : ((a ^^ b) ^^ (c ^^ d)) = false) :
    (a ^^ c) = (b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- Parallel line integrals differ by the integral of their pointwise difference. -/
theorem lineIntegral_difference (g h f : ℤ → Bool)
    (hs : ∀ z, (g z ^^ h z) = (f z ^^ f (z + 1))) (z : ℤ) :
    (lineIntegral g z ^^ lineIntegral h z) = (f 0 ^^ f z) := by
  have hk : ∀ z, ((lineIntegral g z ^^ lineIntegral h z) ^^ f z) =
      ((lineIntegral g (z + 1) ^^ lineIntegral h (z + 1)) ^^ f (z + 1)) := by
    intro z
    rw [lineIntegral_step, lineIntegral_step]
    have hh := hs z
    cases hg : g z <;> cases hh' : h z <;> cases hf : f z <;> cases hf' : f (z + 1) <;>
      cases hi : lineIntegral g z <;> cases hi' : lineIntegral h z <;> simp_all
  have he := integer_line_eq
    (fun z ↦ (lineIntegral g z ^^ lineIntegral h z) ^^ f z) hk z
  rw [lineIntegral_zero, lineIntegral_zero] at he
  cases hf : f 0 <;> cases hf' : f z <;>
    cases hi : lineIntegral g z <;> cases hi' : lineIntegral h z <;> simp_all

/-- The same parallel-line identity, solved for the first integral. -/
theorem lineIntegral_change (g h f : ℤ → Bool)
    (hs : ∀ z, (g z ^^ h z) = (f z ^^ f (z + 1))) (z : ℤ) :
    lineIntegral g z = ((lineIntegral h z ^^ f 0) ^^ f z) := by
  have he := lineIntegral_difference g h f hs z
  cases hg : lineIntegral g z <;> cases hh : lineIntegral h z <;>
    cases hf : f 0 <;> cases hf' : f z <;> simp_all

/-- Integration along the canonical path: first the first coordinate, then the
second, then the third. -/
@[expose] def staircaseIntegral (g : (ℤ × ℤ × ℤ) → Fin 3 → Bool)
    (c : ℤ × ℤ × ℤ) : Bool :=
  (lineIntegral (fun k ↦ g (k, 0, 0) 0) c.1 ^^
    lineIntegral (fun k ↦ g (c.1, k, 0) 1) c.2.1) ^^
    lineIntegral (fun k ↦ g (c.1, c.2.1, k) 2) c.2.2

/-- Cancellation of the two intermediate increments of a staircase. -/
theorem xor_staircase_identity (a b c d e f : Bool) :
    (((a ^^ d) ^^ ((b ^^ d) ^^ e)) ^^ ((c ^^ e) ^^ f)) = (((a ^^ b) ^^ c) ^^ f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

/-- Cancellation of the intermediate increment for a two-coordinate staircase. -/
theorem xor_staircase_short (a b c d e : Bool) :
    ((a ^^ (b ^^ d)) ^^ ((c ^^ d) ^^ e)) = (((a ^^ b) ^^ c) ^^ e) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

/-- The elementary-square condition makes the canonical integral have the
prescribed increment across every face. -/
theorem staircaseIntegral_step (g : (ℤ × ℤ × ℤ) → Fin 3 → Bool)
    (hs : ∀ c (i j : Fin 3), i ≠ j →
      ((g c i ^^ g c j) ^^ (g (c + unitVec j) i ^^ g (c + unitVec i) j)) = false)
    (c : ℤ × ℤ × ℤ) (i : Fin 3) :
    staircaseIntegral g (c + unitVec i) = (staircaseIntegral g c ^^ g c i) := by
  have parallel (c : ℤ × ℤ × ℤ) (i j : Fin 3) (hij : i ≠ j) :
      (g (c + unitVec i) j ^^ g c j) = (g c i ^^ g (c + unitVec j) i) := by
    have he := xor_difference_identity _ _ _ _ (hs c i j hij)
    rw [Bool.xor_comm]
    exact he.symm
  obtain ⟨x, y, z⟩ := c
  fin_cases i
  · have hy := lineIntegral_change
      (fun k ↦ g (x + 1, k, 0) 1) (fun k ↦ g (x, k, 0) 1)
      (fun k ↦ g (x, k, 0) 0)
      (fun k ↦ by simpa [unitVec] using parallel (x, k, 0) 0 1 (by decide)) y
    have hz := lineIntegral_change
      (fun k ↦ g (x + 1, y, k) 2) (fun k ↦ g (x, y, k) 2)
      (fun k ↦ g (x, y, k) 0)
      (fun k ↦ by simpa [unitVec] using parallel (x, y, k) 0 2 (by decide)) z
    simp only [unitVec]
    simp
    change staircaseIntegral g (x + 1, y, z) = (staircaseIntegral g (x, y, z) ^^ g (x, y, z) 0)
    dsimp only [staircaseIntegral]
    rw [lineIntegral_step, hy, hz]
    exact xor_staircase_identity _ _ _ _ _ _
  · have hz := lineIntegral_change
      (fun k ↦ g (x, y + 1, k) 2) (fun k ↦ g (x, y, k) 2)
      (fun k ↦ g (x, y, k) 1)
      (fun k ↦ by simpa [unitVec] using parallel (x, y, k) 1 2 (by decide)) z
    simp only [unitVec]
    simp
    change staircaseIntegral g (x, y + 1, z) = (staircaseIntegral g (x, y, z) ^^ g (x, y, z) 1)
    dsimp only [staircaseIntegral]
    rw [lineIntegral_step, hz]
    exact xor_staircase_short _ _ _ _ _
  · simp only [unitVec]
    simp
    change staircaseIntegral g (x, y, z + 1) = (staircaseIntegral g (x, y, z) ^^ g (x, y, z) 2)
    dsimp only [staircaseIntegral]
    rw [lineIntegral_step]
    simp only [Bool.xor_assoc]

end TiltedIsing.Impl
