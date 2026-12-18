-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3NativeRun
import Mathlib.Tactic

/-! # The direct carry and reflection of the native run -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The divisor used on entering native step `j`, at complex coupling. -/
@[expose] noncomputable def nativeDivisor (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) : ℂ :=
  1 + (packet7C3Parameters D).scalarRatio (limitLocalValues (packet7InitialRadius D)
    (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g j))

/-- Between outgoing depths `j` and `j+1` the direct carry divides
by the divisor at native step `j+1`. -/
@[expose] noncomputable def nativeCarry (D : AdaptedInfraredCutoffData) (j : ℕ) (g : ℂ) : ℂ :=
  (nativeDivisor D g (j + 1))⁻¹

theorem nativeField_zero (D : AdaptedInfraredCutoffData) (g : ℝ) :
    packet7C3Field D g 0 = 1 := by
  simp [packet7C3Field, gmt20NativeField, packet7C3_bareField_eq_one]

theorem nativeField_succ (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) :
    packet7C3Field D g (j + 1) = packet7C3Field D g j * nativeDivisor D g j := by
  simp [packet7C3Field, gmt20NativeField, nativeDivisor, Finset.prod_range_succ, mul_assoc]

/-- Positivity of the native field follows from the bare field and the
real near-identity divisions on the same run. -/
theorem nativeField_pos_of_divisors {D : AdaptedInfraredCutoffData} {g : ℝ}
    (hdiv : ∀ j, (nativeDivisor D g j).im = 0 ∧ ‖nativeDivisor D g j - 1‖ < 1) :
    ∀ j, 0 < (packet7C3Field D g j).re ∧ (packet7C3Field D g j).im = 0 := by
  intro j
  induction j with
  | zero => simp [nativeField_zero]
  | succ j ih =>
    obtain ⟨him, hnorm⟩ := hdiv j
    have hre : 0 < (nativeDivisor D g j).re := by
      have ht := (Complex.abs_re_le_norm (nativeDivisor D g j - 1)).trans_lt hnorm
      rw [Complex.sub_re, Complex.one_re, abs_lt] at ht
      linarith [ht.1]
    rw [nativeField_succ, Complex.mul_re, Complex.mul_im, ih.2, him]
    simpa using mul_pos ih.1 hre

/-- The two reflected antiperiodic modes have the same radius. The reflection
sends the readout mode `(0,0)` to `(-1,0)`. -/
theorem adaptedMode_reflect_fst (L : ℝ) (n : ℤ × ℤ) :
    adaptedMode L (-n.1 - 1, n.2) = (-(adaptedMode L n).1, (adaptedMode L n).2) := by
  ext
  · simp only [adaptedMode, Int.cast_sub, Int.cast_neg, Int.cast_one]
    ring
  · rfl

/-- At fixed chirality the adapted reflection conjugates the symbol. -/
theorem dispersion_reflect_fst (P : GMT20Parameters) (w : ℤˣ) (L : ℝ) (n : ℤ × ℤ) :
    P.dispersion w (P.modeMomentum L (-n.1 - 1, n.2)) =
      star (P.dispersion w (P.modeMomentum L n)) := by
  simp only [modeMomentum, dispersion_chart, adaptedMode_reflect_fst]
  simp

/-- Radiality of the regulator gives equality at the reflected antiperiodic modes. -/
theorem irCutoff_reflect_fst (P : GMT20Parameters) (c L : ℝ) (j : ℕ) (n : ℤ × ℤ) :
    P.irCutoff c j (adaptedMode L (-n.1 - 1, n.2)) =
      P.irCutoff c j (adaptedMode L n) := by
  rw [adaptedMode_reflect_fst]
  simp [irCutoff, planeNorm]

end TiltedIsing.Impl.Reference.Packet7R1
