-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputNonlinearShell
public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputShellNative
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellIncrement

/-! # The finite native shell increment on pinned children -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG MeasureTheory
open scoped BigOperators

/-- The connected increment on specified pinned children, with the empty
unary band subtracted on the same carrier. -/
@[expose] noncomputable def nativeUVC3PinnedInputShellIncrement
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M h : ℕ) (K : NativeUVC3PinnedCoefficients)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q) : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ :=
  (nativeUVC3PinnedInputShellArity (r := r) L hL M (h : ℤ) (h+1 : ℕ) 1 K χ u α j -
    nativeUVC3PinnedInputShellArity (r := r) L hL M (h+1 : ℕ) (h+1 : ℕ) 1 K χ u α j) +
  nativeUVC3PinnedInputNonlinearShell (r := r) L hL M (h+1) K χ u α j

/-- On the native torus children the increment is the signed difference
of the native lower and upper coefficients. -/
theorem nativeUVC3TopCoefficient_sub_eq_pinnedInputShellIncrement
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L a : ℝ) [Fact (0 < L)] (hL : 0 < L) (ha : 0 < a) (hside : 1 ≤ L)
    (hv : Continuous (nativeUVTorusPotential L a hL ha))
    (top : NativeUVC3TopDilation) (M h : ℕ) (hM : h < M)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q) :
    nativeUVC3TopCoefficient L a hL ha top h M r χ α j -
      nativeUVC3TopCoefficient L a hL ha top (h+1) M r χ α j =
      nativeUVC3PinnedInputShellIncrement (r := r) L hL M h
        (nativeUVC3PinnedTorusInputs L a hL ha top (h+1) M) χ u α j := by
  have H := nativeUVC3TopCoefficient_shellIncrement_eq (r := r)
    L a hL ha hside top M (h+1) (by omega) (by omega) hv χ u α j
  dsimp only at H
  simp only [Nat.add_sub_cancel] at H
  rw [H]
  unfold nativeUVC3PinnedInputShellIncrement nativeUVC3TopNonlinearShellCoefficient
    nativeUVC3PinnedInputNonlinearShell
  simp only [nativeUVC3TopShellArityCoefficient_eq_pinnedInputShellArity L a hL ha hv top]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

end TiltedIsing.Impl.Reference
