-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedBare
public import TiltedIsing.Impl.Reference.GMT17NativePlaneLine
public import TiltedIsing.External.Defs.GMT17PrintedRescaleEven
public import TiltedIsing.External.Defs.GMT17PrintedDressedLine
public import TiltedIsing.External.Defs.GMT17PrintedDressingDefined
public import TiltedIsing.External.Defs.GMT17PrintedLocalQuarticSymbol
public import TiltedIsing.External.Defs.GMT17PrintedLocalQuartic
import Mathlib.Tactic

/-! # Normalized printed endpoint and shell -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory
open scoped BigOperators

/-- Field normalization (6.40), p. 52. At index j = −h the value is
Zₕ. The scale-zero factor is one, as in Proposition 7, p. 46. -/
def fieldNormalization (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => fieldNormalization z j * (1 + z j)

theorem localQuarticSymbol_id (w : ℝ) (k : Fin 4 → Momentum) :
    localQuarticSymbol w id k = (w : ℂ) := by
  have he : (Matrix.of (fun i t : Fin 4 => if id t = i then (1 : ℂ) else 0)) =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i t
    simp [Matrix.one_apply, eq_comm]
  rw [localQuarticSymbol, he, Matrix.det_one, mul_one]

/-- The (s=1) connected expectation with all four legs external in
(6.52), p. 54, carries the normalized quartic endpoint to the outgoing
slow modes. Its conserving readout is the input normalized quartic. -/
theorem localQuartic_jets (j : ℕ) (w : ℝ) : Jets j (localQuartic j w) w 0 := by
  have hq : HasConservingGerm (localQuartic j w 1) id (fun _ => (w : ℂ)) := by
    have he : localQuarticSymbol w id = fun _ => (w : ℂ) :=
      funext (localQuarticSymbol_id w)
    apply hasConservingGerm_torusPairing_of_color (m := (1, 1)) sum_fermiPoint_quartic
      (show Continuous (fun _ : Fin 4 → Momentum => (w : ℂ)) from continuous_const)
    intro q hc
    change torusPairing q (localQuarticSymbol w q.color) = _
    rw [show q.color = id from hc, he]
  have h0 : HasConservingGerm (localQuartic j w 0) (fun _ => 0) (fun _ => 0) := by
    refine ⟨1, one_pos, continuousOn_const, fun q _ _ => ?_⟩
    simp [localQuartic, conservingPairing]
  refine ⟨fun _ => (w : ℂ), fun _ => 0, hq, h0, rfl, ?_⟩
  simpa using (hasDerivAt_const (0 : ℝ) (0 : ℂ))

/-- The linear carry of a nonzero prescribed quartic is detectable on slow
fields. This tests the zero-fast-leg (s=1) term of (6.52), p. 54. -/
theorem localQuartic_exists_probe_of_ne_zero (j : ℕ) {w : ℝ} (hw : w ≠ 0) :
    ∃ q : Probe j 4, localQuartic j w 1 q ≠ 0 := by
  by_contra! h
  have he : localQuartic j w = fun _ _ => 0 := by
    funext d q
    match d with
    | 0 => rfl
    | 1 => exact h q
    | _ + 2 => rfl
  exact hw ((localQuartic_jets j w).unique (he.symm ▸ jets_zero j)).1

/-- The zero-fast-leg contribution of (6.52) is exactly linear in its
prescribed incoming quartic on each outgoing slow test. -/
theorem localQuartic_quartic_linearity {j : ℕ} (w : ℝ) (q : Probe j 4) :
    localQuartic j w 1 q = (w : ℂ) * localQuartic j 1 1 q := by
  simp only [localQuartic, torusPairing, localQuarticSymbol, Complex.ofReal_one, one_mul]
  simp only [mul_assoc, integral_const_mul]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
