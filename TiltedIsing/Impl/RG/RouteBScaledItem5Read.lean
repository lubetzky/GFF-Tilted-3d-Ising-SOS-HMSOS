-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSourceScale
public import TiltedIsing.Impl.RG.MarkedBudgetItem5RouteB

/-! # Common source rescaling in the two Item 5 readouts -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Height

/-- Restoring the two source slots after a positive rescaling keeps the
convergent Fourier read at its original value, for either expansion. -/
theorem p180Item5Read_routeBScale_of_read {D : KernelChart}
    (X : Item5PrescribedExpansion D) {ell : ℝ} (hell : 0 < ell)
    {j : ℕ} {i t : Fin 3} {p : ReferenceSamplingPlane} {u : ℂ}
    (h : p180Item5Read 1 X j i t p u) :
    p180Item5Read (((ell : ℂ) ^ 2)⁻¹) (X.routeBScale ell) j i t p u := by
  unfold p180Item5Read at h ⊢
  refine h.congr_fun fun z => ?_
  have hWord : List.ofFn (![(0, i), (-z, t)] : Fin 2 → CoefficientRgEdge) =
      [(0, i), (-z, t)] := by simp [List.ofFn_succ]
  simp only [p180Item5Pair, Matrix.cons_val_zero, Matrix.cons_val_one,
    hWord, one_mul, X.routeBScale_restore_pair hell]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
