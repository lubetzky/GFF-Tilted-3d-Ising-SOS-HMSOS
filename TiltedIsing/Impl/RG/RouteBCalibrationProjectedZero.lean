-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBLocalMassProjection
public import TiltedIsing.Impl.RG.RouteBAllOrderSourceScale

/-! # The shell-zero read of the projected physical expansion -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- At shell zero both expansions read the same initial endpoint. Hence
removing local mass terms preserves the signed ordered sum at every
positive source order, including its factorial and inverse source units. -/
theorem Item5PrescribedExpansion.withoutLocalMass_routeBAllOrder_hasSum_zero
    {D : KernelChart} (Y : Item5PrescribedExpansion D)
    {m : ℕ} (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (ell : ℝ) {z : ℂ}
    (h : HasSum (fun e : Fin (m + 1) → CoefficientRgEdge =>
      ((m + 1).factorial : ℂ) * (((ell ^ (m + 1))⁻¹ : ℝ) : ℂ) *
        (Y.routeBAllOrderScale ell).connectedOutput 0 (List.ofFn e) 0 Fin.elim0 Fin.elim0 *
          ∏ i, A i (e i)) z) :
    HasSum (fun e : Fin (m + 1) → CoefficientRgEdge =>
      ((m + 1).factorial : ℂ) * (((ell ^ (m + 1))⁻¹ : ℝ) : ℂ) *
        (Y.withoutLocalMass.routeBAllOrderScale ell).connectedOutput 0
          (List.ofFn e) 0 Fin.elim0 Fin.elim0 * ∏ i, A i (e i)) z := by
  refine h.congr_fun fun e => ?_
  have he : List.ofFn e ≠ [] := by simp [List.ofFn_succ]
  rw [Y.routeBAllOrderScale_connectedOutput ell 0 _ he,
    Y.withoutLocalMass.routeBAllOrderScale_connectedOutput ell 0 _ he,
    Y.withoutLocalMass_connectedOutput_zero]

end TiltedIsing.Impl.RG.Packet3
end
