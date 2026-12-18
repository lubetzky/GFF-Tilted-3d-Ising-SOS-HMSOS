-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTrajectory
import Mathlib.Tactic

/-! # The second printed readout with the explicit quartic carry -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The second shell in (6.52)–(6.53), p. 54, with its actual incoming
kinetic ratio and the normalized all-slow quartic of (6.47), p. 53,
removed from the sum over the other trees. Both produced jets are
those of the entire successor. The difference of the normalized
quartics uses the outgoing square divisor from (6.49), p. 54. -/
theorem HasPrintedTrajectory.second_readout {a w} (h : HasPrintedTrajectory a w) :
    ∃ (U₁ : Action 1) (U₂ : Action 2) (ell₁ z₁ ell₂ z₂ : ℝ),
      Step a 0 (fun _ => (bareCoordinate a, 0)) U₁ ∧
      Jets 1 U₁ ell₁ z₁ ∧ w 1 = ell₁ / (1 + z₁)^2 ∧
      (let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w 1, z₁)]
       ∀ d q, ∃ t : ShellTree 1 → ℂ,
         (∀ τ, TreeValue a 1 s d (Sum.inr τ) q (t τ)) ∧
         HasSum t (U₂ d q - localQuartic 2 (w 1) d q)) ∧
      Jets 2 U₂ ell₂ z₂ ∧ 1 + z₂ ≠ 0 ∧
      w 2 - w 1 = ((ell₂ - w 1) - w 1 * (2 * z₂ + z₂^2)) / (1 + z₂)^2 := by
  obtain ⟨V, ell, z, h0, h⟩ := h
  obtain ⟨he, hz⟩ := printed_initial_jets h0 (h 0).1
  have hw : w 0 = bareCoordinate a := by
    rw [(h 0).2.2.1, he, hz]
    simp
  have hs₀ : (fun i : Fin 1 => (w i.val, z i.val)) = fun _ => (bareCoordinate a, 0) := by
    funext i
    fin_cases i
    exact Prod.ext hw hz
  have hs₁ : (fun i : Fin 2 => (w i.val, z i.val)) =
      ![(bareCoordinate a, 0), (w 1, z 1)] := by
    funext i
    fin_cases i
    · exact Prod.ext hw hz
    · rfl
  refine ⟨V 1, V 2, ell 1, z 1, ell 2, z 2, hs₀ ▸ (h 0).2.2.2,
    (h 1).1, (h 1).2.2.1, ?_, (h 2).1, (h 2).2.1, ?_⟩
  · have hc := Step.inner_iff_explicit_carry.mp (h 1).2.2.2
    rw [hs₁] at hc
    exact hc
  · rw [(h 2).2.2.1]
    field_simp [(h 2).2.1]
    ring

end TiltedIsing.Impl.Reference.GMT17Printed
