-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSourceScale

/-! # Auxiliary source table for the small-momentum comparison -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Remove the mixed-flavour local insertions from the prescribed table.
The initial endpoint and ordinary history still come from the supplied run.
In the paper the localized one-source mass bilinear drops out after finitely many shells for
sources with Fourier support in the ball `U`, by momentum conservation (§5.7.1 [`sec:sharp-source-flow`]);
here the mixed-flavour entries of the table are set to zero. -/
@[expose] noncomputable def Item5PrescribedExpansion.withoutLocalMass {D : KernelChart}
    (Y : Item5PrescribedExpansion D) : Item5PrescribedExpansion D :=
  { Y with source := fun j e v u => if v = u then Y.source j e v u else 0 }

@[simp] theorem Item5PrescribedExpansion.withoutLocalMass_source_diag {D : KernelChart}
    (Y : Item5PrescribedExpansion D) (j : ℕ) (e : CoefficientRgEdge) (v : Fin 2) :
    Y.withoutLocalMass.source j e v v = Y.source j e v v := ite_eq_left rfl

theorem Item5PrescribedExpansion.withoutLocalMass_source_of_ne {D : KernelChart}
    (Y : Item5PrescribedExpansion D) (j : ℕ) (e : CoefficientRgEdge) {v u : Fin 2} (h : v ≠ u) :
    Y.withoutLocalMass.source j e v u = 0 := ite_eq_right h

/-- The first connected output uses the initial endpoint, before the
prescribed local source table enters the recursion. -/
theorem Item5PrescribedExpansion.withoutLocalMass_connectedOutput_zero {D : KernelChart}
    (Y : Item5PrescribedExpansion D) :
    Y.withoutLocalMass.connectedOutput 0 = Y.connectedOutput 0 := by
  have hPrepared : Y.withoutLocalMass.toPrimitive.sourcePrepared 0 =
      Y.toPrimitive.sourcePrepared 0 := by
    funext e
    cases e with
    | nil => rfl
    | cons e es =>
      simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput,
        ne_eq, not_true_eq_false, false_and, ite_false]
      rfl
  unfold Item5PrescribedExpansion.connectedOutput
  rw [hPrepared]
  rfl

end TiltedIsing.Impl.RG.Packet3
