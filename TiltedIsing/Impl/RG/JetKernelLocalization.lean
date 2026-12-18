-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLocalSymbols
import Mathlib.Tactic

/-!
# Local endpoints and the source readout

§5.4.1 [`sec:infrared-scales`]. `localReadout` reads the
constant and momentum derivative of the same-flavor quadratic symbol,
and the constant quartic symbol, exactly as prescribed by the source.

The white-leg slope coefficient of `localize` is **+i v**. The white
phase is `exp(-i q·x)`, so its derivative multiplier is `-i q`.
Consequently the product is `v q`; choosing `-i v` would give `-v q`
and would fail the exact round-trip identity. No readout sign is changed.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Dimensionless local coefficients, with quadratic constant s ν. -/
structure JetLocalCoefficients where
  nu : Fin 2 → ℂ
  slope : Fin 2 → Fin 2 → ℂ
  quartic : ℂ

/-- The actual unpinned local endpoint kernel. -/
@[expose] noncomputable def JetKernel.localize (p : Fin 2 → ℝ × ℝ)
    (s : ℝ) (l : JetLocalCoefficients) : JetKernel p :=
  ((JetKernel.finSum fun w : Fin 2 =>
      jetLocalQuadratic p w JetMultiIndex.zero ((s : ℂ) * l.nu w)).add
    (JetKernel.finSum fun wa : Fin 2 × Fin 2 =>
      jetLocalQuadratic p wa.1 (JetMultiIndex.unit wa.2) (Complex.I * l.slope wa.1 wa.2))).add
    (jetLocalQuartic p l.quartic)

/-- The coordinate direction in the quasi-momentum plane. -/
@[expose] def jetMomentumBasis (a : Fin 2) : ℝ × ℝ :=
  if a = 0 then (1, 0) else (0, 1)

/-- The local readout is defined from symbol jets, without a changed
white-leg convention. Scale s converts the constant to dimensionless ν. -/
@[expose] noncomputable def JetKernel.localReadout {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (s : ℝ) : JetLocalCoefficients where
  nu w := K.symbol 1 (jetQuadraticLabels w) 0 / (s : ℂ)
  slope w a := deriv (fun t : ℝ =>
    K.symbol 1 (jetQuadraticLabels w) (fun _ => t • jetMomentumBasis a)) 0
  quartic := K.symbol 3 id 0

/-- Local endpoints have exact on-site support. -/
theorem JetKernel.localize_isOnsite (p : Fin 2 → ℝ × ℝ) (s : ℝ)
    (l : JetLocalCoefficients) : (JetKernel.localize p s l).IsOnsite := by
  apply JetKernel.IsOnsite.add
  · apply JetKernel.IsOnsite.add
    · apply JetKernel.IsOnsite.finSum
      intro w
      exact JetKernel.onsite_isOnsite _ _ _ _ _ _ _ _
    · apply JetKernel.IsOnsite.finSum
      intro wa
      exact JetKernel.onsite_isOnsite _ _ _ _ _ _ _ _
  · exact JetKernel.onsite_isOnsite _ _ _ _ _ _ _ _

end TiltedIsing.Impl.RG
