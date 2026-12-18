-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridWinding
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridCauchyRows
import Mathlib.Tactic

/-! # Taylor rows of a regular shell defect by Cauchy estimates

Piece (iii) of the sourced one-shell defect. A scalar function of the sources
that vanishes at `0`, is analytic on the open source ball of radius `R` (sup
norm on `CoefficientRgFiniteSource E`) and is bounded there by `M · factor`
has scalar Taylor rows on every smaller disc, with ratio `2e·max(M,1)/R` and
the same common factor. Mathematically: Cauchy's estimate along complex lines
bounds the homogeneous Taylor polynomials by `M·factor·‖X‖^n / R^n`, and
polarization bounds the labelled readouts by `n^n/n! ≤ e^n` times that.
The generic statement `SourceCauchyTaylorRowsStatement` is proved here
(`sourceCauchyTaylorRowsStatement_holds`, from `sourceCauchy_taylorRows`). The
assembly into `PhysicalT3NativeSourcedShellDefect` at `j ≥ 1` is proved
conditional on piece (ii) and on the analyticity of the hybrid increment.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51

noncomputable section

/-- Piece (iii): Taylor rows from analyticity and a uniform bound on a source
ball (Cauchy estimates plus polarization). Proved by
`sourceCauchyTaylorRowsStatement_holds`. -/
@[expose] def SourceCauchyTaylorRowsStatement : Prop :=
  ∀ (E : Finset CoefficientRgEdge) (f : CoefficientRgFiniteSource E → ℂ) (R M factor r : ℝ),
    0 ≤ M → 0 ≤ factor → 0 ≤ r → r < R → f 0 = 0 →
    (∀ X : CoefficientRgFiniteSource E, ‖X‖ < R → AnalyticAt ℂ f X) →
    (∀ X : CoefficientRgFiniteSource E, ‖X‖ < R → ‖f X‖ ≤ M * factor) →
    Nonempty (HmsosSampledScalarTaylorRows E r (2 * Real.exp 1 * max M 1 / R) factor f)

/-- Piece (iii) holds. -/
theorem sourceCauchyTaylorRowsStatement_holds : SourceCauchyTaylorRowsStatement := by
  intro E f R M factor r hM hfac hr hrR hf0 hAn hbd
  classical
  obtain ⟨c, hc, hexp⟩ := sourceCauchy_taylorRows f R M factor r hM hfac hr hrR hf0 hAn hbd
  exact ⟨⟨c, hc, fun A hA => hexp A hA⟩⟩

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- Conditional assembly at `j ≥ 1`: the sourced grid winding statement
(piece (ii)), the Cauchy rows statement (piece (iii)), analyticity of the
hybrid increment on the source ball and `bulk 0 = 0` give the sourced
one-shell defect with row ratio `2e·max(M,1)/R` on every disc of radius
`r < R`. -/
theorem physicalT3NativeSourcedShellDefect_of_gridWinding_of_cauchyRows
    (hCauchy : SourceCauchyTaylorRowsStatement) {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (W : ℕ → CoefficientRgFiniteSource E → Raw)
    (bulk : CoefficientRgFiniteSource E → ℂ) (j : ℕ) (hj : 1 ≤ j) (R M c r : ℝ)
    (hM : 0 ≤ M) (hr : 0 ≤ r) (hrR : r < R)
    (hWind : PhysicalT3NativeSourcedGridWinding G A u W bulk j R M c)
    (hAn : ∀ X : CoefficientRgFiniteSource E, ‖X‖ < R →
      AnalyticAt ℂ (fun Y => physicalT3NativeHybrid G A u UV W bulk j j Y -
        physicalT3NativeHybrid G A u UV W bulk j (j + 1) Y) X)
    (hbulk : bulk 0 = 0) :
    PhysicalT3NativeSourcedShellDefect G A u UV W bulk j r
      (2 * Real.exp 1 * max M 1 / R) c := by
  have hfactor : 0 ≤ (2 : ℝ) ^ (-(j : ℝ) / 2) *
      Real.exp (-c * Real.sqrt ((T.scale : ℕ) * infraredScale
        (physicalNativeShellChart A).shell j)) := by positivity
  refine hCauchy E _ R M _ r hM hfactor hr hrR ?_ hAn
    (fun X hX => physicalT3NativeHybrid_self_sub_succ_le_of_gridWinding G A u UV W bulk j hj
      R M c hWind X hX)
  rw [physicalT3NativeHybrid_self_eq_grid G A u UV W bulk j hj, physicalT3NativeHybrid_bulk,
    hbulk]
  simp

/-- The assembly at `j ≥ 1` with piece (iii) discharged: piece (ii), analyticity
of the hybrid increment on the source ball and `bulk 0 = 0` give the sourced
one-shell defect with row ratio `2e·max(M,1)/R` on every disc of radius
`r < R`. -/
theorem physicalT3NativeSourcedShellDefect_of_gridWinding_of_analytic
    {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (W : ℕ → CoefficientRgFiniteSource E → Raw)
    (bulk : CoefficientRgFiniteSource E → ℂ) (j : ℕ) (hj : 1 ≤ j) (R M c r : ℝ)
    (hM : 0 ≤ M) (hr : 0 ≤ r) (hrR : r < R)
    (hWind : PhysicalT3NativeSourcedGridWinding G A u W bulk j R M c)
    (hAn : ∀ X : CoefficientRgFiniteSource E, ‖X‖ < R →
      AnalyticAt ℂ (fun Y => physicalT3NativeHybrid G A u UV W bulk j j Y -
        physicalT3NativeHybrid G A u UV W bulk j (j + 1) Y) X)
    (hbulk : bulk 0 = 0) :
    PhysicalT3NativeSourcedShellDefect G A u UV W bulk j r
      (2 * Real.exp 1 * max M 1 / R) c :=
  physicalT3NativeSourcedShellDefect_of_gridWinding_of_cauchyRows G A u
    sourceCauchyTaylorRowsStatement_holds UV W bulk j hj R M c r hM hr hrR hWind hAn hbulk

end

end TiltedIsing.Impl.RG.Packet3

