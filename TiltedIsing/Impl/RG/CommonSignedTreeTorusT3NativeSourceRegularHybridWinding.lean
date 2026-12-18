-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridChart
import Mathlib.Tactic

/-! # The sourced grid winding statement of a regular shell

Piece (ii) of the sourced one-shell defect. By piece (i)
(`physicalT3PreparedVacuumOrder_hybridPrepared_eq_grid`) the hybrid at its
diagonal index `k = j ≥ 1` is the centered scalar grid contraction series of
the periodized raw input `W j X` with the covariance of torus shell `j`
(`physicalT3NativeHybrid_self_eq_grid`). Piece (ii) is the pointwise winding
bound of this series against the bulk shell term on a source disc: the sourced
analogue of `lastMode_physicalSampledShell_sub_bulkStep_winding_le`. It is
STATED here (`PhysicalT3NativeSourcedGridWinding`), not proved; its
consequence for the hybrid increment is proved
(`physicalT3NativeHybrid_self_sub_succ_le_of_gridWinding`).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51

noncomputable section

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- The scalar grid contraction coefficient of order `r` of the periodized raw
input `W` with the covariance of hybrid shell `j`. -/
@[expose] def physicalT3HybridGridOrder (W : Raw) (j r : ℕ) : ℂ :=
  grassmannScalarPart G.modes (finiteVolumeBBFGridLogCoefficient
    (physicalT3HybridCovariance G A u j) LinearMap.id
    ((physicalKernelGrid G A).periodizedSource j W) r)

/-- At its diagonal index `j ≥ 1` the hybrid is the centered scalar grid
contraction series of the periodized raw input of shell `j`. -/
theorem physicalT3NativeHybrid_self_eq_grid {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (W : ℕ → CoefficientRgFiniteSource E → Raw)
    (bulk : CoefficientRgFiniteSource E → ℂ) (j : ℕ) (hj : 1 ≤ j)
    (X : CoefficientRgFiniteSource E) :
    physicalT3NativeHybrid G A u UV W bulk j j X =
      ∑' r, (physicalT3HybridGridOrder G A u (W j X) j r -
        physicalT3HybridGridOrder G A u (W j 0) j r) := by
  have hj0 : j ≠ 0 := by omega
  simp only [physicalT3NativeHybrid, hj0, le_refl, ↓reduceIte, physicalT3HybridOrderFrom,
    physicalT3PreparedVacuumOrder_hybridPrepared_eq_grid]
  rfl

/-- STATEMENT (not proved here), piece (ii). The sourced grid winding bound of
regular shell `j ≥ 1` on the source disc of radius `R`: the centered scalar
grid contraction series of the periodized raw input `W j X` with the
covariance of torus shell `j` is summable, and differs from the bulk shell
term `bulk X` by at most `M` times the finite-size factor of shell `j`
(the factor of `PhysicalT3NativeSourcedShellDefect`). On the native route
`W := T.hybridField`, `bulk := T.shellSource j`, which is
`sourceRGSourceOnlyIncrement (sourceRGPairing T.native T.shells j)` of the
same raw input (`shellSource_eq_hybridField`), and the covariance is the grid
covariance of `T.shells j` (`nativeHybridCovariance_eq_shells`). -/
@[expose] def PhysicalT3NativeSourcedGridWinding {E : Finset CoefficientRgEdge}
    (W : ℕ → CoefficientRgFiniteSource E → Raw)
    (bulk : CoefficientRgFiniteSource E → ℂ) (j : ℕ) (R M c : ℝ) : Prop :=
  let s := infraredScale (physicalNativeShellChart A).shell
  let N : ℝ := (T.scale : ℕ)
  let grid X r := physicalT3HybridGridOrder G A u (W j X) j r
  ∀ X : CoefficientRgFiniteSource E, ‖X‖ < R →
    Summable (fun r => grid X r - grid 0 r) ∧
    ‖(∑' r, (grid X r - grid 0 r)) - bulk X‖ ≤
      M * ((2 : ℝ) ^ (-(j : ℝ) / 2) * Real.exp (-c * Real.sqrt (N * s j)))

/-- Under the grid winding statement the hybrid increment at the diagonal
index `j ≥ 1` is bounded on the source disc by `M` times the finite-size
factor of shell `j`. -/
theorem physicalT3NativeHybrid_self_sub_succ_le_of_gridWinding {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (W : ℕ → CoefficientRgFiniteSource E → Raw)
    (bulk : CoefficientRgFiniteSource E → ℂ) (j : ℕ) (hj : 1 ≤ j) (R M c : ℝ)
    (hWind : PhysicalT3NativeSourcedGridWinding G A u W bulk j R M c)
    (X : CoefficientRgFiniteSource E) (hX : ‖X‖ < R) :
    ‖physicalT3NativeHybrid G A u UV W bulk j j X -
        physicalT3NativeHybrid G A u UV W bulk j (j + 1) X‖ ≤
      M * ((2 : ℝ) ^ (-(j : ℝ) / 2) *
        Real.exp (-c * Real.sqrt ((T.scale : ℕ) * infraredScale
          (physicalNativeShellChart A).shell j))) := by
  rw [physicalT3NativeHybrid_self_eq_grid G A u UV W bulk j hj,
    physicalT3NativeHybrid_bulk]
  exact (hWind X hX).2

end

end TiltedIsing.Impl.RG.Packet3

