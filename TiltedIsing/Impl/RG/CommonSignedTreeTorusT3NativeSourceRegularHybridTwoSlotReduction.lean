-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridRestart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridCauchy
import Mathlib.Tactic

/-! # Assembly skeleton of the regular-shell rows for the two-slot hybrid

The regular-shell rows consumed by the assembly, for the two-slot hybrid
`physicalT3NativeHybridTwoSlot`, from its pieces:

* shell `0`: the ONE open input (B), stated exactly as
  `PhysicalT3NativeSourcedUVPreparedDefect` but for the two-slot input
  (`PhysicalT3NativeSourcedUVPreparedDefectTwoSlot`: the centered shell-0
  signed order of the finite-volume UV moment minus the two-slot diagonal
  readout `physicalT3NativeTwoSlotDiag … 0`), together with the proved (A)
  bound for `physicalT3NativeTwoSlotDiag … 0 − bulk` (natively
  `Packet8NativeTrajectoryAt.twoSlotDiag_defect_le` at `j = 0`), analyticity of
  the shell-0 increment on the source ball and `bulk 0 = 0`
  (`physicalT3_twoSlotRegularShellTaylorRows_zero_of_uvPreparedTwoSlot`);
* shells `j ≥ 1`: the one-shell defect `PhysicalT3NativeSourcedShellDefectOf`
  (natively `Packet8NativeTrajectoryAt.twoSlotHybrid_shellDefectOf`) and the
  propagation in restarted form `PhysicalT3NativeSourcedRestartRows`
  (`physicalT3_twoSlotRegularShellTaylorRows_of_shellDefect_of_restartRows`).

Whatever the answer on (B), it enters only through
`PhysicalT3NativeSourcedUVPreparedDefectTwoSlot` (and, at `k = 0`, through the
restarted propagation rows).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51

noncomputable section

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- STATEMENT (not proved here), input (B) for the two-slot hybrid: exactly
`PhysicalT3NativeSourcedUVPreparedDefect` with the two-slot shell-0 input
`physicalT3HybridPreparedTwoSlot … 0 (V 0) (δ 0 X)` in place of the grid order
of the raw family. On the source disc of radius `R`, the centered shell-0
signed order of the finite-volume UV moment `UV X` differs from the centered
shell-0 vacuum series of the two-slot input by at most `M` times the
finite-size factor of shell `0`. -/
@[expose] def PhysicalT3NativeSourcedUVPreparedDefectTwoSlot {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (V : ℕ → JetKernel (physicalNativeShellChart A).shell.p)
    (δ : ℕ → CoefficientRgFiniteSource E → Raw) (R M c : ℝ) : Prop :=
  let s := infraredScale (physicalNativeShellChart A).shell
  let N : ℝ := (T.scale : ℕ)
  let fin X r := physicalT3PreparedVacuumOrder G A u (physicalT3HybridPreparedOf G A u 0 (UV X)) 0 r
  let grid X r := physicalT3PreparedVacuumOrder G A u
    (physicalT3HybridPreparedTwoSlot G A 0 (V 0) (δ 0 X)) 0 r
  ∀ X : CoefficientRgFiniteSource E, ‖X‖ < R →
    ‖(∑' r, (fin X r - fin 0 r)) - ∑' r, (grid X r - grid 0 r)‖ ≤
      M * Real.exp (-c * Real.sqrt (N * s 0))

/-- The shell-0 two-slot hybrid is the centered prepared vacuum series of the
shell-0 prepared interaction of the finite-volume UV moment. -/
theorem physicalT3NativeHybridTwoSlot_zero_zero_eq_prepared {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (V : ℕ → JetKernel (physicalNativeShellChart A).shell.p)
    (δ : ℕ → CoefficientRgFiniteSource E → Raw)
    (bulk : CoefficientRgFiniteSource E → ℂ) (X : CoefficientRgFiniteSource E) :
    physicalT3NativeHybridTwoSlot G A u UV V δ bulk 0 0 X =
      ∑' r, (physicalT3PreparedVacuumOrder G A u (physicalT3HybridPreparedOf G A u 0 (UV X)) 0 r -
        physicalT3PreparedVacuumOrder G A u (physicalT3HybridPreparedOf G A u 0 (UV 0)) 0 r) := by
  unfold physicalT3NativeHybridTwoSlot
  rw [physicalT3NativeHybridOf_zero]
  simp only [physicalT3NativeRegularVacuumOrder_eq_hybrid, physicalT3HybridVacuumOrder_eq_prepared]
  rfl

/-- Under (B) and the (A) bound at shell `0`, the shell-0 two-slot increment is
bounded on the source disc by `M' + M` times the finite-size factor. -/
theorem physicalT3NativeHybridTwoSlot_zero_sub_one_le {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (V : ℕ → JetKernel (physicalNativeShellChart A).shell.p)
    (δ : ℕ → CoefficientRgFiniteSource E → Raw)
    (bulk : CoefficientRgFiniteSource E → ℂ) (R M M' c : ℝ)
    (hUV : PhysicalT3NativeSourcedUVPreparedDefectTwoSlot G A u UV V δ R M' c)
    (hA : ∀ X : CoefficientRgFiniteSource E, ‖X‖ < R →
      ‖physicalT3NativeTwoSlotDiag G A u V δ 0 X - bulk X‖ ≤
        M * Real.exp (-c * Real.sqrt ((T.scale : ℕ) *
          infraredScale (physicalNativeShellChart A).shell 0)))
    (X : CoefficientRgFiniteSource E) (hX : ‖X‖ < R) :
    ‖physicalT3NativeHybridTwoSlot G A u UV V δ bulk 0 0 X -
        physicalT3NativeHybridTwoSlot G A u UV V δ bulk 0 (0 + 1) X‖ ≤
      (M' + M) * ((2 : ℝ) ^ (-((0 : ℕ) : ℝ) / 2) *
        Real.exp (-c * Real.sqrt ((T.scale : ℕ) *
          infraredScale (physicalNativeShellChart A).shell 0))) := by
  have hbulk : physicalT3NativeHybridTwoSlot G A u UV V δ bulk 0 (0 + 1) X = bulk X :=
    physicalT3NativeHybridOf_bulk G A u UV _ bulk 0 X
  rw [physicalT3NativeHybridTwoSlot_zero_zero_eq_prepared, hbulk]
  set e := Real.exp (-c * Real.sqrt ((T.scale : ℕ) *
    infraredScale (physicalNativeShellChart A).shell 0))
  set a := ∑' r, (physicalT3PreparedVacuumOrder G A u
      (physicalT3HybridPreparedOf G A u 0 (UV X)) 0 r -
    physicalT3PreparedVacuumOrder G A u (physicalT3HybridPreparedOf G A u 0 (UV 0)) 0 r)
  have h1 : ‖a - physicalT3NativeTwoSlotDiag G A u V δ 0 X‖ ≤ M' * e := hUV X hX
  have h2 := hA X hX
  have h3 := norm_sub_le_norm_sub_add_norm_sub a (physicalT3NativeTwoSlotDiag G A u V δ 0 X)
    (bulk X)
  have h4 : (2 : ℝ) ^ (-((0 : ℕ) : ℝ) / 2) = 1 := by simp
  rw [h4, one_mul]
  linarith

/-- The two-slot one-shell defect at `j = 0` from (B), the (A) bound,
analyticity of the shell-0 increment on the source disc and `bulk 0 = 0`,
with row ratio `2e·max(M' + M, 1)/R` on every disc of radius `r < R`. -/
theorem physicalT3NativeSourcedShellDefectOf_twoSlot_zero_of_uvPreparedTwoSlot
    {E : Finset CoefficientRgEdge} (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (V : ℕ → JetKernel (physicalNativeShellChart A).shell.p)
    (δ : ℕ → CoefficientRgFiniteSource E → Raw)
    (bulk : CoefficientRgFiniteSource E → ℂ) (R M M' c r : ℝ)
    (hM : 0 ≤ M) (hM' : 0 ≤ M') (hr : 0 ≤ r) (hrR : r < R)
    (hUV : PhysicalT3NativeSourcedUVPreparedDefectTwoSlot G A u UV V δ R M' c)
    (hA : ∀ X : CoefficientRgFiniteSource E, ‖X‖ < R →
      ‖physicalT3NativeTwoSlotDiag G A u V δ 0 X - bulk X‖ ≤
        M * Real.exp (-c * Real.sqrt ((T.scale : ℕ) *
          infraredScale (physicalNativeShellChart A).shell 0)))
    (hAn : ∀ X : CoefficientRgFiniteSource E, ‖X‖ < R →
      AnalyticAt ℂ (fun Y => physicalT3NativeHybridTwoSlot G A u UV V δ bulk 0 0 Y -
        physicalT3NativeHybridTwoSlot G A u UV V δ bulk 0 (0 + 1) Y) X)
    (hbulk : bulk 0 = 0) :
    PhysicalT3NativeSourcedShellDefectOf G A u UV
      (fun k X => physicalT3HybridPreparedTwoSlot G A k (V k) (δ k X)) bulk 0 r
      (2 * Real.exp 1 * max (M' + M) 1 / R) c := by
  have hfactor : 0 ≤ (2 : ℝ) ^ (-((0 : ℕ) : ℝ) / 2) *
      Real.exp (-c * Real.sqrt ((T.scale : ℕ) * infraredScale
        (physicalNativeShellChart A).shell 0)) := by positivity
  refine sourceCauchyTaylorRowsStatement_holds E _ R (M' + M) _ r (by linarith) hfactor hr hrR
    ?_ hAn
    (fun X hX => physicalT3NativeHybridTwoSlot_zero_sub_one_le G A u UV V δ bulk R M M' c hUV hA
      X hX)
  have hb0 : physicalT3NativeHybridTwoSlot G A u UV V δ bulk 0 (0 + 1) 0 = bulk 0 :=
    physicalT3NativeHybridOf_bulk G A u UV _ bulk 0 0
  show physicalT3NativeHybridTwoSlot G A u UV V δ bulk 0 0 0 -
    physicalT3NativeHybridTwoSlot G A u UV V δ bulk 0 (0 + 1) 0 = 0
  rw [physicalT3NativeHybridTwoSlot_zero_zero_eq_prepared, hb0, hbulk]
  simp

/-- **Skeleton, shell `0`.** The consumer's shell-0 rows of the two-slot hybrid
from (B) (`PhysicalT3NativeSourcedUVPreparedDefectTwoSlot`), the (A) bound,
analyticity of the shell-0 increment and `bulk 0 = 0`. -/
theorem physicalT3_twoSlotRegularShellTaylorRows_zero_of_uvPreparedTwoSlot
    (lo b c c' : ℝ) (hlo : 0 < lo) (hc' : 0 < c') (hcc' : c' < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : AdaptedInfraredCutoffData) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
        (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
        {E : Finset CoefficientRgEdge}
        (UV : CoefficientRgFiniteSource E → Algebra G.modes)
        (V : ℕ → JetKernel (physicalNativeShellChart A).shell.p)
        (δ : ℕ → CoefficientRgFiniteSource E → Raw)
        (bulk : CoefficientRgFiniteSource E → ℂ) (R M M' r : ℝ),
        0 ≤ M → 0 ≤ M' → 0 ≤ r → r < R →
        (E.card : ℝ) * (2 * Real.exp 1 * max (M' + M) 1 / R) * r ≤ 1 / 2 →
        let s := infraredScale (physicalNativeShellChart A).shell
        let N : ℝ := (T.scale : ℕ)
        let order X := physicalT3NativeRegularVacuumOrder G A u (UV X) 0
        lo ≤ N * s 0 →
        PhysicalT3NativeSourcedUVPreparedDefectTwoSlot G A u UV V δ R M' c →
        (∀ X : CoefficientRgFiniteSource E, ‖X‖ < R →
          ‖physicalT3NativeTwoSlotDiag G A u V δ 0 X - bulk X‖ ≤
            M * Real.exp (-c * Real.sqrt (N * s 0))) →
        (∀ X : CoefficientRgFiniteSource E, ‖X‖ < R →
          AnalyticAt ℂ (fun Y => physicalT3NativeHybridTwoSlot G A u UV V δ bulk 0 0 Y -
            physicalT3NativeHybridTwoSlot G A u UV V δ bulk 0 (0 + 1) Y) X) →
        bulk 0 = 0 →
        Nonempty (HmsosSampledScalarTaylorRows E r
          (max C 1 * (2 * Real.exp 1 * max (M' + M) 1 / R))
          (dyadicSourceTerm (1 / 2) c' (N * A.shell.dStar.val) 0)
          (fun X => ∑' k, (order X k - order 0 k) - bulk X)) := by
  obtain ⟨C, hC, h⟩ :=
    physicalT3_regularShellTaylorRows_of_sourcedDefectOf_of_propagationOf lo b c c' hlo hc' hcc'
  refine ⟨C, hC, ?_⟩
  intro A T G u E UV V δ bulk R M M' r hM hM' hr hrR hdisc s N order hsize hUV hA hAn hbulk
  have hR : 0 < R := lt_of_le_of_lt hr hrR
  have hL : 0 ≤ 2 * Real.exp 1 * max (M' + M) 1 / R := by positivity
  exact h A G u 0 _ _ hr hL hdisc UV _ bulk hsize
    (physicalT3NativeSourcedShellDefectOf_twoSlot_zero_of_uvPreparedTwoSlot G A u UV V δ bulk
      R M M' c r hM hM' hr hrR hUV hA hAn hbulk)
    (physicalT3NativeSourcedPropagationOf_zero G A u UV _ bulk r _ b c)

/-- **Skeleton, every shell.** The consumer's shell-`j` rows of the two-slot
hybrid from the one-shell defect at `j` and the propagation in restarted
form, given nondegenerate restarted moments. -/
theorem physicalT3_twoSlotRegularShellTaylorRows_of_shellDefect_of_restartRows
    (lo b c c' : ℝ) (hlo : 0 < lo) (hc' : 0 < c') (hcc' : c' < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : AdaptedInfraredCutoffData) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
        (u : (j : ℕ) → KernelState (physicalKernelChart A false) j) (j : ℕ)
        {E : Finset CoefficientRgEdge} (r L : ℝ) (_hr : 0 ≤ r) (_hL : 0 ≤ L)
        (_hdisc : (E.card : ℝ) * L * r ≤ 1 / 2)
        (UV : CoefficientRgFiniteSource E → Algebra G.modes)
        (V : ℕ → JetKernel (physicalNativeShellChart A).shell.p)
        (δ : ℕ → CoefficientRgFiniteSource E → Raw)
        (bulk : CoefficientRgFiniteSource E → ℂ),
        let Pin := fun k X => physicalT3HybridPreparedTwoSlot G A k (V k) (δ k X)
        let s := infraredScale (physicalNativeShellChart A).shell
        let N : ℝ := (T.scale : ℕ)
        let order X := physicalT3NativeRegularVacuumOrder G A u (UV X) j
        lo ≤ N * s j →
        PhysicalT3NativeSourcedShellDefectOf G A u UV Pin bulk j r L c →
        (∀ k < j, ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ r →
          PhysicalT3HybridRestartable G A u UV Pin k X) →
        (∀ k < j, PhysicalT3HybridRestartable G A u UV Pin k 0) →
        PhysicalT3NativeSourcedRestartRows G A u UV Pin j r L b c →
        Nonempty (HmsosSampledScalarTaylorRows E r (max C 1 * L)
          (dyadicSourceTerm (1 / 2) c' (N * A.shell.dStar.val) j)
          (fun X => ∑' k, (order X k - order 0 k) - bulk X)) := by
  obtain ⟨C, hC, h⟩ :=
    physicalT3_regularShellTaylorRows_of_sourcedDefectOf_of_propagationOf lo b c c' hlo hc' hcc'
  refine ⟨C, hC, ?_⟩
  intro A T G u j E r L hr hL hdisc UV V δ bulk Pin s N order hsize hdef hX h0 hRows
  exact h A G u j r L hr hL hdisc UV Pin bulk hsize hdef
    (physicalT3NativeSourcedPropagationOf_of_restartRows G A u UV Pin bulk j r L b c hX h0 hRows)

end

end TiltedIsing.Impl.RG.Packet3

