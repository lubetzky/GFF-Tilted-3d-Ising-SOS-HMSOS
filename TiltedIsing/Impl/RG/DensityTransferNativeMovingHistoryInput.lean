-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeMovingRep
import TiltedIsing.Impl.Reference.PositionShellSectorReadout

/-! # Finite input measures for the mixed per-history estimate -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- A receiving representation of an already rescaled row gives finite
input measures for the weighted history estimate at the incoming radius.
The signed reads at opposite transfers use the same family. -/
theorem NativeMovingMarkedReceivingRep.historyInput
    {window : Window} {κ A : ℝ} {j : ℕ}
    {x : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius window.D) window.L)} {B : ℝ≥0∞}
    (hκ : 0 ≤ κ) (hA : 0 < A) (h : NativeMovingMarkedReceivingRep window κ A j x B) :
    let c := packet7InitialRadius window.D
    let T := c/2*window.L
    let R := ((2 : ℝ)^j)⁻¹
    let Q := nativeReceivingLowModeProjection c window.L j
    let : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
      (mul_pos (packet7InitialRadius_half_pos window.D) window.pos)⟩
    ∃ (J : Fin 2 → Type) (labels : NativePositionWordLabels J)
      (U : ∀ v : J 1, VectorMeasure ((Fin (labels.degree 1 v) ⊕ Fin 1) → ℝ × ℝ) ℂ),
      (∀ v l, (labels.directions 1 v l).length ≤ 2) ∧
      (∀ v, IsFiniteMeasure (U v).variation) ∧
      nativeJetFamilyMass (labels.degree 1) T κ A R R (labels.directions 1) U ≤ B ∧
      ∀ n u, HasSum (fun v => (basis _).coord u (Q (finiteWindowTransferWord
        window (labels.colors 1 v) (labels.directions 1 v) (fun _ => n) (U v))))
        ((basis _).coord u (Q (x n))) := by
  intro c T R Q inst
  obtain ⟨J, labels, U, hDirs, _, hFinite, hMass, hRows⟩ := h
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  rw [nativeJetFamilyMassAt, dite_eq_left inst.out] at hFinite hMass
  refine ⟨J, labels, U, hDirs, fun v => ?_, hMass, hRows⟩
  exact isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ A R R hκ hA hR (labels.positive 1 v)
    (labels.directions 1 v) (U v) ((ENNReal.le_tsum v).trans_lt hFinite)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
