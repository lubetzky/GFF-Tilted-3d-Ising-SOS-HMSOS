-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeMovingRep
import TiltedIsing.Impl.Reference.PositionShellSectorReadout

/-! # Incoming field division of the two moving marked representations -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- Division by the incoming native field factor preserves the
represented moving row and pays for it out of the degree radius. The
engineering and spatial radii both remain the incoming shell scale. -/
theorem NativeMovingMarkedReceivingRep.rescale
    (window : Window) (g : ℂ) (j : ℕ) (κ A ρ : ℝ)
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius window.D / 2 * window.L))]
    (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hρ : 0 < ρ)
    (hReserve : A * Real.sqrt ‖(nativeDivisor window.D g j)⁻¹‖ ≤ ρ)
    (X : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius window.D) window.L)) (B : ℝ≥0∞)
    (hRep : NativeMovingMarkedReceivingRep window κ ρ j X B) :
    NativeMovingMarkedReceivingRep window κ A j
      (fun n => rescaleEven (nativeDivisor window.D g j)⁻¹ (X n)) B := by
  let c := packet7InitialRadius window.D
  let T := c/2*window.L
  let R := ((2 : ℝ)^j)⁻¹
  let ζ := (nativeDivisor window.D g j)⁻¹
  have hp : 0 < R*T := Fact.out
  obtain ⟨J, labels, U, hDirs, hAtoms, hFinite, hMass, hRows⟩ := hRep
  rw [nativeJetFamilyMassAt, dite_eq_left hp] at hFinite hMass
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let finiteRows (v : J 1) : IsFiniteMeasure (U v).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ hρ hR (labels.positive 1 v)
      (labels.directions 1 v) (U v) ((ENNReal.le_tsum v).trans_lt hFinite)
  obtain ⟨hDivMass, hDivRows⟩ := nativeTransfer_dividedMass_and_hasSum_of_rows
    window g j κ A ρ hA hReserve (labels.degree 1) (labels.even 1) (labels.colors 1)
    (labels.directions 1) U X _ le_rfl hRows
  refine ⟨J, labels, fun v => ζ ^ (labels.degree 1 v/2) • U v, hDirs, ?_, ?_, ?_, hDivRows⟩
  · rcases hAtoms with h0 | hAtoms
    · exact Or.inl h0
    · right
      intro v hv
      obtain ⟨a, ha⟩ := hAtoms v hv
      refine ⟨ζ ^ (labels.degree 1 v/2) * a, ?_⟩
      change ζ ^ (labels.degree 1 v/2) • U v = _
      rw [ha, vectorMeasure_smul_dirac]
  · rw [nativeJetFamilyMassAt, dite_eq_left hp]
    exact hDivMass.trans_lt hFinite
  · rw [nativeJetFamilyMassAt, dite_eq_left hp]
    exact hDivMass.trans hMass

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
