-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferDividedRows
public import TiltedIsing.Impl.RG.DensityTransferNativeMovingMask
public import TiltedIsing.Impl.RG.DensityTransferNativeMovingShell
public import TiltedIsing.Impl.Reference.NativeMarkedReceivingRep
import TiltedIsing.Impl.Reference.PositionShellSectorReadout

/-! # The incoming mass invariant for a moving marked row -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- One family of coefficient measures represents every Fourier
transfer of the marked row on the receiving mask. Its weighted mass
uses the incoming depth and the same ordered fields as the readout. -/
@[expose] def NativeMovingMarkedReceivingRep (window : Window) (κ ρ : ℝ) (j : ℕ)
    (x : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius window.D) window.L)) (massCap : ℝ≥0∞) : Prop :=
  let c := packet7InitialRadius window.D
  let T := c/2*window.L
  let R := ((2 : ℝ)^j)⁻¹
  let Q := nativeReceivingLowModeProjection c window.L j
  ∃ (J : Fin 2 → Type) (labels : NativePositionWordLabels J)
    (U : ∀ v : J 1, VectorMeasure ((Fin (labels.degree 1 v) ⊕ Fin 1) → ℝ × ℝ) ℂ),
    (∀ v l, (labels.directions 1 v l).length ≤ 2) ∧
    (j = 0 ∨ ∀ v, ¬NativePositionIrrelevantLabel labels 1 v →
      ∃ γ, U v = VectorMeasure.dirac 0 γ) ∧
    let mass := nativeJetFamilyMassAt (labels.degree 1) T κ ρ R R (labels.directions 1) U
    mass < ⊤ ∧ mass ≤ massCap ∧
    ∀ n u, HasSum (fun v => (basis _).coord u (Q (finiteWindowTransferWord
      window (labels.colors 1 v) (labels.directions 1 v) (fun _ => n) (U v))))
      ((basis _).coord u (Q (x n)))

/-- A moving representation retains its labels under a larger cap. -/
theorem NativeMovingMarkedReceivingRep.mono {window : Window} {κ ρ : ℝ} {j : ℕ}
    {x : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius window.D) window.L)} {A B : ℝ≥0∞}
    (h : NativeMovingMarkedReceivingRep window κ ρ j x A) (hAB : A ≤ B) :
    NativeMovingMarkedReceivingRep window κ ρ j x B := by
  obtain ⟨I, labels, U, hDirs, hAtoms, hFin, hMass, hRead⟩ := h
  exact ⟨I, labels, U, hDirs, hAtoms, hFin, hMass.trans hAB, hRead⟩

/-- The moving representation supplies divided input measures at the
two equal incoming radii used by the weighted mixed history estimate. -/
theorem nativeMovingMarkedReceivingRep_dividedRows
    (window : Window) (g : ℂ) (j : ℕ) (κ A ρ : ℝ)
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius window.D / 2 * window.L))]
    (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hρ : 0 < ρ)
    (hReserve : A * Real.sqrt ‖(nativeDivisor window.D g j)⁻¹‖ ≤ ρ)
    (X : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius window.D) window.L)) (B : ℝ≥0∞)
    (hRep : NativeMovingMarkedReceivingRep window κ ρ j X B) :
    let c := packet7InitialRadius window.D
    let T := c/2*window.L
    let R := ((2 : ℝ)^j)⁻¹
    let Q := nativeReceivingLowModeProjection c window.L j
    let ζ := (nativeDivisor window.D g j)⁻¹
    ∃ (J : Fin 2 → Type) (labels : NativePositionWordLabels J)
      (U : ∀ v : J 1, VectorMeasure ((Fin (labels.degree 1 v) ⊕ Fin 1) → ℝ × ℝ) ℂ),
      (∀ v l, (labels.directions 1 v l).length ≤ 2) ∧
      (∀ v, IsFiniteMeasure (U v).variation) ∧
      nativeJetFamilyMass (labels.degree 1) T κ A R R (labels.directions 1) U ≤ B ∧
      ∀ n u, HasSum (fun v => (basis _).coord u (Q (finiteWindowTransferWord
        window (labels.colors 1 v) (labels.directions 1 v) (fun _ => n) (U v))))
        ((basis _).coord u (Q (rescaleEven ζ (X n)))) := by
  intro c T R Q ζ
  obtain ⟨J, labels, U, hDirs, -, hFinite, hMass, hRows⟩ := hRep
  rw [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R*T)] at hFinite hMass
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let finiteRows (v : J 1) : IsFiniteMeasure (U v).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ hρ hR (labels.positive 1 v)
      (labels.directions 1 v) (U v) ((ENNReal.le_tsum v).trans_lt hFinite)
  obtain ⟨hDivMass, hDivRows⟩ := nativeTransfer_dividedMass_and_hasSum_of_rows
    window g j κ A ρ hA hReserve (labels.degree 1) (labels.even 1) (labels.colors 1)
    (labels.directions 1) U X B hMass hRows
  refine ⟨J, labels, fun v => ζ ^ (labels.degree 1 v/2) • U v, hDirs, ?_, hDivMass, hDivRows⟩
  intro v
  rw [VectorMeasure.variation_smul]
  infer_instance

/-- The centered shell rows preserve the moving representation once
the numerical centered mass and the untrimmed masked reads are known.
The contact correction uses the zero-transfer fibre of this same input. -/
theorem nativeMovingMarkedReceivingRep_succ_of_transferReads
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (window : Window)
    (g : ℂ) (w : ℤˣ) (j : ℕ) (κ ρ : ℝ)
    [Fact (0 < (packet7InitialRadius window.D / 2) * window.L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius window.D / 2) * window.L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2) * ((packet7InitialRadius window.D / 2) * window.L))]
    (U : NativePositionWords labels) (hDirs : ∀ m v l, (labels.directions m v l).length ≤ 2)
    (X : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius window.D) window.L)) (B : ℝ≥0∞) (hB : B < ⊤) :
    let D := window.D
    let L := window.L
    let c := packet7InitialRadius D
    let T := c/2*L
    let R := ((2 : ℝ)^j)⁻¹/2
    let Q := nativeReceivingLowModeProjection c L (j+1)
    let transfer := nativeReceivingTransfer D g L j
    let Y n := transfer (X n) - nativeOutgoingProbe D g w L (j+1) (transfer (X 0)) •
      nativeSourceUnitAtTransfer D g w L (j+1) n
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let raw := nativePositionShellRowsT_withContacts labels D g j L U
    let rows := nativePositionColumnRowsT labels D g w j L U (X 0)
    nativeJetFamilyMass (new.degree 1) T κ ρ R R (new.directions 1) (rows 1) ≤ B →
    (∀ n u, HasSum (fun l => (basis _).coord u (Q (finiteWindowTransferWord window
      (new.colors 1 l) (new.directions 1 l) (fun _ => n) (raw 1 l))))
      ((basis _).coord u (Q (transfer (X n))))) →
    NativeMovingMarkedReceivingRep window κ ρ (j+1) Y B := by
  intro D L c T R Q transfer Y new raw rows hMass hRaw
  have hNext : ((2 : ℝ)^(j+1))⁻¹ = R := by
    rw [pow_succ, mul_inv_rev]
    exact mul_comm _ _
  refine ⟨_, new, rows 1, nativePositionShellWordLabels_directions_length_le_two labels
    nativePositionLocalWordLabels hDirs nativePositionLocalWordLabels_directions_length_le_two 1,
    Or.inr (nativePositionColumnRowsT_dirac_of_relevant labels D g w j L U (X 0)), ?_, ?_, ?_⟩
  · rw [hNext, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R*T)]
    exact hMass.trans_lt hB
  · rw [hNext, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R*T)]
    exact hMass
  · intro n u
    change HasSum (fun l => (basis _).coord u (Q (finiteWindowTransferWord window
      (new.colors 1 l) (new.directions 1 l) (fun _ => n) (rows 1 l)))) ((basis _).coord u (Q (Y n)))
    have h := nativePositionColumnRowsT_hasSum_transferWord_of_raw labels window g w j U X n u
    dsimp only at h
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h
    exact h (hRaw n u)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
