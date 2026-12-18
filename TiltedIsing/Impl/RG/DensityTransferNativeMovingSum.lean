-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferNativeMovingRep
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMarkedTrim
import TiltedIsing.Impl.Reference.PositionShellSectorReadout
import TiltedIsing.Impl.Reference.SquareChartSourceDegree
import Mathlib.Tactic

/-! # Mass of signed combinations of moving marked rows -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- Scalar weighting in a signed birth sum acts on the coefficient
measure of each moving row and costs the scalar's modulus. -/
theorem nativeMovingMarkedReceivingRep_smul
    (window : Window) (κ ρ : ℝ) (j : ℕ)
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius window.D / 2 * window.L))]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (x : (ℤ × ℤ) → Alg (irDim (packet7InitialRadius window.D) window.L))
    (B : ℝ≥0∞) (γ : ℂ) (h : NativeMovingMarkedReceivingRep window κ ρ j x B) :
    NativeMovingMarkedReceivingRep window κ ρ j (fun n => γ • x n) (‖γ‖ₑ * B) := by
  obtain ⟨J, labels, U, hDirs, hAtom, hFin, hMass, hRows⟩ := h
  let c := packet7InitialRadius window.D
  let T := c/2*window.L
  let R := ((2 : ℝ)^j)⁻¹
  let Q := nativeReceivingLowModeProjection c window.L j
  have hp : 0 < R*T := Fact.out
  rw [nativeJetFamilyMassAt, dite_eq_left hp] at hFin hMass
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  let finiteRows (v : J 1) : IsFiniteMeasure (U v).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ hρ hR (labels.positive 1 v)
      (labels.directions 1 v) (U v) ((ENNReal.le_tsum v).trans_lt hFin)
  have hS : nativeJetFamilyMassAt (labels.degree 1) T κ ρ R R (labels.directions 1) (γ • U) =
      ‖γ‖ₑ * nativeJetFamilyMass (labels.degree 1) T κ ρ R R (labels.directions 1) U := by
    rw [nativeJetFamilyMassAt, dite_eq_left hp]
    simp only [nativeJetFamilyMass, Pi.smul_apply, nativeJetMass_smul_eq, ENNReal.tsum_mul_left]
  refine ⟨J, labels, γ • U, hDirs, ?_, ?_, ?_, ?_⟩
  · rcases hAtom with h0 | hAtom
    · exact Or.inl h0
    · right
      intro v hv
      obtain ⟨a, ha⟩ := hAtom v hv
      refine ⟨γ*a, ?_⟩
      rw [Pi.smul_apply, ha, vectorMeasure_smul_dirac]
  · rw [hS]
    exact ENNReal.mul_lt_top enorm_lt_top hFin
  · rw [hS]
    exact mul_le_mul' le_rfl hMass
  · intro n u
    let F (v : J 1) := finiteWindowTransferWord window (labels.colors 1 v)
      (labels.directions 1 v) (fun _ => n) (U v)
    have hWord v : finiteWindowTransferWord window (labels.colors 1 v)
        (labels.directions 1 v) (fun _ => n) ((γ • U) v) = γ • F v := by
      refine (basis _).ext_elem fun a => ?_
      change (basis _).coord a (finiteWindowTransferWord window (labels.colors 1 v)
        (labels.directions 1 v) (fun _ => n) (γ • U v)) = (basis _).coord a (γ • F v)
      rw [map_smul, smul_eq_mul]
      exact finiteWindowTransferWord_coord_smul window (labels.colors 1 v) (labels.directions 1 v)
        (fun _ => n) (U v) γ a
    simpa only [hWord, map_smul, smul_eq_mul] using (hRows n u).mul_left γ

/-- A finite collection of moving rows can be read with the disjoint
union of their labels. The mass is bounded by the sum of their caps. -/
theorem nativeMovingMarkedReceivingRep_sum
    {α : Type} [Fintype α] (window : Window) (κ ρ : ℝ) (j : ℕ)
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius window.D / 2 * window.L))]
    (x : α → (ℤ × ℤ) → Alg (irDim (packet7InitialRadius window.D) window.L))
    (B : α → ℝ≥0∞) (h : ∀ i, NativeMovingMarkedReceivingRep window κ ρ j (x i) (B i)) :
    NativeMovingMarkedReceivingRep window κ ρ j (fun n => ∑ i, x i n) (∑ i, B i) := by
  classical
  let c := packet7InitialRadius window.D
  let T := c/2*window.L
  let R := ((2 : ℝ)^j)⁻¹
  let Q := nativeReceivingLowModeProjection c window.L j
  change (∀ i, ∃ (J : Fin 2 → Type) (labels : NativePositionWordLabels J)
    (U : ∀ v : J 1, VectorMeasure ((Fin (labels.degree 1 v) ⊕ Fin 1) → ℝ × ℝ) ℂ),
    (∀ v l, (labels.directions 1 v l).length ≤ 2) ∧
    (j = 0 ∨ ∀ v, ¬NativePositionIrrelevantLabel labels 1 v → ∃ γ, U v = VectorMeasure.dirac 0 γ) ∧
    nativeJetFamilyMassAt (labels.degree 1) T κ ρ R R (labels.directions 1) U < ⊤ ∧
    nativeJetFamilyMassAt (labels.degree 1) T κ ρ R R (labels.directions 1) U ≤ B i ∧
    ∀ n u, HasSum (fun v => (basis _).coord u (Q (finiteWindowTransferWord window
      (labels.colors 1 v) (labels.directions 1 v) (fun _ => n) (U v))))
      ((basis _).coord u (Q (x i n)))) at h
  choose I labels U hDirs hAtom hFin hMass hReads using h
  let J (m : Fin 2) := Σ i, I i m
  let combined : NativePositionWordLabels J :=
    ⟨fun m v => (labels v.1).degree m v.2, fun m v => (labels v.1).colors m v.2,
      fun m v => (labels v.1).directions m v.2, fun m v => (labels v.1).even m v.2,
      fun m v => (labels v.1).positive m v.2⟩
  let rows (v : J 1) := U v.1 v.2
  have hp : 0 < R*T := Fact.out
  have hS : nativeJetFamilyMassAt (combined.degree 1) T κ ρ R R (combined.directions 1) rows =
      ∑ i, nativeJetFamilyMassAt ((labels i).degree 1) T κ ρ R R ((labels i).directions 1) (U i) := by
    simp only [nativeJetFamilyMassAt, dite_eq_left hp, nativeJetFamilyMass]
    rw [ENNReal.tsum_sigma', tsum_fintype]
  refine ⟨J, combined, rows, fun ⟨i,v⟩ l => hDirs i v l, ?_, ?_, ?_, ?_⟩
  · by_cases h0 : j = 0
    · exact Or.inl h0
    · exact Or.inr (fun ⟨i,v⟩ hv => (hAtom i).resolve_left h0 v hv)
  · rw [hS]
    exact ENNReal.sum_lt_top.mpr fun i _ => hFin i
  · rw [hS]
    exact Finset.sum_le_sum fun i _ => hMass i
  · intro n u
    let f (v : J 1) := (basis _).coord u (Q (finiteWindowTransferWord window
      (combined.colors 1 v) (combined.directions 1 v) (fun _ => n) (rows v)))
    have hNorm : Summable (fun v => ‖f v‖) := by
      apply tsum_enorm_ne_top_iff_summable_norm.mp
      rw [ENNReal.tsum_sigma', tsum_fintype]
      exact (ENNReal.sum_lt_top.mpr fun i _ =>
        (tsum_enorm_ne_top_iff_summable_norm.mpr (hReads i n u).summable.norm).lt_top).ne
    have hSums : ∀ i, HasSum (fun v => f ⟨i,v⟩) ((basis _).coord u (Q (x i n))) :=
      fun i => hReads i n u
    have h := (hasSum_fintype (fun i => (basis _).coord u (Q (x i n)))).sigma_of_hasSum
      hSums hNorm.of_norm
    simpa only [map_sum] using h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
