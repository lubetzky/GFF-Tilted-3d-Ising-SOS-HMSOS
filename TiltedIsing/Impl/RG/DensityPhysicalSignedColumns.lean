-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFlowBound
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.LinearCombination

/-! # Signed columns of the physical one-source flow -/

public section

namespace TiltedIsing.Impl.RG

open Finset

/-- The normalized marked contraction is the forcing from the actual
initial remainder plus the signed responses to the four local source
labels. These responses use the same block memory as the physical
flow bound. In particular, the initial forcing has the rate obtained
from the free remainder comparison. -/
theorem coefficientRgPhysicalSourceMarkedContraction_eq_of_flowInputs
    (D : AdaptedInfraredCutoffData) {κFlow ρFlow : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    {F : Finset CoefficientRgEdge} (δ₀ : CoefficientRgFiniteSource F → SourceRGRawKernel)
    (a : CoefficientRgFiniteSource F) {κ ρ K C r : ℝ}
    {S : SourceFlowBlocks (Fin 2 → Fin 2 → ℂ) SourceRGRawSourceSpace}
    {state free : ℕ → SourceRGRawSourceSpace}
    (h : CoefficientRgPhysicalSourceFlowInputsAt D O δ₀ a κ ρ K C r S state free)
    (hRead : CoefficientRgPhysicalSourceReadoutInputs D O.normalizedShells O.prescribedHistory
      O.initialInteraction δ₀ a) :
    let Γ := coefficientRgPhysicalSourceReadout D O δ₀ a
    let unit (b : Fin 2 × Fin 2) (u v : Fin 2) : ℂ := if (u, v) = b then 1 else 0
    let mark (j : ℕ) := sourceRGRawMarkedContraction (sourceRGPairing D O.normalizedShells j)
      (sourceRGSourceFreeInput D O.normalizedShells O.prescribedHistory O.initialInteraction j).value
      (sourceRGRawOneSource (sourceRGSourceFieldDifference D O.normalizedShells
        O.prescribedHistory O.initialInteraction δ₀ j) a)
    (∀ j u v,
      (O.prescribedHistory.normalization j)⁻¹ * sourceRGRawBilinearReadout (mark j) u v =
        S.forcing (state 0) j u v + ∑ t ∈ range (j + 1), ∑ b : Fin 2 × Fin 2,
          S.memory j t (unit b) u v * Γ t b.1 b.2) ∧
    ∃ B > 0, ∀ j, ‖S.forcing (state 0) j‖ ≤ B * O.dBeta * ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ j := by
  classical
  intro Γ unit mark
  have splitLocal (t : ℕ) : Γ t =
      ∑ b : Fin 2 × Fin 2, Γ t b.1 b.2 • unit b := by
    funext u v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (u, v)]
    · simp [unit]
    · intro b _ hb
      simp [unit, Ne.symm hb]
    · simp
  have hFlow := coefficientRgPhysicalSourceFlowBound_of_inputs D O δ₀ a h
  constructor
  · intro j u v
    have hstep := coefficientRgPhysicalSourceReadout_succ_of_inputs D O.normalizedShells
      O.prescribedHistory O.initialInteraction δ₀ a hRead j u v
    change Γ (j + 1) u v = (O.prescribedHistory.normalization j)⁻¹ *
      (Γ j u v + sourceRGRawBilinearReadout (mark j) u v) at hstep
    have hrec := congrFun (congrFun (hFlow.1 j) u) v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hrec
    have hcolumns (t : ℕ) : S.memory j t (Γ t) u v =
        ∑ b : Fin 2 × Fin 2, S.memory j t (unit b) u v * Γ t b.1 b.2 := by
      calc
        S.memory j t (Γ t) u v =
            S.memory j t (∑ b : Fin 2 × Fin 2, Γ t b.1 b.2 • unit b) u v :=
          congrArg (fun coeff => S.memory j t coeff u v) (splitLocal t)
        _ = _ := by
          simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    change Γ (j + 1) u v = (O.prescribedHistory.normalization j)⁻¹ * Γ j u v +
      (∑ t ∈ range (j + 1), S.memory j t (Γ t) u v) + S.forcing (state 0) j u v at hrec
    simp_rw [hcolumns] at hrec
    linear_combination hrec - hstep
  · obtain ⟨B, hB, _, hInitial, _⟩ := hFlow.2.2
    exact ⟨B, hB, hInitial⟩

end TiltedIsing.Impl.RG
