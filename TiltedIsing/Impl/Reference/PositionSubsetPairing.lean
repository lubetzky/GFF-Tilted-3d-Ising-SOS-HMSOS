-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionSubsetReadout
import all TiltedIsing.Impl.Reference.SelectedOrdinaryPreparedPlane
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing

/-! # Signed readout of the raw shared torus subset -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG
open TiltedIsing.Impl.Grassmann

private theorem pair_finite_scaled_sum
    {X H : Type*} [MeasurableSpace X] [Fintype H]
    (ν : H → VectorMeasure X ℂ) (hFinite : ∀ j, IsFiniteMeasure (ν j).variation)
    (F : X → ℂ) (hF : Measurable F) (B : ℝ) (hBound : ∀ x, ‖F x‖ ≤ B) (factor : ℂ) :
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; ∑ j, factor • ν j]) =
      factor * ∑ j, ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; ν j] := by
  have hIntScale (j : H) : (factor • ν j).Integrable F := by
    let := hFinite j
    exact Integrable.of_bound hF.aestronglyMeasurable B (Filter.Eventually.of_forall hBound)
  rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun j _ => hIntScale j), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  let := hFinite j
  have hInt : (ν j).Integrable F :=
    Integrable.of_bound hF.aestronglyMeasurable B (Filter.Eventually.of_forall hBound)
  rw [coefficientPair_complex_smul _ _ F hF B hBound, referenceUV_pair_const_mul _ F hInt]

/-- Evaluate a raw retained subset against a bounded test by summing the
signed tests of its Wick histories. The input conversions multiply the
entire sum once. -/
theorem NativePositionRetainedSubset.coefficient_pair_eq_historySum_of_finiteRows
    {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (geometry : NativePositionShellGeometry)
    (root : Fin (r+1))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (keep : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ)
    (F : ((Fin K.degree ⊕ Fin m) → ℝ × ℝ) → ℂ)
    (hF : Measurable F) (B : ℝ) (hBound : ∀ x, ‖F x‖ ≤ B) :
    let A := K.occurrences
    let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0, K.degree_pos⟩
    let χ (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
    let ψ (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
    let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
    let ν (H : Hist) := nativePositionPlacedHistoryRow geometry A K.pick H root χ ψ dirs keep anchor U 1
    let factor : ℂ := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i / 2)
    (∀ H : Hist, IsFiniteMeasure (ν H).variation) →
      (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ;
        K.coefficient geometry root dirs keep U inputScale orderFactor]) =
        factor * ∑ H : Hist, ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; ν H] := by
  classical
  intro A anchor χ ψ Hist ν factor hFinite
  have hCoeff : K.coefficient geometry root dirs keep U inputScale orderFactor =
      ∑ H : Hist, factor • ν H :=
    nativePositionSubsetCoefficient_eq_scaledHistorySum K geometry root dirs keep U inputScale orderFactor
  rw [hCoeff, pair_finite_scaled_sum ν hFinite F hF B hBound]

end TiltedIsing.Impl.Reference.Packet7R1
