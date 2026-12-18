-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SampledCoefficientMeasure
public import TiltedIsing.Impl.Reference.GMT17TwoBlockGrassmann
public import TiltedIsing.Impl.Reference.LabelledNorm
import TiltedIsing.Impl.RG.JetKernelNormSummability

/-! # Readout of the sampled ordinary occurrence family on C.3 modes -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- Index of an ordered positive-degree coefficient of the sampled input.
The field colours and the derivative multi-indices are part of the index. -/
abbrev Packet7C3SampledOccurrenceLabel := Σ n : ℕ, Fin (n + 2) → JetLeg

/-- Degree of the corresponding ordinary sector of the carrier. -/
@[expose] def packet7C3SampledDegree (a : Packet7C3SampledOccurrenceLabel) : ℕ :=
  a.1 + 2

/-- Expand each sampled multi-index into its list of coordinate directions. -/
@[expose] def packet7C3SampledDirections (a : Packet7C3SampledOccurrenceLabel)
    (i : Fin (packet7C3SampledDegree a)) : List (Fin 2) :=
  List.replicate ((a.2 i).2.val 0) 0 ++ List.replicate ((a.2 i).2.val 1) 1

/-- The expanded directions have the same total order as the sampled word. -/
theorem packet7C3SampledDirections_order (a : Packet7C3SampledOccurrenceLabel) :
    Packet7R1.ordinaryJetOrder (packet7C3SampledDirections a) = jetWordOrder a.2 := by
  simp only [Packet7R1.ordinaryJetOrder, packet7C3SampledDirections, jetWordOrder,
    JetMultiIndex.order, List.length_append, List.length_replicate, Fin.sum_univ_two]
  rfl

/-- The raw signed ordinary family of the sampled input, in the measure
types indexed by the labelled norm. The measures use lattice coordinates. -/
@[expose] noncomputable def packet7C3SampledOrdinaryMeasures {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (a : Packet7C3SampledOccurrenceLabel) :
    VectorMeasure ((Fin (packet7C3SampledDegree a) ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  packet7C3SampledCoefficientMeasure K (a.1 + 1) a.2

/-- Assemble a family of ordered symbols in the native two-block exterior
algebra with the selected generators and Fourier weights. -/
@[expose] noncomputable def packet7C3ModeSymbolPolynomial
    {M : Type*} [Fintype M] {d : ℕ} {p : Fin 2 → ℝ × ℝ}
    (α : M → Fin 4) (q : M → ℝ × ℝ) (ψ : M → TwoBlock.Gen d)
    (weight : ℕ → ℂ)
    (symbol : ∀ n : ℕ, (Fin (n + 1) → Fin 4) → (Fin (n + 1) → ℝ × ℝ) → ℂ) :
    TwoBlock.Alg d := by
  classical
  exact ∑ f ∈ Finset.range (2 * (2 * d)), ∑ a : Fin (f + 2) → M,
    if InfraredReciprocalMomentum
        (∑ i, infraredPhysicalMomenta p (α ∘ a) (q ∘ a) i) then
      (weight f * symbol (f + 1) (α ∘ a) (q ∘ a)) •
        ExteriorAlgebra.ιMulti ℂ (f + 2) (ψ ∘ a)
    else 0

/-- Evaluate signed ordered measures on a finite mode list with the
specified exterior generators and Fourier weights. -/
@[expose] noncomputable def packet7C3ReadSampledOrdinaryMeasures
    {M : Type*} [Fintype M] {d : ℕ} {p : Fin 2 → ℝ × ℝ}
    (α : M → Fin 4) (q : M → ℝ × ℝ) (ψ : M → TwoBlock.Gen d)
    (weight : ℕ → ℂ)
    (U : ∀ a : Packet7C3SampledOccurrenceLabel,
      VectorMeasure ((Fin (packet7C3SampledDegree a) ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    TwoBlock.Alg d :=
  packet7C3ModeSymbolPolynomial (p := p) α q ψ weight fun n β r =>
    match n with
    | 0 => 0
    | f + 1 =>
      ∑ b : Fin (f + 2) → JetMultiIndex,
        (∫ᵛ x, packet7C3SampledCoefficientPhase β r x
          ∂[ContinuousLinearMap.mul ℝ ℂ; U ⟨f, fun i => (β i, b i)⟩]) *
          jetWordMultiplier β b r

/-- The measure readout equals the finite exterior symbol polynomial
with the same generator and weight conventions. -/
theorem packet7C3ReadSampledOrdinaryMeasures_eq_finiteModePolynomial
    {M : Type*} [Fintype M] {d : ℕ} {p : Fin 2 → ℝ × ℝ}
    (α : M → Fin 4) (q : M → ℝ × ℝ) (ψ : M → TwoBlock.Gen d)
    (weight : ℕ → ℂ) {K : JetKernel p}
    {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    packet7C3ReadSampledOrdinaryMeasures (p := p) α q ψ weight
      (packet7C3SampledOrdinaryMeasures K) =
      packet7C3ModeSymbolPolynomial (p := p) α q ψ weight K.symbol := by
  classical
  unfold packet7C3ReadSampledOrdinaryMeasures packet7C3ModeSymbolPolynomial
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · rw [packet7C3SampledCoefficientMeasure_symbol K (f + 1) _
      _ (fun b => hK.pinned_summable hκ hρ hs f _)]
    rfl
  · rfl

end TiltedIsing.Impl.Reference
