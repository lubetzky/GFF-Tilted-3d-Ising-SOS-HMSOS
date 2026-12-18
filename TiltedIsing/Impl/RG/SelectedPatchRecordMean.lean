-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchRecordWeight
import Mathlib.Tactic

/-! # Expectations of finite records

The finite-law expectation adapters needed for the stationary mean
log-weight in the proof of Lemma 5.3 [`lem:entropy-patch`]. No conditional Gibbs law is assumed.
-/

public section
open MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Dimers

/-- Expectation of a real function of a finite record. This is defined
on the whole carrier and uses the actual record law. -/
@[expose] noncomputable def selectedPatchRecordMean {Ω α : Type*}
    [MeasurableSpace Ω] [Fintype α] (μ : Measure Ω) (X : Ω → α) (f : α → ℝ) : ℝ :=
  ∑ a, finiteRecordLaw μ X a * f a

theorem selectedPatchRecordMean_comp {Ω α β : Type*}
    [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → α) (hX : Measurable X)
    (g : α → β) (f : β → ℝ) :
    selectedPatchRecordMean μ (g ∘ X) f = selectedPatchRecordMean μ X (f ∘ g) := by
  classical
  unfold selectedPatchRecordMean
  rw [finiteRecordLaw_comp μ X hX g]
  simp only [entropyPush, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

/-- Pointwise domination of two finite observables implies domination
of their expectations, even when their recording carriers differ. -/
theorem selectedPatchRecordMean_mono {Ω α β : Type*}
    [MeasurableSpace Ω] [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → α) (Y : Ω → β) (hX : Measurable X) (hY : Measurable Y)
    (f : α → ℝ) (g : β → ℝ) (h : ∀ ω, f (X ω) ≤ g (Y ω)) :
    selectedPatchRecordMean μ X f ≤ selectedPatchRecordMean μ Y g := by
  let Z := fun ω => (X ω,Y ω)
  have hZ := hX.prodMk hY
  have hf := selectedPatchRecordMean_comp μ Z hZ Prod.fst f
  have hg := selectedPatchRecordMean_comp μ Z hZ Prod.snd g
  change selectedPatchRecordMean μ (Prod.fst ∘ Z) f ≤
    selectedPatchRecordMean μ (Prod.snd ∘ Z) g
  rw [hf,hg]
  unfold selectedPatchRecordMean
  apply Finset.sum_le_sum
  intro z _
  by_cases he : ∃ ω, Z ω = z
  · obtain ⟨ω,rfl⟩ := he
    exact mul_le_mul_of_nonneg_left (h ω) measureReal_nonneg
  · have hz : finiteRecordLaw μ Z z = 0 := by
      have hemp : Z ⁻¹' {z} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun ω hω => he ⟨ω,hω⟩)
      simp [finiteRecordLaw, hemp]
    simp only [hz, zero_mul, le_refl]

/-- Finite expectation commutes with a finite sum of real observables. -/
theorem selectedPatchRecordMean_sum {Ω α ι : Type*}
    [MeasurableSpace Ω] [Fintype α] [Fintype ι]
    (μ : Measure Ω) (X : Ω → α) (f : ι → α → ℝ) :
    selectedPatchRecordMean μ X (fun a => ∑ i, f i a) =
      ∑ i, selectedPatchRecordMean μ X (f i) := by
  simp only [selectedPatchRecordMean, Finset.mul_sum]
  exact Finset.sum_comm

end TiltedIsing.Impl.RG
