-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.FiniteRecordLaw
public import TiltedIsing.External.Defs.RecordEntropy
public import TiltedIsing.Impl.Dimers.EntropyFinite
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic

/-!
# Entropy of finite records under a probability law

The law is obtained from the measure of each cylinder, not from a freely specified
probability vector. These adapters connect Shannon entropy to the sampled matching data
in the proof of Lemma 5.3 [`lem:entropy-patch`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory

theorem finiteRecordLaw_isProbability {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → α) (hX : Measurable X) :
    IsFiniteProbability (finiteRecordLaw μ X) := by
  classical
  refine ⟨fun a => measureReal_nonneg, ?_⟩
  have h := sum_measureReal_preimage_singleton (μ := μ) (Finset.univ : Finset α)
    (fun a _ => hX (measurableSet_singleton a))
  simpa [finiteRecordLaw] using h

theorem finiteRecordLaw_comp {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → α) (hX : Measurable X)
    (f : α → β) :
    finiteRecordLaw μ (f ∘ X) = entropyPush (finiteRecordLaw μ X) f := by
  classical
  funext b
  unfold entropyPush
  rw [← Finset.sum_filter]
  have h := sum_measureReal_preimage_singleton (μ := μ)
    ((Finset.univ : Finset α).filter fun a => f a = b)
    (fun a _ => hX (measurableSet_singleton a))
  change μ.real ((f ∘ X) ⁻¹' {b}) =
    ∑ a ∈ (Finset.univ.filter fun a => f a = b), μ.real (X ⁻¹' {a})
  rw [h]
  congr 1
  ext ω
  simp

/-- Entropy decreases under a deterministic finite recording map. -/
theorem recordEntropy_comp_le {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → α) (hX : Measurable X)
    (f : α → β) : recordEntropy μ (f ∘ X) ≤ recordEntropy μ X := by
  unfold recordEntropy
  rw [finiteRecordLaw_comp μ X hX f]
  exact shannonEntropy_push_le (finiteRecordLaw_isProbability μ X hX) f

/-- Reindexing a finite record by a bijection preserves its entropy. -/
theorem recordEntropy_equiv {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] (μ : Measure Ω) (X : Ω → α) (e : α ≃ β) :
    recordEntropy μ (e ∘ X) = recordEntropy μ X := by
  unfold recordEntropy shannonEntropy finiteRecordLaw
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro a _
  congr 2
  ext ω
  simp

/-- The entropy of two jointly recorded finite data is at most the sum of their entropies. -/
theorem recordEntropy_pair_le {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → α) (Y : Ω → β)
    (hX : Measurable X) (hY : Measurable Y) :
    recordEntropy μ (fun ω => (X ω, Y ω)) ≤ recordEntropy μ X + recordEntropy μ Y := by
  classical
  have hZ := hX.prodMk hY
  have hl := finiteRecordLaw_comp μ (fun ω => (X ω,Y ω)) hZ Prod.fst
  have hr := finiteRecordLaw_comp μ (fun ω => (X ω,Y ω)) hZ Prod.snd
  have hl' : finiteRecordLaw μ X = entropyMarginalLeft
      (finiteRecordLaw μ (fun ω => (X ω,Y ω))) := by
    funext a
    have hh := congrFun hl a
    change finiteRecordLaw μ X a = ∑ z : α × β,
      if z.1 = a then finiteRecordLaw μ (fun ω => (X ω,Y ω)) z else 0 at hh
    rw [Fintype.sum_prod_type, Finset.sum_comm] at hh
    simpa [entropyMarginalLeft] using hh
  have hr' : finiteRecordLaw μ Y = entropyMarginalRight
      (finiteRecordLaw μ (fun ω => (X ω,Y ω))) := by
    funext b
    simpa [entropyPush, entropyMarginalRight, Fintype.sum_prod_type, Function.comp_def, Finset.sum_ite_irrel] using congrFun hr b
  unfold recordEntropy
  rw [hl', hr']
  exact shannonEntropy_pair_le (finiteRecordLaw_isProbability μ _ hZ)

end TiltedIsing.Impl.Dimers

end
