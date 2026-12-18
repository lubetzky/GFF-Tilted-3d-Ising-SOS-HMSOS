-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionRetainedRows
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Absolute window limits at one literal cutoff-correction datum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge
open scoped Topology

private theorem correctionRetainedHistoryRow_norm_le_of_inputs
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin (s+1)) (q+q+n))
    (g : JetLeg × Pt → JetLeg × Pt → ℂ)
    (K E : (i : Fin (s+1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (h : ∀ i α x, ‖K i α x‖ ≤ ‖E i α x‖)
    (α : Fin n → JetLeg) (x : Fin n → Pt)
    (j : (Fin (q+q) → JetLeg × Pt) ×
      JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
    ‖correctionRetainedHistoryRow a g K α x j‖ ≤ ‖correctionRetainedHistoryRow a g E α x j‖ := by
  unfold correctionRetainedHistoryRow jetKernelOneStepInputProduct
  simp only [norm_mul, norm_prod]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h i _ _)) (norm_nonneg _))
    (norm_nonneg _)

private theorem correctionRetainedHistoryRow_tendsto_of_inputs
    {I : Type*} {l : Filter I} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s+1)) (q+q+n))
    (g : JetLeg × Pt → JetLeg × Pt → ℂ)
    (K : I → (i : Fin (s+1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (V : (i : Fin (s+1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (h : ∀ i α x, Tendsto (fun t => K t i α x) l (𝓝 (V i α x)))
    (α : Fin n → JetLeg) (x : Fin n → Pt)
    (j : (Fin (q+q) → JetLeg × Pt) ×
      JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
    Tendsto (fun t => correctionRetainedHistoryRow a g (K t) α x j) l
      (𝓝 (correctionRetainedHistoryRow a g V α x j)) := by
  unfold correctionRetainedHistoryRow jetKernelOneStepInputProduct
  exact ((tendsto_finsetProd Finset.univ (fun i _ => h i _ _)).mul_const _).const_mul _

/-- Absolute envelopes on the outer children control the complete
internal word and compatible contraction histories before the
antisymmetrization sum. The same formula applies to the unary datum
and to a child carrying both source marks. -/
theorem correctionAlternatingContraction_windowLimit_of_childEnvelope
    {I : Type*} {l : Filter I} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s+1)) (q+q+n))
    (heven : ∀ i, Even (a.words i).length)
    (g : JetLeg × Pt → JetLeg × Pt → ℂ)
    (K : I → (i : Fin (s+1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (V E : (i : Fin (s+1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (hlim : ∀ i α x, Tendsto (fun t => K t i α x) l (𝓝 (V i α x)))
    (hK : ∀ t i α x, ‖K t i α x‖ ≤ ‖E i α x‖)
    (hV : ∀ i α x, ‖V i α x‖ ≤ ‖E i α x‖)
    (α : Fin n → JetLeg) (x : Fin n → Pt)
    (hE : ∀ σ : Equiv.Perm (Fin n), Summable (fun i =>
      ‖correctionRetainedHistoryRow a g E (α ∘ σ) (x ∘ σ) i‖)) :
    let J := Equiv.Perm (Fin n) × ((Fin (q+q) → JetLeg × Pt) ×
      JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    let bound (j : J) := ‖correctionAlternatingHistoryRow a g E α x j‖
    (∀ t, ‖jetKernelOneStepAlternatingContraction a g (K t) α x‖ ≤ ∑' j, bound j) ∧
    Tendsto (fun t => jetKernelOneStepAlternatingContraction a g (K t) α x) l
      (𝓝 (jetKernelOneStepAlternatingContraction a g V α x)) := by
  intro J bound
  have hbound : Summable bound := by
    apply (summable_prod_of_nonneg (fun j : J => norm_nonneg _)).mpr
    refine ⟨fun σ => ?_, Summable.of_finite⟩
    simpa only [bound, correctionAlternatingHistoryRow, norm_mul] using
      (hE σ).mul_left ‖(n.factorial : ℂ)⁻¹ * (Equiv.Perm.sign σ : ℂ)‖
  have hdom (U) (h : ∀ i α x, ‖U i α x‖ ≤ ‖E i α x‖) (j : J) :
      ‖correctionAlternatingHistoryRow a g U α x j‖ ≤ bound j := by
    simp only [bound, correctionAlternatingHistoryRow, norm_mul]
    exact mul_le_mul_of_nonneg_left (correctionRetainedHistoryRow_norm_le_of_inputs a g U E h
      (α ∘ j.1) (x ∘ j.1) j.2) (by positivity)
  have hsum (U) (h : ∀ i α x, ‖U i α x‖ ≤ ‖E i α x‖) :
      HasSum (correctionAlternatingHistoryRow a g U α x)
        (jetKernelOneStepAlternatingContraction a g U α x) :=
    correctionAlternatingHistoryRows_hasSum_of_summable a heven g U α x
      (fun σ => (hE σ).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j =>
        correctionRetainedHistoryRow_norm_le_of_inputs a g U E h (α ∘ σ) (x ∘ σ) j))
  constructor
  · intro t
    have ht := hbound.of_nonneg_of_le (fun _ => norm_nonneg _) (hdom (K t) (hK t))
    rw [← (hsum (K t) (hK t)).tsum_eq]
    exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum (hdom (K t) (hK t)) hbound)
  · have ht (t) := (hsum (K t) (hK t)).tsum_eq.symm
    simp_rw [ht, ← (hsum V hV).tsum_eq]
    apply tendsto_tsum_of_dominated_convergence hbound
    · intro j
      unfold correctionAlternatingHistoryRow
      exact (correctionRetainedHistoryRow_tendsto_of_inputs a g K V hlim
        (α ∘ j.1) (x ∘ j.1) j.2).const_mul _
    · exact Eventually.of_forall (fun t => hdom (K t) (hK t))

end TiltedIsing.Impl.RG.Packet3

