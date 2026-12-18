-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionRelativeSummation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumRows
import Mathlib.Tactic

/-! # Reassembling a field-bearing cutoff-correction contraction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- A signed cutoff-correction contraction before antisymmetrization.
The complete internal word and compatible Wick history are independent
indices. The input factorials are included through the datum normalization. -/
@[expose] noncomputable def correctionRetainedHistoryRow
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Pt)
    (i : (Fin (q + q) → JetLeg × Pt) ×
      JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) : ℂ :=
  jetKernelOneStepDatumNormalization a *
    (jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences i.1 α x) *
      renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g i.1) i.2.1.val i.2.2.val)

/-- Reassemble the normalized ordered contraction on the actual internal
word and history carrier, before applying the retained-field permutation.
The finite compatible-history sum takes place at the full internal word. -/
theorem correctionRetainedHistoryRows_hasSum_of_summable
    {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Pt)
    (h : Summable (fun i => ‖correctionRetainedHistoryRow a g K α x i‖)) :
    HasSum (correctionRetainedHistoryRow a g K α x)
      (jetKernelOneStepNormalizedContraction a g K α x) := by
  let row := correctionRetainedHistoryRow a g K α x
  have hs : Summable row := h.of_norm
  apply hs.hasSum_iff.mpr
  rw [hs.tsum_prod, jetKernelOneStepNormalizedContraction_eq_forest a heven, ← tsum_mul_left]
  apply tsum_congr
  intro z
  rw [tsum_fintype]
  unfold row correctionRetainedHistoryRow
  simp only [← Finset.mul_sum]
  congr 2
  rw [← renormalizedVertexCumulant_eq_forest a heven, renormalizedVertexCumulant_eq_bbf a heven]
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_coe_sort]
  exact Finset.sum_coe_sort (wickSpanningTrees (V := Fin (s + 1))) (fun S =>
    ∑ c ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
      renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g z) S c)

/-- The signed row of the alternating contraction, with the same
permutation acting on both the retained labels and their positions. -/
@[expose] noncomputable def correctionAlternatingHistoryRow
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Pt)
    (i : Equiv.Perm (Fin n) × ((Fin (q + q) → JetLeg × Pt) ×
      JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)) : ℂ :=
  ((n.factorial : ℂ)⁻¹ * (Equiv.Perm.sign i.1 : ℂ)) *
    correctionRetainedHistoryRow a g K (α ∘ i.1) (x ∘ i.1) i.2

/-- The absolute ordered-history sums reassemble the signed
antisymmetrized coefficient with its original normalization. -/
theorem correctionAlternatingHistoryRows_hasSum_of_summable
    {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (K : (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Pt)
    (h : ∀ σ : Equiv.Perm (Fin n),
      Summable (fun i => ‖correctionRetainedHistoryRow a g K (α ∘ σ) (x ∘ σ) i‖)) :
    HasSum (correctionAlternatingHistoryRow a g K α x)
      (jetKernelOneStepAlternatingContraction a g K α x) := by
  let row := correctionAlternatingHistoryRow a g K α x
  have hA (σ : Equiv.Perm (Fin n)) :
      HasSum (fun i => row (σ, i))
        (((n.factorial : ℂ)⁻¹ * (Equiv.Perm.sign σ : ℂ)) *
          jetKernelOneStepNormalizedContraction a g K (α ∘ σ) (x ∘ σ)) :=
    (correctionRetainedHistoryRows_hasSum_of_summable a heven g K
      (α ∘ σ) (x ∘ σ) (h σ)).mul_left _
  have hAbs : Summable (fun i => ‖row i‖) := by
    apply (summable_prod_of_nonneg (fun i => norm_nonneg (row i))).mpr
    refine ⟨?_, Summable.of_finite⟩
    intro σ
    simpa only [row, correctionAlternatingHistoryRow, norm_mul] using
      (h σ).mul_left ‖(n.factorial : ℂ)⁻¹ * (Equiv.Perm.sign σ : ℂ)‖
  apply hAbs.of_norm.hasSum_iff.mpr
  rw [hAbs.of_norm.tsum_prod, tsum_fintype]
  simp only [fun σ => (hA σ).tsum_eq, jetKernelOneStepAlternatingContraction,
    jetKernelOneStepAlternating, Finset.mul_sum, mul_assoc]

end TiltedIsing.Impl.RG.Packet3

