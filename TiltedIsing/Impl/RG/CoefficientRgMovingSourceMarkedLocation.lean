-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceKernel
public import TiltedIsing.Impl.RG.BulkFirstStepMarkedRootGeometry
import Mathlib.Tactic

/-! # Physical marked locations of the moving Taylor tuple -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped BigOperators Classical

private theorem mvPowerSeries_coeff_prod_eq_zero_of_absent_variable
    {σ I : Type*} (e : σ) (s : Finset I) (Φ : I → MvPowerSeries σ ℂ)
    (h : ∀ i ∈ s, ∀ n : σ →₀ ℕ, n e ≠ 0 → MvPowerSeries.coeff n (Φ i) = 0)
    {m : σ →₀ ℕ} (hm : m e ≠ 0) :
    MvPowerSeries.coeff m (∏ i ∈ s, Φ i) = 0 := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty =>
    have hne : m ≠ 0 := fun he => hm (by simp [he])
    simp [MvPowerSeries.coeff_one, hne]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, MvPowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro mn hmn
    have he := congrArg (fun n : σ →₀ ℕ => n e)
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hmn)
    by_cases hn : mn.1 e = 0
    · have hn₂ : mn.2 e ≠ 0 := by
        intro hz
        apply hm
        simpa only [Finsupp.add_apply, hn, hz, zero_add] using he.symm
      rw [ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) hn₂, mul_zero]
    · rw [h i (Finset.mem_insert_self _ _) _ hn, zero_mul]

private theorem movingSourceExpSeries_coeff_eq_zero_of_ne
    {e f : FirstSourceEdge} (hef : e ≠ f)
    {m : CoefficientRgFirstStepPlanarMultiIndex} (hm : m e ≠ 0) :
    MvPowerSeries.coeff m (movingSourceExpSeries f) = 0 := by
  change (if m = Finsupp.single f (m f) then (((m f).factorial : ℂ))⁻¹ else 0) = 0
  have he : m ≠ Finsupp.single f (m f) := by
    intro he
    apply hm
    rw [he]
    simp [Finsupp.single_apply, hef]
  exact ite_eq_right he

/-- The physical endpoints of any positively marked edge in a
nonzero moving Taylor tuple are contained in the original tuple
locations (the proof of Theorem 5.13 [`thm:bulk-first-step`]; Lemma 5.27 [`lem:moving-first-integration`]). The field contraction and
the moving covariance play no role in this support statement. -/
theorem movingSourceTupleTaylor_marks
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (i : FirstTreeInputTupleIndex FirstSourceCombinedInput)
    (m : CoefficientRgFirstStepPlanarMultiIndex) (hm : movingSourceTupleTaylor Q w m i ≠ 0) :
    m.support.biUnion firstBulkSourceEdgeOccurrences ⊆ firstBulkTupleLocations i.2 := by
  classical
  intro x hx
  obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.mp hx
  by_contra hloc
  have hnot (v : Fin (i.1 + 1)) :
      x ∉ (rgPlanarPatternSupportFinset (firstSourceCombinedPattern (i.2 v))).image
        firstTreePlanarOccurrence :=
    fun hv => hloc (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hv⟩)
  apply hm
  unfold movingSourceTupleTaylor
  apply mvPowerSeries_coeff_prod_eq_zero_of_absent_variable e Finset.univ _ _ (Finsupp.mem_support_iff.mp he)
  intro v _ n hn
  have hn₀ : n ≠ 0 := fun h => hn (by simp [h])
  specialize hnot v
  cases hp : i.2 v with
  | inl p =>
    have he' : e ∉ movingSourcePatternEdges p.1 := by
      intro hE
      have hE' : torusFirstStepSourceEdge e ∈ rgPlanarPatternEdges p.1 := Finset.mem_preimage.mp hE
      apply hnot
      rw [hp, firstSourceCombinedPattern]
      have hx' : x ∈ {firstTreePlanarOccurrence (torusFirstStepSourceEdge e).1,
          firstTreePlanarOccurrence (torusFirstStepSourceEdge e).2} := hx
      rcases Finset.mem_insert.mp hx' with hx₁ | hx₂
      · exact Finset.mem_image.mpr ⟨(torusFirstStepSourceEdge e).1,
          Finset.mem_biUnion.mpr ⟨torusFirstStepSourceEdge e, hE', by simp⟩, hx₁.symm⟩
      · exact Finset.mem_image.mpr ⟨(torusFirstStepSourceEdge e).2,
          Finset.mem_biUnion.mpr ⟨torusFirstStepSourceEdge e, hE', by simp⟩,
          (Finset.mem_singleton.mp hx₂).symm⟩
    rw [movingSourceVertexSeries, MvPowerSeries.coeff_C_mul]
    apply mul_eq_zero_of_right
    exact mvPowerSeries_coeff_prod_eq_zero_of_absent_variable e _ _
      (fun f hf _ hnf => movingSourceExpSeries_coeff_eq_zero_of_ne
        (fun h : e = f => he' (by rwa [h])) hnf) hn
  | inr f =>
    have hef : e ≠ f := by
      intro h
      apply hnot
      rw [hp, firstSourceCombinedPattern, firstSourceFreePattern_support, ← h]
      simpa only [firstSourceFreeSupport, Finset.image_insert, Finset.image_singleton,
        firstBulkSourceEdgeOccurrences] using hx
    rw [movingSourceVertexSeries, MvPowerSeries.coeff_C_mul, map_sub,
      movingSourceExpSeries_coeff_eq_zero_of_ne hef hn, MvPowerSeries.coeff_one]
    simp [hn₀]

/-! ## Statement

The multi-index counts source multiplicity at the original physical
edges. The conclusion retains both endpoints of every positively
marked edge. The moving coefficients use the original interaction and
pure-source factors. The multiplication step checks that even if an
edge occurs in several inputs, a nonzero coefficient needs at least
one input factor that carries that edge.
-/

end TiltedIsing.Impl.RG
