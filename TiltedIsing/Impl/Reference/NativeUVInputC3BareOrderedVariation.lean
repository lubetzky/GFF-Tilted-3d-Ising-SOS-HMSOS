-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3BareMarkedBBF
import TiltedIsing.Impl.RG.ReferenceUVBranchingVariation
import Mathlib.Tactic

/-! # Summing the labelled bare histories at the partial top -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The ordered coefficient at the partial top carries both polarization
factorials. Summing the outgoing color words counts each retained
occurrence set once. The only cardinalities in the bound count original
compatible tree assignments. -/
theorem nativeUVC3TopBareOrdered_summedVariation_le
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (j : Fin f ⊕ Fin q) (top : NativeUVC3TopDilation) (M : ℕ)
    (a : ∀ i : Fin (r+q), ReferenceUVBareFinVertexSites r q i)
    (κ : ℝ) (hκ : 0 ≤ κ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TopShellEdgeMass L hL top M ω κ z ∂volume) ≤ η) :
    let c := (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹)
    let μ (i : Fin (r+q)) := (nativeUVC3BareVertexPinnedHaar L i (a i)).withDensity
      (fun x => ‖referenceUV_bareSpatialVertexWeight L v (fun _ _ => 1)
        ((finSumFinEquiv (m := r) (n := q)).symm i) x‖ₑ)
    let Γ : ℝ := 1700 * (2 : ℝ)^M
    (∑ α, ∫⁻ y, referenceUV_torusSteinerWeight L κ y ∂
      (nativeUVC3TopOrderedCoefficient (r := r) L hL v top M M χ α j).variation) ≤
      ‖c‖ₑ * ((∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ i) * η^(r+q-1)) *
        ∑ s : {s // s ∈ referenceUV_bareSelections r q f},
          let A := referenceUV_bareSelectedCoefficient L v χ s j
          (∑ S ∈ wickSpanningTrees,
            ((compatibleContractionHistories S.toList A.occurrences.blackVertex
              A.occurrences.whiteVertex).card : ℝ≥0∞)) *
            ENNReal.ofReal (Γ^(A.contractedPairs-(r+q-1))) := by
  classical
  intro c μ Γ
  let U := {s // s ∈ referenceUV_bareSelections r q f}
  let A (s : U) := referenceUV_bareSelectedCoefficient L v χ s j
  let ν (s : U) (S : Finset (ForestPair (Fin (r+q))))
      (H : ContractionHistory (A s).contractedPairs S.toList.length) :=
    (((A s).measure).withDensity (nativeUVC3TopBareMarkedDensity L hL v χ s j top M M S H)
      (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ (A s).positions)
  let hist (s : U) (S : Finset (ForestPair (Fin (r+q)))) :=
    compatibleContractionHistories S.toList (A s).occurrences.blackVertex (A s).occurrences.whiteVertex
  let V (s : U) := ∑ S ∈ wickSpanningTrees, ∑ H ∈ hist s S, ν s S H
  let weight := referenceUV_torusSteinerWeight (I := Fin f ⊕ Fin q) L κ
  let P := (∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ i) * η^(r+q-1)
  let budget (s : U) := (∑ S ∈ wickSpanningTrees, ((hist s S).card : ℝ≥0∞)) *
    ENNReal.ofReal (Γ^((A s).contractedPairs-(r+q-1)))
  have hs (s : U) : (∫⁻ y, weight y ∂(V s).variation) ≤ P * budget s := by
    unfold V
    refine (referenceUV_weightedVariation_finsetSum_le _ _ _).trans ?_
    calc
      _ ≤ ∑ S ∈ wickSpanningTrees, ∑ H ∈ hist s S,
          P * ENNReal.ofReal (Γ^((A s).contractedPairs-(r+q-1))) := by
        refine Finset.sum_le_sum fun S hS => (referenceUV_weightedVariation_finsetSum_le _ _ _).trans ?_
        refine Finset.sum_le_sum fun H hH => ?_
        have hcard : S.toList.length = r+q-1 := by
          have ht := wickSpanningTrees_card hS
          simp only [Finset.length_toList, Fintype.card_fin] at ht ⊢
          omega
        have h := nativeUVC3TopBareMarked_variation_le L hL hL₁ v hv χ s j top M S hS H hH a κ hκ η hη
        simpa only [ν, weight, P, Γ, hcard] using h
      _ = _ := by
        unfold budget
        simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
        refine Finset.sum_congr rfl fun S _ => ?_
        ac_rfl
  have hcolor (α : Fin f → Bool × Bool) :
      (∫⁻ y, weight y ∂(nativeUVC3TopOrderedCoefficient (r := r) L hL v top M M χ α j).variation) ≤
        (‖c‖ₑ * P) * ∑ s ∈ Finset.univ.filter (fun s : U => referenceUV_bareRetainedWord χ s = α),
          budget s := by
    rw [nativeUVC3TopOrderedCoefficient_eq_markedTrees L hL v hv top M M χ α j,
      VectorMeasure.variation_smul, lintegral_smul_measure]
    change ‖c‖ₑ * (∫⁻ y, weight y ∂(∑ s ∈ Finset.univ.filter
      (fun s : U => referenceUV_bareRetainedWord χ s = α), V s).variation) ≤ _
    rw [mul_assoc, Finset.mul_sum]
    exact mul_le_mul' le_rfl ((referenceUV_weightedVariation_finsetSum_le _ _ _).trans
      (Finset.sum_le_sum fun s _ => hs s))
  change (∑ α, ∫⁻ y, weight y ∂(nativeUVC3TopOrderedCoefficient (r := r) L hL v top M M χ α j).variation)
    ≤ (‖c‖ₑ * P) * ∑ s, budget s
  refine (Finset.sum_le_sum (fun α _ => hcolor α)).trans_eq ?_
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

end TiltedIsing.Impl.Reference
