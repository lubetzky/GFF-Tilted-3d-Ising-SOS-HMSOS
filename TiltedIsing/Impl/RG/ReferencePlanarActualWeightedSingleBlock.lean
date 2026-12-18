-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWeightedSingleBlock

/-! # Weighted degree sum of the actual single-block budget -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The normalized single-block contribution has a contracted-pair
reserve in the outgoing degree sum, retaining the actual quotient
difference at the incoming block. -/
theorem referencePlanar_p115_assembledSingleBlockBudget_weighted_le_of_occupied
    (C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix : ℝ)
    {r q k d : ℕ} (w L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (σw : ℝ) [Fact (0 < σw * L)] (N : ℕ)
    (δ : ℝ) (v : ReferenceUVSquareTorus L → ℂ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) k))
    (layout : ReferenceUVIncomingBlockEnumeration S) (hS : S.Nonempty)
    (χ : Fin q → Bool) (U : Finset (Finset (Fin (2*d))))
    (hU : Set.InjOn (Finset.card : Finset (Fin (2*d)) → ℕ) (↑U : Set (Finset (Fin (2*d)))))
    (G J a A : ℝ) (D : ℝ≥0∞)
    (hG : 0 ≤ G) (hJ : 0 ≤ J)
    (hB : 0 ≤ B ∧ B ≤ G) (hC₂ : 0 ≤ C₂ ∧ C₂ ≤ G)
    (hB₃ : 0 ≤ B₃ ∧ B₃ ≤ G) (hCmix : 0 ≤ Cmix ∧ Cmix ≤ G)
    (hC₁ : C₁ ≤ J) (hB₁ : B₁ ≤ J) (hB₂ : B₂ ≤ J) (hC₃ : C₃ ≤ J) (hBmix : Bmix ≤ J)
    (hK₂ : 0 ≤ K₂)
    (hD₁ : ENNReal.ofReal (Real.exp (-c₁ * √((2 : ℝ)^h * L))) ≤ D)
    (hD₂ : ENNReal.ofReal (Real.exp (-c₂ * √(σw * (L/4)))) ≤ D)
    (hD₃ : ENNReal.ofReal (Real.exp (-c₃ * √((2 : ℝ)^h * (L/2)))) ≤ D)
    (hOne : S.card = 1)
    (ha : 0 ≤ a) (hA : 0 < A)
    (hreserve : a/A + Real.sqrt ((G * (2 : ℝ)^h)/(4/5))/A ≤ 4/5) :
    let b := Fintype.card S
    let ι : Fin b ≃ S := (Fintype.equivFin S).symm
    let R (i : Fin b) := layout.couplingOrder (ι i)
    let Q (i : Fin b) := layout.sourceOrder (ι i)
    let F (i : Fin b) := (ι i).val.2.val
    let χ' (i : Fin b) := χ ∘ layout.sourceLabels (ι i)
    ∀ hocc : ∀ i, 0 < F i + Q i ∧ Even (F i),
    letI : ∀ i, Nonempty (Fin (R i + Q i)) := fun i => ⟨⟨0, layout.occupied (ι i)⟩⟩
    let j₀ (i : Fin b) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0, (hocc i).1⟩
    let μ (β : ∀ i, Fin (F i) → Bool × Bool) (i : Fin b) :=
      referencePlanar_widthCoefficient (r := R i) w (χ' i) (β i) h N (j₀ i)
    let W β i := referenceUV_wrappedCoefficientReanchor L (j₀ i) (μ β i)
    let T β (i : Fin b) :=
      referenceUV_torusCoefficient (r := R i) L hL v (χ' i) (β i) M h N (j₀ i)
    let mass β := ∏ i, ∫⁻ x, referencePlanar_steinerWeight (δ+c₂/2)
      (fun j => σw • x j) ∂(μ β i).variation
    let mix β (i k : Fin b) := if k = i then T β k - W β k else if k < i then T β k else W β k
    let mixMass β := ∑ i : Fin b, ∏ k, ∫⁻ x, referenceUV_torusSteinerWeight (σw*L) δ
      (fun l => σw • x l) ∂(mix β i k).variation
    let c := ENNReal.ofReal ((∏ i, ((R i).factorial : ℝ)*((Q i).factorial : ℝ)) /
      ((r.factorial : ℝ)*(q.factorial : ℝ)))
    let W₀ := c * (∑ β, (mixMass β + ((2 * (↑(b-1) : ℝ≥0∞) + ENNReal.ofReal K₂) * D) * mass β))
    (∑ u ∈ U, ENNReal.ofReal (a^u.card) * ∑ α : Fin u.card → Bool × Bool,
      referencePlanar_p115_assembledBlockBudget
        C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL M h σw N δ v S layout hS χ u α) ≤
      ENNReal.ofReal (25 * (Real.sqrt ((G * (2 : ℝ)^h)/(4/5))/A)^2) *
        (ENNReal.ofReal (A^hS.choose.2.val) * W₀) := by
  classical
  intro b ι R Q F χ' hocc j₀ μ W T mass mix mixMass c W₀
  refine referencePlanar_p115_weightedSingleBlockBudget_le_of_colorBound hS.choose.2.val U hU
    a ((G * (2 : ℝ)^h)/(4/5)) A ha hA hreserve W₀ _ ?_
  intro u
  exact referencePlanar_p115_assembledSingleBlockBudget_sum_colors_le_of_occupied
    C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL M h σw N δ v S layout hS χ u G J D
    hG hJ hB hC₂ hB₃ hCmix hC₁ hB₁ hB₂ hC₃ hBmix hK₂ hD₁ hD₂ hD₃ hOne hocc

end TiltedIsing.Impl.RG
