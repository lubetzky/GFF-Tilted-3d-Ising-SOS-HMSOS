-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWeightedBlockHistory
import Mathlib.Tactic

/-! # The weighted norm of an actual finite-size block -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The nonlinear block majorant after summing the outgoing degrees
and all external colors. At the marked block, variation is applied
after subtraction on the common quotient chart. -/
theorem referencePlanar_p115_assembledBlockBudget_weighted_le_of_occupied
    (C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix : ℝ)
    {r q k d : ℕ} (w L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (σw : ℝ) [Fact (0 < σw * L)] (N : ℕ)
    (δ : ℝ) (v : ReferenceUVSquareTorus L → ℂ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) k))
    (layout : ReferenceUVIncomingBlockEnumeration S) (hS : S.Nonempty)
    (U : Finset (Finset (Fin (2*d))))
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
    (hb : 2 ≤ S.card) (hΓ : 1 ≤ (G * (2 : ℝ)^h)/(4/5))
    (ha : 0 ≤ a) (hreserve : a + 4 * Real.sqrt ((G * (2 : ℝ)^h)/(4/5)) ≤ A) :
    let b := Fintype.card S
    let ι : Fin b ≃ S := (Fintype.equivFin S).symm
    let R (i : Fin b) := layout.couplingOrder (ι i)
    let Q (i : Fin b) := layout.sourceOrder (ι i)
    let F (i : Fin b) := (ι i).val.2.val
    ∀ hocc : ∀ i, 0 < F i + Q i ∧ Even (F i),
    letI : ∀ i, Nonempty (Fin (R i + Q i)) := fun i => ⟨⟨0, layout.occupied (ι i)⟩⟩
    let j₀ (i : Fin b) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0, (hocc i).1⟩
    let P (i : Fin b) (χ : Fin (Q i) → Bool) (β : Fin (F i) → Bool × Bool) :=
      referencePlanar_widthCoefficient (r := R i) w χ β h N (j₀ i)
    let W i χ β := referenceUV_wrappedCoefficientReanchor L (j₀ i) (P i χ β)
    let T (i : Fin b) (χ : Fin (Q i) → Bool) (β : Fin (F i) → Bool × Bool) :=
      referenceUV_torusCoefficient (r := R i) L hL v χ β M h N (j₀ i)
    let torusMass (i : Fin b) (K : VectorMeasure ((Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) ℂ) :=
      ∫⁻ x, referenceUV_torusSteinerWeight (σw*L) δ (fun l => σw • x l) ∂K.variation
    let planar i χ β := ∫⁻ x, referencePlanar_steinerWeight (δ+c₂/2)
      (fun j => σw • x j) ∂(P i χ β).variation
    let both i χ β := torusMass i (T i χ β) + torusMass i (W i χ β)
    let diff i χ β := torusMass i (T i χ β - W i χ β)
    let mass (X : ∀ i, (Fin (Q i) → Bool) → (Fin (F i) → Bool × Bool) → ℝ≥0∞) (i : Fin b) :=
      ENNReal.ofReal (A ^ F i) * ∑ χ, ∑ β, X i χ β
    let Γ := (G * (2 : ℝ)^h)/(4/5)
    let η := J * (2 : ℝ)^(-h)
    (∑ u ∈ U, ENNReal.ofReal (a^u.card) *
      ∑ χ : Fin q → Bool, ∑ α : Fin u.card → Bool × Bool,
        referencePlanar_p115_assembledBlockBudget
          C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL M h σw N δ v S layout hS χ u α) ≤
      ENNReal.ofReal (((b-2).factorial : ℝ) / (4 : ℝ)^b * (η/Γ)^(b-1)) *
        (ENNReal.ofReal ((∏ i, ((R i).factorial : ℝ)*((Q i).factorial : ℝ)) /
          ((r.factorial : ℝ)*(q.factorial : ℝ))) *
          (referenceUV_markedAllocationProduct (mass both) (mass diff) +
            ((2 * (↑(b-1) : ℝ≥0∞) + ENNReal.ofReal K₂) * D) * ∏ i, mass planar i)) := by
  classical
  intro b ι R Q F hocc j₀ P W T torusMass planar both diff mass Γ η
  let e : Fin q ≃ Σ i, Fin (Q i) :=
    layout.sourceSlots.trans (Equiv.sigmaCongrLeft ι).symm
  have he (i : Fin b) (j : Fin (Q i)) : e.symm ⟨i,j⟩ = layout.sourceLabels (ι i) j := by
    change layout.sourceSlots.symm ⟨ι i,j⟩ = _
    let z : Σ i : S, Fin (layout.sourceOrder i) := ⟨ι i,j⟩
    exact (layout.sourceSlots_label (layout.sourceSlots.symm z)).symm.trans
      (congrArg (fun v : Σ i : S, Fin (layout.sourceOrder i) => layout.sourceLabels v.1 v.2)
        (layout.sourceSlots.apply_symm_apply z))
  have hb' : 2 ≤ b := by dsimp only [b]; rwa [Fintype.card_coe]
  have hη : 0 ≤ η := mul_nonneg hJ (by positivity)
  refine referencePlanar_p115_weightedBlockBudget_le_of_colorBound hb' F Q e U hU Γ η a A
    hΓ hη ha hreserve _ _ planar both diff _ ?_
  dsimp only
  intro u χ
  have hχ (i : Fin b) (j : Fin (Q i)) : χ (e.symm ⟨i,j⟩) = (χ ∘ layout.sourceLabels (ι i)) j :=
    congrArg χ (he i j)
  simp_rw [hχ]
  refine (referencePlanar_p115_assembledBlockBudget_sum_colors_le_of_occupied
    C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL M h σw N δ v S layout hS χ u G J D
    hG hJ hB hC₂ hB₃ hCmix hC₁ hB₁ hB₂ hC₃ hBmix hK₂ hD₁ hD₂ hD₃ hocc).trans ?_
  apply mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl
  apply Finset.sum_le_sum
  intro β _
  apply add_le_add ?_ le_rfl
  apply Finset.sum_le_sum
  intro l _
  apply Finset.prod_le_prod
  intro i _
  let c := χ ∘ layout.sourceLabels (ι i)
  let K := T i c (β i)
  let J₀ := W i c (β i)
  change torusMass i (if i = l then K - J₀ else if i < l then K else J₀) ≤
    if i = l then torusMass i (K - J₀) else torusMass i K + torusMass i J₀
  split_ifs
  · exact le_rfl
  · exact le_self_add
  · exact le_add_self

end TiltedIsing.Impl.RG
