-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarPlacementHistoryBudget
public import TiltedIsing.Impl.RG.ReferencePlanarAssembledBlockBudget
import Mathlib.Tactic

/-! # Summing the finite-size block budget over outgoing colors -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The exterior factorial cancels against the assignments of labels
to retained slots. The remaining input mass separates the marked
torus-minus-wrapped-planar coefficient from the finite-size forcing
on products of planar coefficients. -/
theorem referencePlanar_p115_assembledBlockBudget_sum_colors_le_of_occupied
    (C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix : ℝ)
    {r q k d : ℕ} (w L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (σw : ℝ) [Fact (0 < σw * L)] (N : ℕ)
    (δ : ℝ) (v : ReferenceUVSquareTorus L → ℂ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) k))
    (layout : ReferenceUVIncomingBlockEnumeration S) (hS : S.Nonempty)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (G J : ℝ) (D : ℝ≥0∞)
    (hG : 0 ≤ G) (hJ : 0 ≤ J)
    (hB : 0 ≤ B ∧ B ≤ G) (hC₂ : 0 ≤ C₂ ∧ C₂ ≤ G)
    (hB₃ : 0 ≤ B₃ ∧ B₃ ≤ G) (hCmix : 0 ≤ Cmix ∧ Cmix ≤ G)
    (hC₁ : C₁ ≤ J) (hB₁ : B₁ ≤ J) (hB₂ : B₂ ≤ J) (hC₃ : C₃ ≤ J) (hBmix : Bmix ≤ J)
    (hK₂ : 0 ≤ K₂)
    (hD₁ : ENNReal.ofReal (Real.exp (-c₁ * √((2 : ℝ)^h * L))) ≤ D)
    (hD₂ : ENNReal.ofReal (Real.exp (-c₂ * √(σw * (L/4)))) ≤ D)
    (hD₃ : ENNReal.ofReal (Real.exp (-c₃ * √((2 : ℝ)^h * (L/2)))) ≤ D) :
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
    (∑ α : Fin u.card → Bool × Bool, referencePlanar_p115_assembledBlockBudget
      C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL M h σw N δ v S layout hS χ u α) ≤
      ENNReal.ofReal ((∏ i, ((R i).factorial : ℝ)*((Q i).factorial : ℝ)) /
        ((r.factorial : ℝ)*(q.factorial : ℝ))) *
      (∑ β, (mixMass β + (2 * (↑(b-1) : ℝ≥0∞) + ENNReal.ofReal K₂) * D * mass β)) *
      referenceUV_torusRetainedSubsetBudget F u.card ((G * (2 : ℝ)^h)/(4/5))
        (ENNReal.ofReal (J * (2 : ℝ)^(-h))) := by
  classical
  intro b ι R Q F χ' hocc j₀ μ W T mass mix mixMass
  letI : ∀ i, Nonempty (Fin (R i + Q i)) := fun i => ⟨⟨0, layout.occupied (ι i)⟩⟩
  let root := ι.symm ⟨hS.choose, hS.choose_spec⟩
  let g := u.orderEmbOfFin rfl
  let E : Fin u.card → GeneratorSpace d := (Pi.basisFun ℂ (Fin (2*d))) ∘ g
  let c := (∏ i, ((R i).factorial : ℝ)*((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ)*(q.factorial : ℝ))
  let a := (u.card.factorial : ℝ)
  let Γ := (G * (2 : ℝ)^h)/(4/5)
  let η := ENNReal.ofReal (J * (2 : ℝ)^(-h))
  let U β := mixMass β + (2 * (↑(b-1) : ℝ≥0∞) + ENNReal.ofReal K₂) * D * mass β
  have hblock (α : Fin u.card → Bool × Bool) :
      referencePlanar_p115_assembledBlockBudget C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix
          w L hL M h σw N δ v S layout hS χ u α ≤
        ENNReal.ofReal (c/a) * ∑ β, ∑ κ,
          referenceUV_torusPlacementHistoryBudget F Γ η (U β) α β κ := by
    unfold referencePlanar_p115_assembledBlockBudget
    dsimp only
    rw [div_div]
    apply mul_le_mul' le_rfl
    apply Finset.sum_le_sum
    intro β _
    apply Finset.sum_le_sum
    intro κ _
    rw [dite_eq_left hocc]
    split_ifs with hk ha
    · exact referencePlanar_p115_activePlacementBudget_le_history
        C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ Cmix Bmix w L hL N v M h σw δ R F Q χ' j₀
        β κ u E ⟨g, rfl⟩ hk α ha.1 ha.2.2 root G J D hG hJ hB hC₂ hB₃ hCmix
        hC₁ hB₁ hB₂ hC₃ hBmix hK₂ hD₁ hD₂ hD₃
    all_goals exact zero_le
  refine (Finset.sum_le_sum fun α _ => hblock α).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul' le_rfl
    (referenceUV_torusPlacementHistoryBudget_sum_colors F Γ η U)).trans_eq ?_
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have ha' : ENNReal.ofReal a = (u.card.factorial : ℝ≥0∞) := ENNReal.ofReal_natCast _
  simp only [← mul_assoc]
  rw [← ha', ← ENNReal.ofReal_mul (div_nonneg hc ha.le), div_mul_cancel₀ c ha.ne']

end TiltedIsing.Impl.RG
