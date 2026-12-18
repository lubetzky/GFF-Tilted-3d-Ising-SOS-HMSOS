-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusOneSourceProductMass
public import TiltedIsing.Impl.RG.ReferenceUVTorusMixedSourceDifference
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarSplitDifference
import TiltedIsing.Impl.RG.ReferenceUVTorusBareSourceEndpoint
import Mathlib.Tactic

/-! # The actual one-source product at two cutoffs -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The marked-order difference is measured after subtracting the
signed coefficient measures in their common marked frame. -/
@[expose] noncomputable def referenceUV_torusOneSourceDifferenceOrderMass
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (κ : ℝ) : ℝ≥0∞ :=
  ∑ χ : Fin 1 → Bool, ∑ α : Fin 2 → Bool × Bool,
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(referenceUV_torusCoefficient (r := r) L hL v χ α M h n (.inr 0) -
        referenceUV_torusCoefficient (r := r) L hL v χ α M h p (.inr 0)).variation

/-- Both cutoffs have the same bare marked source. -/
theorem referenceUV_torusOneSourceDifferenceOrderMass_zero
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (κ : ℝ) :
    referenceUV_torusOneSourceDifferenceOrderMass 0 L hL M h n p v κ = 0 := by
  simp only [referenceUV_torusOneSourceDifferenceOrderMass,
    referenceUV_torusCoefficient_bareSource_eq_emptyBand L hL v, sub_self,
    VectorMeasure.variation_zero, lintegral_zero_measure, Finset.sum_const_zero]

set_option backward.isDefEq.respectTransparency false in
/-- An individual pair of actual marked and scalar inputs obeys the
signed cutoff-difference product estimate in either ordering. -/
theorem referenceUV_torusMixedSourceOrders_difference_le
    (a b : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (c : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) (e : Fin 2 → Bool) (j : Fin 2) :
    let U (i : ℕ) := referenceUV_torusCoefficient (r := a) L hL v c α M h i (.inr 0)
    let V (i : ℕ) := referenceUV_torusCoefficient (r := b) L hL v e
      (Fin.elim0 : Fin 0 → Bool × Bool) M h i (.inr 1)
    let P (i : ℕ) := referenceUV_torusSourceProductPinned (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
      L v (.inl j) (U i) (V i)
    let Q (i : ℕ) := referenceUV_torusSourceProductPinned (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0)
      L v (.inl j) (V i) (U i)
    let B := referenceUV_torusOneSourceDifferenceOrderMass a L hL M h n p v κ *
        referenceUV_torusSmoothedScalarOrderMass b L hL M h n v hv κ +
      referenceUV_torusOneSourceOrderMass a L hL M h p v κ *
        referenceUV_torusSmoothedScalarDifferenceOrderMass b L hL M h n p v hv κ
    let w := referenceUV_torusSteinerWeight (I := Fin 2 ⊕ Fin 1) L κ
    (∫⁻ x, w x ∂(P n-P p).variation) ≤ B ∧ (∫⁻ x, w x ∂(Q n-Q p).variation) ≤ B := by
  intro U V P Q B w
  let β : Fin 0 → Bool × Bool := Fin.elim0
  have hu (i : ℕ) : IsFiniteMeasure (U i).variation :=
    referenceUV_torusCoefficient_finiteVariation (r := a) L hL v c α M h i (.inr 0)
  have hv' (i : ℕ) : IsFiniteMeasure (V i).variation :=
    referenceUV_torusCoefficient_finiteVariation (r := b) L hL v e β M h i (.inr 1)
  have hU (i : ℕ) : ∀ᵐ x ∂(U i).variation, x (.inr 0) = 0 :=
    referenceUV_torusCoefficient_anchor_eq_zero_ae (r := a) L hL v hv c α M h i (.inr 0)
  have hV (i : ℕ) : ∀ᵐ x ∂(V i).variation, x (.inr 1) = 0 :=
    referenceUV_torusCoefficient_anchor_eq_zero_ae (r := b) L hL v hv e β M h i (.inr 1)
  have H := referenceUV_torusSourceProduct_mixedDifference_weightedVariation_le
    L κ hκ v hv hev j (U n) (U p) (V n) (V p) (hU n) (hU p) (hV n) (hV p)
  dsimp only at H
  let T (c' : Fin 1 → Bool) (α' : Fin 2 → Bool × Bool) (i : ℕ) :=
    referenceUV_torusCoefficient (r := a) L hL v c' α' M h i (.inr 0)
  let m (U : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) := ∫⁻ x, w x ∂U.variation
  have h₁ : m (U n-U p) ≤ referenceUV_torusOneSourceDifferenceOrderMass a L hL M h n p v κ := by
    let F c' α' := m (T c' α' n-T c' α' p)
    change F c α ≤ ∑ c', ∑ α', F c' α'
    calc
      _ ≤ ∑ α', F c α' := Finset.single_le_sum (f := F c) (fun _ _ => zero_le) (Finset.mem_univ α)
      _ ≤ _ := Finset.single_le_sum (f := fun c' => ∑ α', F c' α') (fun _ _ => zero_le) (Finset.mem_univ c)
  have h₂ : m (U p) ≤ referenceUV_torusOneSourceOrderMass a L hL M h p v κ := by
    let F c' α' := m (T c' α' p)
    change F c α ≤ ∑ c', ∑ α', F c' α'
    calc
      _ ≤ ∑ α', F c α' := Finset.single_le_sum (f := F c) (fun _ _ => zero_le) (Finset.mem_univ α)
      _ ≤ _ := Finset.single_le_sum (f := fun c' => ∑ α', F c' α') (fun _ _ => zero_le) (Finset.mem_univ c)
  have h₃ := referenceUV_torusSmoothedScalarCoefficient_variation_le_orderMass
    b L hL M h n v hv κ e (.inr 1)
  have h₄ :
      let Y (e' : Fin 2 → Bool) (i : ℕ) := referenceUV_torusSmoothedScalarCoefficient
        b L hL M h i v hv e' (.inr 1)
      (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(Y e n-Y e p).variation) ≤
        referenceUV_torusSmoothedScalarDifferenceOrderMass b L hL M h n p v hv κ := by
    intro Y
    let F e' := ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(Y e' n-Y e' p).variation
    change F e ≤ ∑ e', F e'
    exact Finset.single_le_sum (f := F) (fun _ _ => zero_le) (Finset.mem_univ e)
  have h := add_le_add (mul_le_mul' h₁ h₃) (mul_le_mul' h₂ h₄)
  simp only [map_sub] at H
  exact ⟨H.1.trans h, H.2.trans h⟩

end TiltedIsing.Impl.RG
