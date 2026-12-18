-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusOneSourceProductDifference
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectionNorm
import Mathlib.Tactic

/-! # Signed projection of the one-source cutoff products -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

private theorem oneSource_projectedDifference_le
    (L : ℝ) [Fact (0 < L)] (κ : ℝ)
    (W W' : (Fin 1 → Bool) → (Fin 2 → Bool × Bool) → (Fin 2 ⊕ Fin 1) →
      VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (E : ℝ≥0∞)
    (hW : ∀ χ α j, (∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(W χ α (.inl j)-W' χ α (.inl j)).variation) ≤ E)
    (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) (j : Fin 2) :
    (∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(referenceUV_symmetrizeCoefficient W χ α (.inl j) -
        referenceUV_symmetrizeCoefficient W' χ α (.inl j)).variation) ≤ E := by
  rw [← referenceUV_symmetrizeCoefficient_sub]
  refine (referenceUV_symmetrizeCoefficient_steinerVariation_le L κ _ χ α (.inl j)).trans ?_
  calc
    _ ≤ ‖((Nat.factorial 2 : ℂ)*(Nat.factorial 1 : ℂ))⁻¹‖ₑ *
        ∑ _ : Equiv.Perm (Fin 2), ∑ _ : Equiv.Perm (Fin 1), E :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun t _ =>
        hW (χ ∘ t.symm) (α ∘ p.symm) (p j))
    _ = E := by
      have hc : ‖(2 : ℂ)‖ₑ = 2 := by rw [← ofReal_norm, Complex.norm_two]; norm_num
      simp only [Nat.factorial_two, Nat.factorial_one, Nat.cast_ofNat, Nat.cast_one, mul_one]
      rw [enorm_inv (by norm_num), hc]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        Nat.factorial_two, Nat.factorial_one, nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_one, one_mul, mul_one]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- The two projected cutoff products have the same linear
convolution bound, regardless of which input carries the fermions. -/
theorem referenceUV_torusOneSourceProduct_mass_difference_le
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (κ : ℝ) (hκ : 0 ≤ κ) (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) (j : Fin 2) :
    let w := referenceUV_torusSteinerWeight (I := Fin 2 ⊕ Fin 1) L κ
    let F (k l : ℕ) :=
      referenceUV_torusOneSourceDifferenceOrderMass k L hL M h n p v κ *
          referenceUV_torusSmoothedScalarOrderMass l L hL M h n v hv κ +
      referenceUV_torusOneSourceOrderMass k L hL M h p v κ *
        referenceUV_torusSmoothedScalarDifferenceOrderMass l L hL M h n p v hv κ
    let P (i : ℕ) := referenceUV_torusPinnedSourceSplitProduct (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
      r L hL M h i v χ α (.inl j)
    let Q (i : ℕ) := referenceUV_torusPinnedSourceSplitProduct (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0)
      r L hL M h i v χ α (.inl j)
    (∫⁻ x, w x ∂(P n-P p).variation) ≤ (∑ k ∈ Finset.range (r+1), F k (r-k)) ∧
      (∫⁻ x, w x ∂(Q n-Q p).variation) ≤ (∑ k ∈ Finset.range (r+1), F k (r-k)) := by
  intro w F P Q
  let K := Finset.range (r+1)
  let E := ∑ k ∈ K, F k (r-k)
  have H (G G' : ℕ → VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ)
      (d : ℕ → ℝ≥0∞) (hd : ∀ k ∈ K, (∫⁻ x, w x ∂(G k-G' k).variation) ≤ d k) :
      (∫⁻ x, w x ∂((∑ k ∈ K, G k)-(∑ k ∈ K, G' k)).variation) ≤ ∑ k ∈ K, d k := by
    rw [← Finset.sum_sub_distrib]
    refine (lintegral_mono' (VectorMeasure.variation_finsetSum_le K _) le_rfl).trans ?_
    rw [lintegral_finsetSum_measure]
    exact Finset.sum_le_sum hd
  have hs : (∑ k ∈ K, F (r-k) k) = E := by
    unfold E K
    let g (k : ℕ) := F (r-k) k
    rw [← Finset.sum_range_reflect g (r+1)]
    apply Finset.sum_congr rfl
    intro k hk
    have hle : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    change F (r-(r+1-1-k)) (r+1-1-k) = _
    rw [Nat.add_sub_cancel, show r-(r-k) = k by omega]
  constructor
  · unfold P referenceUV_torusPinnedSourceSplitProduct
    apply oneSource_projectedDifference_le L κ _ _ E _ χ α j
    intro c d j'
    apply H _ _ (fun k => F k (r-k))
    intro k _
    unfold referenceUV_torusPinnedSourceSplitTerm
    rw [show d ∘ (Fin.natAdd 2 : Fin 0 → Fin 2) = Fin.elim0 from Subsingleton.elim _ _]
    exact (referenceUV_torusMixedSourceOrders_difference_le k (r-k) L hL M h n p v hv hev κ hκ _ _ _ j').1
  · unfold Q referenceUV_torusPinnedSourceSplitProduct
    apply oneSource_projectedDifference_le L κ _ _ E _ χ α j
    intro c d j'
    rw [← hs]
    apply H _ _ (fun k => F (r-k) k)
    intro k _
    unfold referenceUV_torusPinnedSourceSplitTerm
    rw [show d ∘ (Fin.castAdd 2 : Fin 0 → Fin 2) = Fin.elim0 from Subsingleton.elim _ _]
    exact (referenceUV_torusMixedSourceOrders_difference_le (r-k) k L hL M h n p v hv hev κ hκ _ _ _ j').2

end TiltedIsing.Impl.RG
