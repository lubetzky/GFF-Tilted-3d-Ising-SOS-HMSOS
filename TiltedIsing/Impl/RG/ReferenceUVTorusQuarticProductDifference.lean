-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusQuarticProductMass
public import TiltedIsing.Impl.RG.ReferenceUVTorusOneSourceProductDifference
import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerProductDifference
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectionNorm
import Mathlib.Tactic

/-! # Cutoff comparison of the centered quartic product -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

private theorem quartic_input_point_le
    (F : (Fin 1 → Bool) → (Fin 2 → Bool × Bool) → ℝ≥0∞)
    (c : Fin 1 → Bool) (a : Fin 2 → Bool × Bool) :
    F c a ≤ ∑ d, ∑ b, F d b :=
  (Finset.single_le_sum (f := F c) (fun _ _ => zero_le) (Finset.mem_univ a)).trans
    (Finset.single_le_sum (f := fun d => ∑ b, F d b) (fun _ _ => zero_le) (Finset.mem_univ c))

set_option backward.isDefEq.respectTransparency false in
/-- The quartic cutoff product difference is bounded with
one difference of a marked quadratic input at a time. -/
theorem referenceUV_torusQuarticProduct_difference_mass_le
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n p : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (κ : ℝ) (hκ : 0 ≤ κ) (α : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :
    let e := ∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
      ∂(volume.restrict (Metric.closedBall 0 (L/2)))
    let t (i k : ℕ) := referenceUV_torusOneSourceOrderMass k L hL M h i v κ
    let δ (k : ℕ) := referenceUV_torusOneSourceDifferenceOrderMass k L hL M h n p v κ
    (∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(referenceUV_torusQuarticProduct r L hL M h n v α j -
        referenceUV_torusQuarticProduct r L hL M h p v α j).variation) ≤
      e * ∑ k ∈ Finset.range (r+1), (δ k*t n (r-k)+t p k*δ (r-k)) := by
  classical
  intro e t δ
  let K := Finset.range (r+1)
  let m (μ : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂μ.variation
  let μ (i k : ℕ) (c : Fin 1 → Bool) (a : Fin 2 → Bool × Bool) :=
    referenceUV_torusCoefficient (r := k) L hL v c a M h i (.inr 0)
  let f (ν : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂ν.variation
  let P (i k : ℕ) (β : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :=
    referenceUV_torusSourceProductPinned (f₁ := 2) (f₂ := 2) (q₁ := 0) (q₂ := 0) L v j
      (μ i k (fun _ => true) (β ∘ Fin.castAdd 2))
      (μ i (r-k) (fun _ => false) (β ∘ Fin.natAdd 2))
  let W (i : ℕ) (_ : Fin 0 → Bool) (β : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :=
    ∑ k ∈ K, P i k β j
  let E := e*∑ k ∈ K, (δ k*t n (r-k)+t p k*δ (r-k))
  have hu (i k : ℕ) (c : Fin 1 → Bool) (a : Fin 2 → Bool × Bool) :
      IsFiniteMeasure (μ i k c a).variation :=
    referenceUV_torusCoefficient_finiteVariation (r := k) L hL v c a M h i (.inr 0)
  have ha (i k : ℕ) (c : Fin 1 → Bool) (a : Fin 2 → Bool × Bool) :
      ∀ᵐ x ∂(μ i k c a).variation, x (.inr 0) = 0 :=
    referenceUV_torusCoefficient_anchor_eq_zero_ae (r := k) L hL v hv c a M h i (.inr 0)
  have h₁ (i k : ℕ) (c : Fin 1 → Bool) (a : Fin 2 → Bool × Bool) : f (μ i k c a) ≤ t i k :=
    quartic_input_point_le (fun d b => f (μ i k d b)) c a
  have h₂ (k : ℕ) (c : Fin 1 → Bool) (a : Fin 2 → Bool × Bool) : f (μ n k c a-μ p k c a) ≤ δ k :=
    quartic_input_point_le (fun d b => f (μ n k d b-μ p k d b)) c a
  have hW (c : Fin 0 → Bool) (β : Fin 4 → Bool × Bool) (a : Fin 4 ⊕ Fin 0) :
      m (W n c β a-W p c β a) ≤ E := by
    unfold E m W
    rw [← Finset.sum_sub_distrib]
    refine (lintegral_mono' (VectorMeasure.variation_finsetSum_le K _) le_rfl).trans ?_
    rw [lintegral_finsetSum_measure, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    let c₁ : Fin 1 → Bool := fun _ => true
    let c₂ : Fin 1 → Bool := fun _ => false
    let a₁ : Fin 2 → Bool × Bool := β ∘ Fin.castAdd 2
    let a₂ : Fin 2 → Bool × Bool := β ∘ Fin.natAdd 2
    have := hu n k c₁ a₁
    have := hu p k c₁ a₁
    have := hu n (r-k) c₂ a₂
    have := hu p (r-k) c₂ a₂
    have H := referenceUV_torusSourceProduct_difference_steinerVariation_le
      (f₁ := 2) (f₂ := 2) (q₁ := 0) (q₂ := 0) L κ hκ v hv a
      (μ n k c₁ a₁) (μ p k c₁ a₁) (μ n (r-k) c₂ a₂) (μ p (r-k) c₂ a₂)
      (ha n k c₁ a₁) (ha p k c₁ a₁) (ha n (r-k) c₂ a₂) (ha p (r-k) c₂ a₂)
    exact H.trans ((mul_le_mul' (add_le_add (mul_le_mul' (h₂ k c₁ a₁) (h₁ n (r-k) c₂ a₂))
      (mul_le_mul' (h₁ p k c₁ a₁) (h₂ (r-k) c₂ a₂))) (le_rfl (a := e))).trans_eq (mul_comm _ _))
  change m (referenceUV_symmetrizeCoefficient (W n) Fin.elim0 α j -
    referenceUV_symmetrizeCoefficient (W p) Fin.elim0 α j) ≤ E
  rw [← referenceUV_symmetrizeCoefficient_sub]
  refine (referenceUV_symmetrizeCoefficient_steinerVariation_le L κ _ Fin.elim0 α j).trans ?_
  calc
    _ ≤ ‖((Nat.factorial 4 : ℂ)*(Nat.factorial 0 : ℂ))⁻¹‖ₑ *
      ∑ _ : Equiv.Perm (Fin 4), ∑ _ : Equiv.Perm (Fin 0), E :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun u _ =>
        hW (Fin.elim0 ∘ u.symm) (α ∘ s.symm) ((s.sumCongr u) j))
    _ = E := by
      have hf : Nat.factorial 4 = 24 := by decide
      have hc : ‖(24 : ℂ)‖ₑ = 24 := by
        rw [← ofReal_norm, show (24 : ℂ) = (↑(24 : ℕ) : ℂ) from rfl, Complex.norm_natCast]
        norm_num
      simp only [hf, Nat.factorial_zero, Nat.cast_ofNat, Nat.cast_one, mul_one]
      rw [enorm_inv (by norm_num), hc]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        hf, Nat.factorial_zero, Nat.cast_ofNat, Nat.cast_one, nsmul_eq_mul, one_mul]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

end TiltedIsing.Impl.RG
