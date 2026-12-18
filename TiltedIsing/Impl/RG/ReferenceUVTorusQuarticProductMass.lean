-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusNoSourceTraceMass
public import TiltedIsing.Impl.RG.ReferenceUVTorusOneSourceProductMass
public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerProduct
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectionNorm
import Mathlib.Tactic

/-! # Weighted product in the actual quartic coupling equation -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The signed quartic product is bounded by the convolution of
the two marked one-source order masses. -/
theorem referenceUV_torusQuarticProduct_mass_le
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (κ : ℝ) (hκ : 0 ≤ κ) (α : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :
    let e := ∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
      ∂(volume.restrict (Metric.closedBall 0 (L/2)))
    let t (k : ℕ) := referenceUV_torusOneSourceOrderMass k L hL M h n v κ
    (∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(referenceUV_torusQuarticProduct r L hL M h n v α j).variation) ≤
      e * ∑ k ∈ Finset.range (r+1), t k*t (r-k) := by
  classical
  intro e t
  let w := referenceUV_torusSteinerWeight (I := Fin 4 ⊕ Fin 0) L κ
  let m (μ : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ) := ∫⁻ x, w x ∂μ.variation
  let E := e * ∑ k ∈ Finset.range (r+1), t k*t (r-k)
  let W (_ : Fin 0 → Bool) (β : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :=
    ∑ k ∈ Finset.range (r+1), referenceUV_torusSourceProductPinned (f₁ := 2) (f₂ := 2) (q₁ := 0) (q₂ := 0)
      L v j
      (referenceUV_torusCoefficient (r := k) L hL v (fun _ : Fin 1 => true)
        (fun i : Fin 2 => β (Fin.castAdd 2 i)) M h n (.inr 0))
      (referenceUV_torusCoefficient (r := r-k) L hL v (fun _ : Fin 1 => false)
        (fun i : Fin 2 => β (Fin.natAdd 2 i)) M h n (.inr 0))
  have hpart (k : ℕ) (c : Fin 1 → Bool) (β : Fin 2 → Bool × Bool) :
      (∫⁻ x, referenceUV_torusSteinerWeight L κ x
        ∂(referenceUV_torusCoefficient (r := k) L hL v c β M h n (.inr 0)).variation) ≤ t k := by
    let F (c' : Fin 1 → Bool) (β' : Fin 2 → Bool × Bool) :=
      ∫⁻ x, referenceUV_torusSteinerWeight L κ x
        ∂(referenceUV_torusCoefficient (r := k) L hL v c' β' M h n (.inr 0)).variation
    change F c β ≤ ∑ c', ∑ β', F c' β'
    calc
      _ ≤ ∑ β', F c β' := Finset.single_le_sum (f := F c) (fun _ _ => zero_le) (Finset.mem_univ β)
      _ ≤ _ := Finset.single_le_sum (f := fun c' => ∑ β', F c' β') (fun _ _ => zero_le) (Finset.mem_univ c)
  have hW (c : Fin 0 → Bool) (β : Fin 4 → Bool × Bool) (a : Fin 4 ⊕ Fin 0) : m (W c β a) ≤ E := by
    unfold E m W
    refine (lintegral_mono' (VectorMeasure.variation_finsetSum_le _ _) le_rfl).trans ?_
    rw [lintegral_finsetSum_measure, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    let α₁ (i : Fin 2) := β (Fin.castAdd 2 i)
    let α₂ (i : Fin 2) := β (Fin.natAdd 2 i)
    let χ₁ (_ : Fin 1) := true
    let χ₂ (_ : Fin 1) := false
    let U := referenceUV_torusCoefficient (r := k) L hL v χ₁ α₁ M h n (.inr 0)
    let V := referenceUV_torusCoefficient (r := r-k) L hL v χ₂ α₂ M h n (.inr 0)
    have : IsFiniteMeasure U.variation :=
      referenceUV_torusCoefficient_finiteVariation (r := k) L hL v χ₁ α₁ M h n (.inr 0)
    have : IsFiniteMeasure V.variation :=
      referenceUV_torusCoefficient_finiteVariation (r := r-k) L hL v χ₂ α₂ M h n (.inr 0)
    have hu : ∀ᵐ x ∂U.variation, x (.inr (Fin.last 0)) = 0 :=
      referenceUV_torusCoefficient_anchor_eq_zero_ae (r := k) L hL v hv χ₁ α₁ M h n (.inr 0)
    have hv' : ∀ᵐ x ∂V.variation, x (.inr (Fin.last 0)) = 0 :=
      referenceUV_torusCoefficient_anchor_eq_zero_ae (r := r-k) L hL v hv χ₂ α₂ M h n (.inr 0)
    have H := referenceUV_torusSourceProduct_steinerVariation_le (f₁ := 2) (f₂ := 2) (q₁ := 0) (q₂ := 0)
      L κ hκ v hv a U V hu hv'
    exact H.trans ((mul_le_mul' (mul_le_mul' (hpart k χ₁ α₁) (hpart (r-k) χ₂ α₂)) (le_rfl (a := e))).trans_eq
      (mul_comm _ e))
  change m (referenceUV_symmetrizeCoefficient W Fin.elim0 α j) ≤ E
  refine (referenceUV_symmetrizeCoefficient_steinerVariation_le L κ W Fin.elim0 α j).trans ?_
  calc
    _ ≤ ‖((Nat.factorial 4 : ℂ)*(Nat.factorial 0 : ℂ))⁻¹‖ₑ *
      ∑ _ : Equiv.Perm (Fin 4), ∑ _ : Equiv.Perm (Fin 0), E :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun t _ =>
        hW (Fin.elim0 ∘ t.symm) (α ∘ p.symm) ((p.sumCongr t) j))
    _ = E := by
      have hf : Nat.factorial 4 = 24 := by decide
      have hc : ‖(24 : ℂ)‖ₑ = 24 := by
        rw [← ofReal_norm, show (24 : ℂ) = (↑(24 : ℕ) : ℂ) from rfl, Complex.norm_natCast]
        norm_num
      simp only [hf, Nat.factorial_zero, Nat.cast_ofNat, Nat.cast_one, mul_one]
      rw [enorm_inv (by norm_num), hc]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        hf, Nat.factorial_zero, Nat.cast_ofNat, Nat.cast_one, one_nsmul, nsmul_eq_mul, one_mul]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

end TiltedIsing.Impl.RG
