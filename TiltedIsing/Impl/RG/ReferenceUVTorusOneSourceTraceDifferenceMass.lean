-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusOneSourceDifferenceSeries
import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerTrace
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! # Reading the three-source trace of a cutoff difference -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.RG

/-- The three-source input to the difference in the marked source equation. -/
@[expose] noncomputable def referenceUV_torusThreeSourceQuadraticDifferenceOrderMass
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n p : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (κ : ℝ) : ℝ≥0∞ :=
  ∑ χ : Fin 3 → Bool, ∑ α : Fin 2 → Bool × Bool,
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(referenceUV_torusCoefficient (r := r) L hL v χ α M h n (.inl 0) -
        referenceUV_torusCoefficient (r := r) L hL v χ α M h p (.inl 0)).variation

set_option backward.isDefEq.respectTransparency false in
/-- At each order the signed marked trace is estimated by the
difference of actual three-source quadratic measures. -/
theorem referenceUV_torusOneSourceTraceDifferenceOrderMass_le
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n p : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖v z‖ ≤ C) (κ : ℝ) (hκ : 0 ≤ κ) :
    referenceUV_torusOneSourceTraceDifferenceOrderMass r L hL M h n p v κ ≤
      1024*ENNReal.ofReal C*referenceUV_torusThreeSourceQuadraticDifferenceOrderMass r L hL M h n p v κ := by
  classical
  let D := referenceUV_torusThreeSourceQuadraticDifferenceOrderMass r L hL M h n p v κ
  let a : ℝ≥0∞ := 32*ENNReal.ofReal C
  let w := referenceUV_torusSteinerWeight (I := Fin 2 ⊕ Fin 3) L κ
  let W (c : Fin 3 → Bool) (α : Fin 2 → Bool × Bool) (i : ℕ) :=
    referenceUV_torusCoefficient (r := r) L hL v c α M h i (.inl 0)
  let m (S : VectorMeasure ((Fin 2 ⊕ Fin 3) → ℝ × ℝ) ℂ) := ∫⁻ x, w x ∂S.variation
  have H (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) :
      (∫⁻ x, referenceUV_torusSteinerWeight L κ x
        ∂(referenceUV_torusCoefficientTrace (r := r) L hL v χ α M h n (.inl 0) -
          referenceUV_torusCoefficientTrace (r := r) L hL v χ α M h p (.inl 0)).variation) ≤ a*D := by
    let c : Fin 3 → Bool := fun i => Fin.addCases χ (fun i : Fin 2 => decide (i = 0)) i
    let b := (3 : ℕ).choose (Finset.univ.filter fun i => c i = true).card
    let μ (i : ℕ) := (b : ℂ) • W c α i
    let j : Fin 2 ⊕ Fin 1 := .inl 0
    have hf (i : ℕ) : IsFiniteMeasure (W c α i).variation :=
      referenceUV_torusCoefficient_finiteVariation (r := r) L hL v c α M h i (.inl 0)
    have hμ (i : ℕ) : IsFiniteMeasure (μ i).variation := by
      unfold μ
      rw [VectorMeasure.variation_smul]
      have := hf i
      infer_instance
    have := hf n
    have := hf p
    have := hμ n
    have := hμ p
    have hsub : IsFiniteMeasure (W c α n-W c α p).variation :=
      isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    have : IsFiniteMeasure (((b : ℂ) • (W c α n-W c α p)).variation) := by
      rw [VectorMeasure.variation_smul]
      infer_instance
    have he : referenceUV_torusCoefficientTrace (r := r) L hL v χ α M h n j -
        referenceUV_torusCoefficientTrace (r := r) L hL v χ α M h p j =
      referenceUV_torusSourcePairTrace L v χ j ((b : ℂ) • (W c α n-W c α p)) := by
      change referenceUV_torusSourcePairTrace L v χ j (μ n) -
        referenceUV_torusSourcePairTrace L v χ j (μ p) = _
      rw [← referenceUV_torusSourcePairTrace_sub L v hv, smul_sub]
    rw [he]
    let qp := (Finset.univ.filter fun i => χ i = true).card
    let qn := (Finset.univ.filter fun i => χ i = false).card
    have hp : qp ≤ 1 := (Finset.card_filter_le _ _).trans_eq (by simp)
    have hn : qn ≤ 1 := (Finset.card_filter_le _ _).trans_eq (by simp)
    have hC' : ENNReal.ofReal ((qp+1 : ℝ)*(qn+1 : ℝ)*C) ≤ 4*ENNReal.ofReal C := by
      have hp' : (qp : ℝ)+1 ≤ 2 := by exact_mod_cast (show qp+1 ≤ 2 by omega)
      have hn' : (qn : ℝ)+1 ≤ 2 := by exact_mod_cast (show qn+1 ≤ 2 by omega)
      have h : (qp+1 : ℝ)*(qn+1 : ℝ) ≤ 4 := calc
        _ ≤ (2 : ℝ)*2 := mul_le_mul hp' hn' (by positivity) (by norm_num)
        _ = _ := by norm_num
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h hC)).trans_eq
        (by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num)
    have hT := referenceUV_torusSourcePairTrace_steinerVariation_le L v hv C hC hbound χ j κ hκ
      ((b : ℂ) • (W c α n-W c α p))
    dsimp only at hT
    rw [VectorMeasure.variation_smul, lintegral_smul_measure, Complex.nnnorm_natCast] at hT
    change _ ≤ ENNReal.ofReal ((qp+1 : ℝ)*(qn+1 : ℝ)*C)*((b : ℝ≥0∞)*m (W c α n-W c α p)) at hT
    have hm : m (W c α n-W c α p) ≤ D := calc
      _ ≤ ∑ β, m (W c β n-W c β p) := Finset.single_le_sum
        (f := fun β => m (W c β n-W c β p)) (fun _ _ => zero_le) (Finset.mem_univ α)
      _ ≤ _ := Finset.single_le_sum (f := fun d => ∑ β, m (W d β n-W d β p))
        (fun _ _ => zero_le) (Finset.mem_univ c)
    have heq : (4*ENNReal.ofReal C)*(8*D) = a*D := by unfold a; ring
    exact hT.trans ((mul_le_mul' hC' (mul_le_mul' (by exact_mod_cast (show b ≤ 8 from
      Nat.choose_le_two_pow _ _)) hm)).trans_eq heq)
  unfold referenceUV_torusOneSourceTraceDifferenceOrderMass
  calc
    _ ≤ ∑ _χ : Fin 1 → Bool, ∑ _α : Fin 2 → Bool × Bool, a*D :=
      Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ => H χ α
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, Fintype.card_prod, nsmul_eq_mul, Nat.reduceMul, Nat.reducePow, Nat.cast_ofNat]
      change 2*(16*(32*ENNReal.ofReal C*D)) = 1024*ENNReal.ofReal C*D
      ring

end TiltedIsing.Impl.RG
