-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusTestedScalarSplit
public import TiltedIsing.Impl.RG.ReferenceUVTorusScalarDifferenceSeries
public import TiltedIsing.Impl.RG.ReferenceUVTorusHigherSourceAnalytic
import Mathlib.Tactic

/-! # The tested, unsmoothed quadratic cutoff recurrence -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.RG

private theorem testNorm_nat_smul
    (L : ℝ) [Fact (0 < L)] (F : ReferenceUVSquareTorus L → ℂ) (a : ℕ)
    (μ : VectorMeasure (ReferenceUVSquareTorus L) ℂ) :
    referenceUV_torusScalarTestNorm L F ((a : ℂ) • μ) =
      (a : ℝ≥0∞)*referenceUV_torusScalarTestNorm L F μ := by
  have he : (a : ℂ) • μ = (a : ℝ) • μ := by
    ext S hS
    simp [VectorMeasure.smul_apply, Complex.real_smul]
  rw [he, referenceUV_torusScalarTestNorm_real_smul, abs_of_nonneg (Nat.cast_nonneg a),
    ENNReal.ofReal_natCast]

set_option backward.isDefEq.respectTransparency false in
/-- The exact two-source coupling equation before external smoothing
gives the linear tested cutoff recurrence. Only the other factor in
the product is smoothed. -/
theorem referenceUV_torusTestedScalarDifferenceOrderMass_succ_le
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
    (hn : h+(n:ℤ) ≤ M) (hp : h+(p:ℤ) ≤ M)
    (v F : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hF : Continuous F)
    (hev : ∀ z, v (-z) = v z)
    (C : ℝ) (hC : 0 ≤ C) (hpot : ∀ z, ‖v z‖ ≤ C)
    (K : ℝ≥0∞) (hK : ∀ z, ‖F z‖ₑ ≤ K) (κ : ℝ) (hκ : 0 ≤ κ) :
    let x (i k : ℕ) := referenceUV_torusTestedScalarOrderMass k L hL M h i v F
    let d (k : ℕ) := referenceUV_torusTestedScalarDifferenceOrderMass k L hL M h n p v F
    let y (k : ℕ) := referenceUV_torusSmoothedScalarOrderMass k L hL M h n v hv κ
    let e (k : ℕ) := referenceUV_torusSmoothedScalarDifferenceOrderMass k L hL M h n p v hv κ
    d (r+1) ≤ (9*ENNReal.ofReal C*K)*referenceUV_torusScalarTraceDifferenceOrderMass r L hL M h n p v κ +
      64 * ∑ k ∈ Finset.range (r+1), (d k*y (r-k)+x p k*e (r-k)) := by
  classical
  intro x d y e
  let α : Fin 0 → Bool × Bool := Fin.elim0
  let j : Fin 0 ⊕ Fin 2 := .inr 1
  let D := referenceUV_torusScalarDisplacement L
  let m (μ : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ) :=
    referenceUV_torusScalarTestNorm L F (μ.map D)
  let b := 9*ENNReal.ofReal C*K
  let E := ∑ k ∈ Finset.range (r+1), (d k*y (r-k)+x p k*e (r-k))
  let V (χ : Fin 2 → Bool) (i : ℕ) := referenceUV_torusCoefficient (r := r+1) L hL v χ α M h i j
  let Z (χ : Fin 2 → Bool) (i : ℕ) :=
    referenceUV_torusCoefficientMultidegree (r := r) L hL v
      (Fin.addCases χ (fun k : Fin 2 => decide (k = 0))) α M h i (referenceUV_keepSourcePair j)
  let z (χ : Fin 2 → Bool) := ∫⁻ a, referenceUV_torusSteinerWeight L κ a ∂(Z χ n-Z χ p).variation
  have H (χ : Fin 2 → Bool) : m (V χ n-V χ p) ≤ b*z χ+16*E := by
    let qp := (Finset.univ.filter fun i => χ i = true).card
    let qn := (Finset.univ.filter fun i => χ i = false).card
    let a := (2 : ℕ).choose qp
    let P (i : ℕ) := referenceUV_torusPinnedSourceSplitProduct (f₁ := 0) (f₂ := 0)
      (q₁ := 1) (q₂ := 1) r L hL M h i v χ α j
    let T := referenceUV_torusSourcePairTrace L v χ j
    let Q := T (Z χ n-Z χ p)
    have hZ (i : ℕ) : IsFiniteMeasure (Z χ i).variation := by
      unfold Z referenceUV_torusCoefficientMultidegree
      rw [VectorMeasure.variation_smul]
      have := referenceUV_torusCoefficient_finiteVariation (r := r) L hL v
        (Fin.addCases χ (fun i : Fin 2 => decide (i = 0))) α M h i (referenceUV_keepSourcePair j)
      infer_instance
    have := hZ n
    have := hZ p
    have : IsFiniteMeasure (Z χ n-Z χ p).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    have : IsFiniteMeasure Q.variation := referenceUV_torusSourcePairTrace_finiteVariation L v hv χ j _
    have := referenceUV_torusScalarSplitProduct_finiteVariation r L hL M h n v hv χ α j
    have := referenceUV_torusScalarSplitProduct_finiteVariation r L hL M h p v hv χ α j
    have : IsFiniteMeasure (P n-P p).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    have hEq (i : ℕ) (hi : h+(i:ℤ) ≤ M) :
        (↑(r+1) : ℂ) • ((a : ℂ) • V χ i) = T (Z χ i)+((a : ℂ)*4) • P i :=
      referenceUV_torusTwoSource_couplingDerivative r L hL M h i hi v hv hev χ α j
    have hT : T (Z χ n-Z χ p) = T (Z χ n)-T (Z χ p) :=
      referenceUV_torusSourcePairTrace_sub L v hv χ j (Z χ n) (Z χ p)
    have he : (↑((r+1)*a : ℕ) : ℂ) • (V χ n-V χ p) = Q+(↑(a*4 : ℕ) : ℂ) • (P n-P p) := by
      have h := congrArg₂ (· - ·) (hEq n hn) (hEq p hp)
      simp only [smul_smul] at h
      rw [add_sub_add_comm, ← hT, ← smul_sub, ← smul_sub] at h
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
    have hscale (a : ℕ) (U : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ) :
        m ((a : ℂ) • U) = (a : ℝ≥0∞)*m U := by
      unfold m
      rw [VectorMeasure.map_smul, testNorm_nat_smul]
    have hPlus (U V : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
        [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation] : m (U+V) ≤ m U+m V := by
      unfold m
      rw [VectorMeasure.map_add]
      exact referenceUV_torusScalarTestNorm_add_le L F hF _ _
    have hp₀ : qp ≤ 2 := (Finset.card_filter_le _ _).trans_eq (by simp)
    have hn₀ : qn ≤ 2 := (Finset.card_filter_le _ _).trans_eq (by simp)
    have ha₁ : 1 ≤ a := Nat.choose_pos hp₀
    have ha₄ : a ≤ 4 := Nat.choose_le_two_pow _ _
    have h₁ : (1 : ℝ≥0∞) ≤ (↑((r+1)*a : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (show 1 ≤ (r+1)*a from Nat.mul_pos (by omega) (by omega))
    have hQ : m Q ≤ b*z χ := by
      have h := referenceUV_torusSourcePairTrace_steinerVariation_le L v hv C hC hpot χ j κ hκ
        (Z χ n-Z χ p)
      dsimp only at h
      change (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂Q.variation) ≤
        ENNReal.ofReal ((qp+1 : ℝ)*(qn+1 : ℝ)*C)*z χ at h
      have hconst : ENNReal.ofReal ((qp+1 : ℝ)*(qn+1 : ℝ)*C) ≤ 9*ENNReal.ofReal C := by
        have hp' : (qp : ℝ)+1 ≤ 3 := by exact_mod_cast (show qp+1 ≤ 3 by omega)
        have hn' : (qn : ℝ)+1 ≤ 3 := by exact_mod_cast (show qn+1 ≤ 3 by omega)
        have hc : (qp+1 : ℝ)*(qn+1 : ℝ) ≤ 9 := calc
          _ ≤ (3 : ℝ)*3 := mul_le_mul hp' hn' (by positivity) (by norm_num)
          _ = _ := by norm_num
        exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc hC)).trans_eq
          (by rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9)]; norm_num)
      have hvar : (Q.map D).variation Set.univ ≤ ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂Q.variation := by
        calc
          _ ≤ (Q.variation.map D) Set.univ := Measure.le_iff.mp VectorMeasure.variation_map_le _ MeasurableSet.univ
          _ = Q.variation Set.univ := by
            rw [Measure.map_apply (referenceUV_torusScalarDisplacement_measurable L) MeasurableSet.univ]
            simp
          _ ≤ _ := by
            rw [← lintegral_one]
            exact lintegral_mono (referenceUV_torusSteinerWeight_one_le L κ hκ)
      calc
        _ ≤ K*(Q.map D).variation Set.univ := referenceUV_torusScalarTestNorm_le_variation L F K hK _
        _ ≤ K*(9*ENNReal.ofReal C*z χ) := mul_le_mul' le_rfl (hvar.trans (h.trans (mul_le_mul' hconst le_rfl)))
        _ = _ := by unfold b; ac_rfl
    have hP := referenceUV_torusTestedScalarSplitDifference_le r L hL M h n p v F hv hF hev κ hκ χ α j
    have hb : (↑(a*4 : ℕ) : ℝ≥0∞) ≤ 16 := by exact_mod_cast (show a*4 ≤ 16 by omega)
    have : IsFiniteMeasure ((↑(a*4 : ℕ) : ℂ) • (P n-P p)).variation := by infer_instance
    calc
      _ ≤ (↑((r+1)*a : ℕ) : ℝ≥0∞)*m (V χ n-V χ p) := le_mul_of_one_le_left' h₁
      _ = m (Q+(↑(a*4 : ℕ) : ℂ) • (P n-P p)) := (hscale _ _).symm.trans (congrArg m he)
      _ ≤ m Q+m ((↑(a*4 : ℕ) : ℂ) • (P n-P p)) := hPlus _ _
      _ ≤ _ := by rw [hscale]; exact add_le_add hQ (mul_le_mul' hb hP)
  let mapD : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ →+
      VectorMeasure (ReferenceUVSquareTorus L) ℂ := VectorMeasure.mapGm D
  have he (χ : Fin 2 → Bool) : referenceUV_torusScalarDisplacementCoefficient (r+1) L hL M h n v χ j -
      referenceUV_torusScalarDisplacementCoefficient (r+1) L hL M h p v χ j =
        (V χ n-V χ p).map D := (mapD.map_sub (V χ n) (V χ p)).symm
  change (∑ χ : Fin 2 → Bool, referenceUV_torusScalarTestNorm L F
    (referenceUV_torusScalarDisplacementCoefficient (r+1) L hL M h n v χ j -
      referenceUV_torusScalarDisplacementCoefficient (r+1) L hL M h p v χ j)) ≤ _
  simp only [he]
  refine (Finset.sum_le_sum fun χ _ => H χ).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  change b * referenceUV_torusScalarTraceDifferenceOrderMass r L hL M h n p v κ +
    (∑ _χ : Fin 2 → Bool, 16*E) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.reducePow, Nat.cast_ofNat]
  rw [← mul_assoc (4 : ℝ≥0∞) (16 : ℝ≥0∞)]
  norm_num [b, E]

end TiltedIsing.Impl.RG
