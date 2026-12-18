-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardFixedPlanePositiveNormalization
public import TiltedIsing.Impl.Reference.NativeUVInputC3UnwrappedReserve
import all TiltedIsing.Impl.Reference.NativeUVInputC3UnwrappedReserve
import Mathlib.Tactic

public section

open Filter MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference

/-- The first-order mass and the tail starting at order two give
the raw joint premise of the selected cutoff normalization. -/
theorem wardFixedPlane_rawCutoff_of_firstOrder_and_tail
    (T κ ρ R J₁ J₂ w L : ℝ) [Fact (0 < T)]
    (hJ₁ : 0 ≤ J₁) (hJ₂ : 0 ≤ J₂)
    (A B : ℕ → (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let D n f := if hf : 2 ≤ f then
      ∑ β, (∫⁻ x, referenceUV_torusSteinerWeight T κ x
        ∂(A n f hf β 1-B n f hf β 1).variation)
      else 0
    let E n f := if hf : 2 ≤ f then
      ∑' r : ℕ, ENNReal.ofReal (R^(r+1)) *
        ∑ β, (∫⁻ x, referenceUV_torusSteinerWeight T κ x
          ∂(A n f hf β (r+2)-B n f hf β (r+2)).variation)
      else 0
    let V (n f : ℕ) := if hf : 2 ≤ f then
      ∑' r : ℕ, ENNReal.ofReal (R^r) *
        ∑ β, (∫⁻ x, referenceUV_torusSteinerWeight T κ x
          ∂(A n f hf β (r+1)-B n f hf β (r+1)).variation)
      else 0
    (∀ᶠ n in atTop, (∑' f, ENNReal.ofReal ((ρ*2)^f) * D n f) ≤
      ENNReal.ofReal (J₁*Real.exp (-w*Real.sqrt L))) →
    (∀ᶠ n in atTop, (∑' f, ENNReal.ofReal ((ρ*2)^f) * E n f) ≤
      ENNReal.ofReal (J₂*Real.exp (-w*Real.sqrt L))) →
    (∀ᶠ n in atTop, (∑' f, ENNReal.ofReal ((ρ*2)^f) * V n f) ≤
      ENNReal.ofReal ((J₁+J₂)*Real.exp (-w*Real.sqrt L))) := by
  classical
  intro D E V hD hE
  have hSplit (n f : ℕ) : V n f = D n f + E n f := by
    by_cases hf : 2 ≤ f
    · simp only [V, D, E, dite_eq_left hf]
      rw [tsum_eq_zero_add' ENNReal.summable]
      simp only [pow_zero, ENNReal.ofReal_one, one_mul, zero_add]
    · simp [V, D, E, hf]
  filter_upwards [hD, hE] with n hn₁ hn₂
  simp only [hSplit, mul_add, ENNReal.tsum_add]
  refine (add_le_add hn₁ hn₂).trans_eq ?_
  rw [← ENNReal.ofReal_add (mul_nonneg hJ₁ (Real.exp_nonneg _))
    (mul_nonneg hJ₂ (Real.exp_nonneg _)), add_mul]

/-- The wrapped native tail of orders at least two gives the raw
cutoff premise after spending an unwrapped planar reserve. -/
theorem wardFixedPlane_rawCutoff_of_wrappedTail
    (a L : ℝ) (ha : 0 < a) (hL : 0 < L) (hL₁ : 1 ≤ L)
    (t : NativeUVC3TopDilation) (κ η ρ R J C w : ℝ)
    (hκ : 0 ≤ κ) (hη : 0 < η) (hJ : 0 ≤ J) (hC : 0 ≤ C) :
    let T := a*L
    let hT := mul_pos ha hL
    letI : Fact (0 < T) := ⟨hT⟩
    let A n f (hf : 2 ≤ f) (β : Fin f → Bool × Bool) r :=
      nativeUVC3TopCoefficient T a hT ha t 0 n r Fin.elim0 β (.inl ⟨0, by omega⟩)
    let B n f (_ : 2 ≤ f) (β : Fin f → Bool × Bool) r :=
      nativeUVC3TopPlaneCoefficient (r := r) t a 0 n Fin.elim0 β (.inl ⟨0, by omega⟩)
    let W n f (hf : 2 ≤ f) β r :=
      referenceUV_wrappedCoefficientReanchor T (.inl ⟨0, by omega⟩) (B n f hf β r)
    let E n f := if hf : 2 ≤ f then
      ∑' r : ℕ, ENNReal.ofReal (R^(r+1)) *
        ∑ β, (∫⁻ x, referenceUV_torusSteinerWeight T κ x
          ∂(A n f hf β (r+2)-W n f hf β (r+2)).variation)
      else 0
    let P n f := if hf : 2 ≤ f then
      ∑' r : ℕ, ENNReal.ofReal (R^r) *
        ∑ β, (∫⁻ x, referencePlanar_steinerWeight (κ+η) x
          ∂(B n f hf β (r+1)).variation)
      else 0
    let V (n f : ℕ) := if hf : 2 ≤ f then
      ∑' r : ℕ, ENNReal.ofReal (R^r) *
        ∑ β, (∫⁻ x, referenceUV_torusSteinerWeight T κ x
          ∂(A n f hf β (r+1)-B n f hf β (r+1)).variation)
      else 0
    (∀ᶠ n in atTop, (∑' f, ENNReal.ofReal ((ρ*2)^f) * E n f) ≤
      ENNReal.ofReal (J*Real.exp (-w*Real.sqrt L))) →
    (∀ᶠ n in atTop, (∑' f, ENNReal.ofReal ((ρ*2)^f) * P n f) ≤ ENNReal.ofReal C) →
    (∀ᶠ n in atTop, (∑' f, ENNReal.ofReal ((ρ*2)^f) * V n f) ≤
      ENNReal.ofReal ((J+2*C)*Real.exp (-(min w (2*η*√(a/2)))*Real.sqrt L))) := by
  classical
  intro T hT A B W E P V hE hP
  let : Fact (0 < T) := ⟨hT⟩
  let F n f := if hf : 2 ≤ f then
    ∑' r : ℕ, ENNReal.ofReal (R^r) *
      ∑ β, (∫⁻ x, referenceUV_torusSteinerWeight T κ x
        ∂(A n f hf β (r+1)-W n f hf β (r+1)).variation)
    else 0
  have hFirst (n f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) :
      A n f hf β 1 = W n f hf β 1 :=
    nativeUVC3Top_sourceFree_firstOrder_eq_wrapped a L ha hL hL₁ t 0 n
      (Nat.zero_le _) β (.inl ⟨0, by omega⟩)
  have hF : ∀ᶠ n in atTop, (∑' f, ENNReal.ofReal ((ρ*2)^f) * F n f) ≤
      ENNReal.ofReal (J*Real.exp (-w*√L)) := by
    have H := wardFixedPlane_rawCutoff_of_firstOrder_and_tail T κ ρ R
      0 J w L le_rfl hJ A W
    simp only [zero_add, zero_mul, ENNReal.ofReal_zero] at H
    apply H _ hE
    exact Eventually.of_forall fun n => by
      have hz (f : ℕ) : (if hf : 2 ≤ f then
          ∑ β, (∫⁻ x, referenceUV_torusSteinerWeight T κ x
            ∂(A n f hf β 1-W n f hf β 1).variation)
          else 0) = 0 := by
        split_ifs with hf
        · simp only [hFirst, sub_self, VectorMeasure.variation_zero, lintegral_zero_measure,
            Finset.sum_const_zero]
        · rfl
      simp only [hz, mul_zero, tsum_zero, le_rfl]
  let e := ENNReal.ofReal (2 * Real.exp (-2*η*√(T/2)))
  have hV (n f : ℕ) : V n f ≤ F n f + e * P n f := by
    by_cases hf : 2 ≤ f
    · simp only [V, F, P, dite_eq_left hf, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun r => ?_
      rw [mul_left_comm e, ← mul_add, Finset.mul_sum Finset.univ _ e, ← Finset.sum_add_distrib]
      refine mul_le_mul' le_rfl (Finset.sum_le_sum fun β _ => ?_)
      let μ := A n f hf β (r+1)
      let ν := B n f hf β (r+1)
      let ξ := W n f hf β (r+1)
      have hvar : (μ-ν).variation ≤ (μ-ξ).variation + (ξ-ν).variation := by
        rw [show μ-ν = (μ-ξ)+(ξ-ν) by abel]
        exact VectorMeasure.variation_add_le
      refine ((lintegral_mono' hvar le_rfl).trans_eq (lintegral_add_measure _ _ _)).trans ?_
      refine add_le_add le_rfl ?_
      apply nativeUV_torusWeight_wrap_sub_plane_le T κ η hκ hη.le
        (.inl ⟨0, by omega⟩) ν
      exact nativeUVC3TopPlaneCoefficient_ae_pin t a 0 n Fin.elim0 β _
    · simp [V, F, P, hf]
  filter_upwards [hF, hP] with n hnF hnP
  calc
    _ ≤ ∑' f, ENNReal.ofReal ((ρ*2)^f) * (F n f + e * P n f) :=
      ENNReal.tsum_le_tsum fun f => mul_le_mul' le_rfl (hV n f)
    _ = (∑' f, ENNReal.ofReal ((ρ*2)^f) * F n f) +
        e * (∑' f, ENNReal.ofReal ((ρ*2)^f) * P n f) := by
      simp only [mul_add, ENNReal.tsum_add]
      congr 1
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun f => mul_left_comm _ _ _
    _ ≤ ENNReal.ofReal (J*Real.exp (-w*√L)) + e * ENNReal.ofReal C :=
      add_le_add hnF (mul_le_mul' le_rfl hnP)
    _ ≤ _ := by
      have he : e = ENNReal.ofReal (2 * Real.exp (-(2*η*√(a/2))*√L)) := by
        dsimp only [e]
        rw [show T/2 = (a/2)*L by dsimp [T]; ring, Real.sqrt_mul (half_pos ha).le]
        rw [show -2*η*(√(a/2)*√L) = -(2*η*√(a/2))*√L by ring]
      rw [he, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.exp (-(2*η*√(a/2))*√L)),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [add_mul]
      have hr (b : ℝ) (hb : min w (2*η*√(a/2)) ≤ b) :
          Real.exp (-b*√L) ≤ Real.exp (-(min w (2*η*√(a/2)))*√L) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hb) (Real.sqrt_nonneg _))
      refine add_le_add (mul_le_mul_of_nonneg_left (hr _ (min_le_left _ _)) hJ) ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left (hr _ (min_le_right _ _)) (by positivity)

end TiltedIsing.Impl.RG.Weak51.WardMerger
