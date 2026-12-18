-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthEndpointLimit
import Mathlib.Tactic

/-! # Evaluation of the planar source-free matching-scale endpoint -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

/-- One power of the bare coupling remains after summing the actual
source-free limiting coefficients over orders, words, and degrees.
The degree reserve here pays for the finite color words. -/
theorem referencePlanar_widthEndpoint_evaluate_sourceFree_of_jointBounds
    (width : ℝ) (κ ε ρ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (γ B : ℝ≥0∞) (hγ : γ ≠ 0) (hγt : γ ≠ ⊤) (hBt : B ≠ ⊤)
    (hAbs : ∀ N : ℕ, referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ 0)
      (referencePlanar_widthSteinerInputMass width 0 N κ (referenceUV_fermionFugacity ε 0)) ≤ B)
    (hΔ : ∀ N : ℕ,
      referencePlanar_widthNormalizedCutoffDifference width 0 (N+1) N κ ε ρ γ ≤
        2*B*(3/4 : ℝ≥0∞)^N)
    (g : ℂ) (a : ℝ≥0∞) (hg : ‖g‖ₑ*γ⁻¹ < 1) (_ha : 4*a*ENNReal.ofReal ε < 1) :
    ∃ μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
        VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
      (∀ f α r, ¬ (2 ≤ f ∧ Even f) → μ f α r = 0) ∧
      (∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
        let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
        let W := referencePlanar_widthCoefficient (r := r+1) width (Fin.elim0 : Fin 0 → Bool) α 0 N j
        (∫⁻ x, referencePlanar_steinerWeight κ x ∂(μ f α r-W).variation) ≤
          (2*B*((ENNReal.ofReal ε)^f*(γ⁻¹)^(r+1)))*(3/4 : ℝ≥0∞)^N*(1-3/4 : ℝ≥0∞)⁻¹) ∧
      ∃ hs : ∀ (f : ℕ) (α : Fin f → Bool × Bool),
          (∑' r, (g^(r+1) • μ f α r).variation univ) ≠ ⊤,
        let A := B+2*B*(1-3/4 : ℝ≥0∞)⁻¹
        let t := ‖g‖ₑ*γ⁻¹
        let b := 4*a*ENNReal.ofReal ε
        (∑' f, a^f*∑ α : Fin f → Bool × Bool, ∫⁻ x, referencePlanar_steinerWeight κ x
          ∂(referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) (hs f α)).variation) ≤
            A*t*(1-t)⁻¹*(1-b)⁻¹ := by
  classical
  let A := B+2*B*(1-3/4 : ℝ≥0∞)⁻¹
  let t := ‖g‖ₑ*γ⁻¹
  let e := ENNReal.ofReal ε
  let u (f r : ℕ) := e^f*(γ⁻¹)^(r+1)
  let w (f : ℕ) := referencePlanar_steinerWeight (I := Fin f ⊕ Fin 0) κ
  have ht : t ≠ ⊤ := ne_top_of_lt (hg.trans_le le_top)
  have hgap : (3/4 : ℝ≥0∞) < 1 := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div]
  have hAt : A ≠ ⊤ := by
    have hi : (1-3/4 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp [ne_of_gt (tsub_pos_iff_lt.mpr hgap)]
    exact ENNReal.add_ne_top.mpr ⟨hBt, ENNReal.mul_ne_top (by finiteness) hi⟩
  let χ : Fin 0 → Bool := Fin.elim0
  have hInv (f r : ℕ) : (γ^(r+1)*(ENNReal.ofReal ρ)^0*(ENNReal.ofReal ε⁻¹)^f)⁻¹ = u f r := by
    have he : (ENNReal.ofReal ε⁻¹)⁻¹ = e := by
      have hs : ENNReal.ofReal ε⁻¹ = e⁻¹ := ENNReal.ofReal_inv_of_pos hε
      rw [hs, inv_inv]
    simp only [pow_zero, mul_one]
    rw [ENNReal.mul_inv (Or.inl (pow_ne_zero _ hγ)) (Or.inl (ENNReal.pow_ne_top hγt)), ENNReal.inv_pow, ENNReal.inv_pow, he]
    ac_rfl
  have hμ (f : ℕ) (α : Fin f → Bool × Bool) (r : ℕ) :
      ∃ μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
        (∫⁻ x, w f x ∂μ.variation) ≤ A*u f r ∧
        (¬ (2 ≤ f ∧ Even f) → μ = 0) ∧
        ∀ (hf : 2 ≤ f ∧ Even f) (N : ℕ),
          let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
          let W := referencePlanar_widthCoefficient (r := r+1) width χ α 0 N j
          (∫⁻ x, w f x ∂(μ-W).variation) ≤ (2*B*u f r)*(3/4 : ℝ≥0∞)^N*(1-3/4 : ℝ≥0∞)⁻¹ := by
    by_cases hf : 2 ≤ f ∧ Even f
    · have H := referencePlanar_widthEndpointCoefficient_limit_of_jointBounds width hf κ ε ρ hκ hε hρ γ B hγ hγt hBt
        hAbs hΔ (r+1) χ α
      dsimp only at H
      rw [hInv] at H
      obtain ⟨μ,hμ,hStep⟩ := H
      exact ⟨μ,hμ,fun h => (h hf).elim,fun _ => hStep⟩
    · exact ⟨0,by simp,fun _ => rfl,fun h => (hf h).elim⟩
  choose μ hμ hzero hlimit using hμ
  refine ⟨μ, hzero, (fun f hf α r N => hlimit f α r hf N),?_⟩
  have hSum (f : ℕ) (α : Fin f → Bool × Bool) :
      ∃ hs : (∑' r, (g^(r+1) • μ f α r).variation univ) ≠ ⊤,
        (∫⁻ x, w f x ∂(referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) hs).variation) ≤
          A*(e^f)*t*(1-t)⁻¹ := by
    let C (r : ℕ) := A*(e^f)*t^(r+1)
    have hC : (∑' r, C r) = A*(e^f)*t*(1-t)⁻¹ := by
      rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro r
      unfold C
      rw [pow_succ']
      ac_rfl
    have hCf : (∑' r, C r) ≠ ⊤ := by
      rw [hC, ← ENNReal.tsum_geometric]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hAt (by unfold e; finiteness)) ht)
        (tsum_geometric_lt_top.mpr hg).ne
    have H (r : ℕ) : (∫⁻ x, w f x ∂(g^(r+1) • μ f α r).variation) ≤ C r := by
      rw [VectorMeasure.variation_smul, lintegral_smul_measure]
      change ‖g^(r+1)‖ₑ*(∫⁻ x, w f x ∂(μ f α r).variation) ≤ C r
      refine (mul_le_mul' le_rfl (hμ f α r)).trans_eq ?_
      unfold C u t
      simp only [enorm_pow, mul_pow]
      ring
    by_cases hf : Nonempty (Fin f ⊕ Fin 0)
    · letI := hf
      obtain ⟨hs,h⟩ := referenceUV_weightedCoefficient_series (fun r => g^(r+1) • μ f α r) (w f)
        (referencePlanar_steinerWeight_one_le κ hκ) C hCf H
      exact ⟨hs,h.trans_eq hC⟩
    · have h0 (r : ℕ) : μ f α r = 0 := by
        refine hzero f α r (fun h => hf ?_)
        exact ⟨.inl ⟨0, by omega⟩⟩
      have hs : (∑' r, (g^(r+1) • μ f α r).variation univ) ≠ ⊤ := by simp [h0]
      refine ⟨hs,?_⟩
      have hz : referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) hs = 0 := by
        ext s hS
        simp [referenceUV_sumCoefficients, h0]
      simp [hz]
  choose hs hS using hSum
  refine ⟨hs, ?_⟩
  let b := 4*a*e
  calc
    _ ≤ ∑' f, a^f*∑ _α : Fin f → Bool × Bool, A*e^f*t*(1-t)⁻¹ :=
      ENNReal.tsum_le_tsum fun f => mul_le_mul' le_rfl (Finset.sum_le_sum fun α _ => hS f α)
    _ = ∑' f, (A*t*(1-t)⁻¹)*b^f := by
      apply tsum_congr
      intro f
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, Nat.reduceMul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      unfold b
      simp only [mul_pow]
      ac_rfl
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

end TiltedIsing.Impl.RG
