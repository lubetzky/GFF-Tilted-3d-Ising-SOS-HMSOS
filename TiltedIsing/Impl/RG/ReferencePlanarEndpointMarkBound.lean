-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointMarkFamily
public import TiltedIsing.Impl.RG.ReferencePlanarMarkBound
import Mathlib.Tactic

/-! # Weighted endpoint to initial-mark bound -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The positive-degree -converted endpoint family, with an empty
one-leg sector. -/
@[expose] noncomputable def referencePlanar_endpointMarks
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    (n : ℕ) → (Fin (n+1) → Fin 4) → VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ
  | 0, _ => 0
  | n+1, α => referenceTorus_uvLimitMarkMeasure ν n α

/-- The endpoint degree sum controls the initial mark norm. This is the
algebraic assembly; the parameters are chosen by the planar endpoint estimate. -/
theorem referencePlanar_endpointMark_normAt_le_of_variation [JetSamplingKernel] :
    ∃ cS c C c₀ : ℝ, 1 ≤ cS ∧ 0 < c ∧ 0 < C ∧ 0 < c₀ ∧
    ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 → 2 * infraredScale D 0 ≤ 1 →
    ∀ κ : ℝ, 0 ≤ κ → κ ≤ c₀ * Real.sqrt (infraredScale D 0) / 4 →
    ∀ κr ρr : ℝ, 0 < κr → κr ≤ c → 0 ≤ ρr →
      2 * κr * Real.sqrt (infraredScale D 0) ≤ 2 * κ →
    ∀ (p : Fin 2 → ℝ × ℝ)
      (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
        VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
      (∀ n α, IsFiniteMeasure (referenceTorus_uvLimitMarkMeasure ν n α).variation) →
      (∀ n α, ∀ᵐ z ∂(referenceTorus_uvLimitMarkMeasure ν n α).variation, z 0 = 0) →
      let s := infraredScale D 0
      let B := ENNReal.ofReal ((2 + 48 / (c₀ * Real.sqrt s / 2)^4) * C)
      let k := shellInverseFourierInterpolation (renormalizedExternalCutoff D 0)
      (referencePlanar_initialMark D p k (referencePlanar_endpointMarks ν)).IsIrrelevant ∧
      (referencePlanar_initialMark D p k (referencePlanar_endpointMarks ν)).normAt κr ρr s ≤
        ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κr^4) *
          (ENNReal.ofReal (s^(-2 : ℝ)) *
            ∑' f : ℕ, (ENNReal.ofReal (2*ρr * Real.sqrt s)*B)^f *
              ∑ α : Fin f → Bool × Bool,
                ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation)) := by
  classical
  obtain ⟨cS, c, C, c₀, hcS, hc, hC, hc₀, H⟩ :=
    referencePlanar_initialMark_normAt_le_of_variation
  refine ⟨cS, c, C, c₀, hcS, hc, hC, hc₀, ?_⟩
  intro D hD hd κ hκ hκc κr ρr hκr hκrc hρr hκs p ν hfin hpin s B k
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hf : ∀ n α, IsFiniteMeasure (referencePlanar_endpointMarks ν n α).variation := by
    intro n α
    cases n with
    | zero =>
      change IsFiniteMeasure (0 : VectorMeasure (Fin 1 → ℝ × ℝ) ℂ).variation
      rw [VectorMeasure.variation_zero]
      infer_instance
    | succ n => exact hfin n α
  have hp : ∀ n α, ∀ᵐ z ∂(referencePlanar_endpointMarks ν n α).variation, z 0 = 0 := by
    intro n α
    cases n with
    | zero => simp [referencePlanar_endpointMarks]
    | succ n => exact hpin n α
  obtain ⟨hi, hb⟩ := H D hD hd κ hκ hκc κr ρr hκr hκrc hρr hκs p
    (referencePlanar_endpointMarks ν) hf hp
  refine ⟨hi, hb.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_))⟩
  have hw {n : ℕ} (x : Fin n → ℝ × ℝ) :
      (letI : DecidableEq (ℝ × ℝ) := Classical.decEq _
       ENNReal.ofReal (referenceUV_steinerTupleWeight κ x)) =
        referencePlanar_steinerWeight κ x := by
    unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight
    congr 2
    ext y
    simp
  simp_rw [hw]
  simpa [referencePlanar_endpointMarks, s, B] using
    referencePlanar_endpointMarkFamily_degreeSum ν κ ρr s hρr hs B

/-- The evaluated source-free endpoint supplies finite, pinned mark measures
and its geometric weighted degree bound with the same choice of coefficients. -/
theorem referencePlanar_endpoint_evaluate_markSupport (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ κ ρ γ : ℝ, ∃ B : ℝ≥0∞,
      0 < κ ∧ 0 < ρ ∧ 0 < γ ∧ B ≠ ⊤ ∧
      ∀ (g : ℂ) (a : ℝ≥0∞), ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ < 1 →
        4 * a * ENNReal.ofReal ε < 1 →
      ∃ μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
        (∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
          let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
          (∫⁻ x, referencePlanar_steinerWeight κ x ∂
            (μ f α r - referencePlanar_coefficient (r := r + 1)
              (Fin.elim0 : Fin 0 → Bool) α 0 N j).variation) ≤
            (2 * B * ((ENNReal.ofReal ε)^f * ((ENNReal.ofReal γ)⁻¹)^(r+1))) *
              (3 / 4 : ℝ≥0∞)^N * (1 - 3 / 4 : ℝ≥0∞)⁻¹) ∧
        ∃ hs : ∀ f α, (∑' r, (g^(r+1) • μ f α r).variation Set.univ) ≠ ⊤,
        let ν := fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) (hs f α)
        (∀ α, ν 0 α = 0) ∧
        (∀ n α, IsFiniteMeasure (referenceTorus_uvLimitMarkMeasure ν n α).variation ∧
          ∀ᵐ z ∂(referenceTorus_uvLimitMarkMeasure ν n α).variation, z 0 = 0) ∧
        (∑' f, a^f * ∑ α : Fin f → Bool × Bool,
          ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation) ≤
          (B + 2 * B * (1 - 3 / 4 : ℝ≥0∞)⁻¹) *
            (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) *
            (1 - ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹)⁻¹ *
            (1 - 4 * a * ENNReal.ofReal ε)⁻¹ := by
  obtain ⟨κ, ρ, γ, B, hκ, hρ, hγ, hB, H⟩ :=
    referencePlanar_endpoint_evaluate_sourceFree ε hε hsmall
  refine ⟨κ, ρ, γ, B, hκ, hρ, hγ, hB, ?_⟩
  intro g a hg ha
  obtain ⟨μ, hzero, hΔ, hs, hsum⟩ := H g a hg ha
  refine ⟨μ, hΔ, hs, ?_, ?_, hsum⟩
  · intro α
    ext s hS
    simp [referenceUV_sumCoefficients, hzero 0 α, show ¬ (2 ≤ 0 ∧ Even 0) by omega]
  ·
    let A : ℕ → ℕ → ℝ≥0∞ := fun f r =>
      (2 * B * ((ENNReal.ofReal ε)^f * ((ENNReal.ofReal γ)⁻¹)^(r+1))) *
        (1 - 3 / 4 : ℝ≥0∞)⁻¹
    have hθ : (3 / 4 : ℝ≥0∞) < 1 := by
      apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_div]
    have hA : ∀ f r, A f r ≠ ⊤ := by
      intro f r
      have hi : (1 - 3 / 4 : ℝ≥0∞)⁻¹ ≠ ⊤ := by
        simp [ne_of_gt (tsub_pos_iff_lt.mpr hθ)]
      have hγ0 : ENNReal.ofReal γ ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hγ)
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness)
        (ENNReal.mul_ne_top (by finiteness) (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hγ0)))) hi
    apply referencePlanar_endpointMarkFamily_support κ hκ.le A (3/4) hA hθ g μ hs
    intro f hf α r N
    have H := hΔ f hf α r N
    dsimp only at H
    have hj : finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (f + 0)) =
        Sum.inl (⟨0, by omega⟩ : Fin f) := by
      convert finSumFinEquiv_symm_apply_castAdd (n := 0) (⟨0, by omega⟩ : Fin f) using 1
      congr 1
    rw [hj] at H
    convert H using 1 <;> dsimp [A] <;> ring

end TiltedIsing.Impl.RG
