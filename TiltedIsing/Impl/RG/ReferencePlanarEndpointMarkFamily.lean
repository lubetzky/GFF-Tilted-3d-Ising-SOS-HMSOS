-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointSupport
import Mathlib.Tactic

/-! # Pinned planar endpoint family for the initial marks -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The evaluated endpoint series is finite and pinned after the label
conversion. The input cutoff estimate is the one supplied by the planar
endpoint evaluation. -/
theorem referencePlanar_endpointMarkFamily_support
    (κ : ℝ) (hκ : 0 ≤ κ) (A : ℕ → ℕ → ℝ≥0∞) (θ : ℝ≥0∞)
    (hA : ∀ f r, A f r ≠ ⊤) (hθ : θ < 1) (g : ℂ)
    (μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hs : ∀ f α, (∑' r, (g^(r+1) • μ f α r).variation Set.univ) ≠ ⊤)
    (hΔ : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂
        (μ f α r - referencePlanar_coefficient (r := r+1)
          (Fin.elim0 : Fin 0 → Bool) α 0 N (Sum.inl ⟨0, by omega⟩)).variation) ≤
        A f r * θ^N) :
    let ν := fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) (hs f α)
    ∀ n α, IsFiniteMeasure (referenceTorus_uvLimitMarkMeasure ν n α).variation ∧
      (∀ᵐ z ∂(referenceTorus_uvLimitMarkMeasure ν n α).variation, z 0 = 0) := by
  intro ν n α
  apply referencePlanar_labelConversion_support ν
  · intro f β
    exact referencePlanar_endpointSeries_finite _ (hs f β)
  · intro m β he
    apply referencePlanar_endpointSeries_anchor_ae (by omega) κ hκ (A (m+2)) θ (hA (m+2)) hθ β g
      (μ (m+2) β) (hs (m+2) β)
    intro r N
    exact hΔ (m+2) ⟨by omega, he⟩ β r N

/-- Label conversion and the shift from degree `f` to `n + 2` do not
increase the weighted degree sum. -/
theorem referencePlanar_endpointMarkFamily_degreeSum
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (κ ρ s : ℝ) (hρ : 0 ≤ ρ) (hs : 0 < s) (B : ℝ≥0∞) :
    (∑' n : ℕ, ENNReal.ofReal ((2*ρ)^(n+2) * s^((n+2 : ℝ)/2-2)) *
      ∑ α : Fin (n+2) → Fin 4, B^(n+2) *
        ∫⁻ x, referencePlanar_steinerWeight κ x ∂
          (referenceTorus_uvLimitMarkMeasure ν n α).variation) ≤
    ENNReal.ofReal (s^(-2 : ℝ)) *
      ∑' f : ℕ, (ENNReal.ofReal (2*ρ * Real.sqrt s)*B)^f *
        ∑ α : Fin f → Bool × Bool,
          ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation := by
  let G : ℕ → ℝ≥0∞ := fun f => (ENNReal.ofReal (2*ρ * Real.sqrt s)*B)^f *
    ∑ α : Fin f → Bool × Bool, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation
  have hterm (n : ℕ) :
      ENNReal.ofReal ((2*ρ)^(n+2) * s^((n+2 : ℝ)/2-2)) *
        ∑ α : Fin (n+2) → Fin 4, B^(n+2) *
          ∫⁻ x, referencePlanar_steinerWeight κ x ∂
            (referenceTorus_uvLimitMarkMeasure ν n α).variation ≤
      ENNReal.ofReal (s^(-2 : ℝ)) * G (n+2) := by
    let e : (Fin (n+2) → Fin 4) ≃ (Fin (n+2) → Bool × Bool) :=
      Equiv.arrowCongr (Equiv.refl _) referenceTorus_labelEquiv.symm
    have hsum : (∑ α : Fin (n+2) → Fin 4,
        ∫⁻ x, referencePlanar_steinerWeight κ x ∂
          (ν (n+2) (referenceTorus_jetToLabel ∘ α)).variation) =
        ∑ α : Fin (n+2) → Bool × Bool,
          ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν (n+2) α).variation :=
      Fintype.sum_equiv e _ _ fun α => rfl
    rw [referenceTorus_rowNorm_prefactor (2*ρ) s (by positivity) hs n, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    calc _ ≤ ENNReal.ofReal (2*ρ * Real.sqrt s)^(n+2) *
        ∑ α : Fin (n+2) → Fin 4, B^(n+2) *
          ∫⁻ x, referencePlanar_steinerWeight κ x ∂
            (ν (n+2) (referenceTorus_jetToLabel ∘ α)).variation :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun α _ => mul_le_mul' le_rfl
        (referencePlanar_labelConversion_weight_le ν κ n α))
      _ = G (n+2) := by
        rw [← Finset.mul_sum, hsum]
        simp only [G, mul_pow]
        ring
  calc _ ≤ ∑' n : ℕ, ENNReal.ofReal (s^(-2 : ℝ)) * G (n+2) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (s^(-2 : ℝ)) * ∑' n : ℕ, G (n+2) := ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 2) G)

end TiltedIsing.Impl.RG
