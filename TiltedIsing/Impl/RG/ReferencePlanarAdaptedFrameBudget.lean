-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedMarkBudget

/-! # Frame support and adapted mark budget -/

public section
open MeasureTheory
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The frame endpoint's finite variation and pinning supply the sampler's
support hypotheses after the chiral transport. -/
theorem referencePlanar_adaptedMark_budget_of_frame_support [JetSamplingKernel] :
    ∃ cS c C c₀ : ℝ, 1 ≤ cS ∧ 0 < c ∧ 0 < C ∧ 0 < c₀ ∧
    ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 →
      2 * infraredScale D 0 ≤ 1 →
    ∀ κ : ℝ, 0 ≤ κ → κ ≤ c₀ * Real.sqrt (infraredScale D 0) / 4 →
    ∀ κr ρr : ℝ, 0 < κr → κr ≤ c → 0 ≤ ρr →
      2 * κr * Real.sqrt (infraredScale D 0) ≤ 2 * κ →
    ∀ (p : Fin 2 → ℝ × ℝ) (J g : ℂ) (ch : Bool → ℂ)
      (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
        VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (B : ℝ≥0∞),
    let μ := fun f α => (J * g * (ch false * ch true) *
      (∏ i, if (α i).2 then ch (α i).1 else 1)⁻¹) • ν f α
    (∀ f α, IsFiniteMeasure (ν f α).variation) →
    (∀ (n : ℕ) α, Even (n+2) → ∀ᵐ x ∂(ν (n+2) α).variation,
      x (Sum.inl 0) = 0) →
    let s := infraredScale D 0
    let a := ENNReal.ofReal (2 * ρr * Real.sqrt s) *
      ENNReal.ofReal ((2 + 48 / (c₀ * Real.sqrt s / 2)^4) * C)
    (∑' f, (a * max 1 (max ‖(ch false)⁻¹‖ₑ ‖(ch true)⁻¹‖ₑ))^f *
      ∑ α : Fin f → Bool × Bool,
        ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation) ≤ B →
    (referencePlanar_physicalAdaptedMark D p μ).normAt κr ρr s ≤
      ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κr^4) *
        (ENNReal.ofReal (s^(-2 : ℝ)) * ‖J*g*(ch false*ch true)‖ₑ * B)) := by
  obtain ⟨cS, c, C, c₀, hcS, hc, hC, hc₀, H⟩ :=
    referencePlanar_adaptedMark_budget_of_frame
  refine ⟨cS, c, C, c₀, hcS, hc, hC, hc₀, ?_⟩
  intro D hD hd κ hκ hκc κr ρr hκr hκrc hρr hκs p J g ch ν B μ hfin hpin s a hB
  have hs := referencePlanar_adaptedMark_support_of_frame ν
    (fun f α => J * g * (ch false * ch true) *
      (∏ i, if (α i).2 then ch (α i).1 else 1)⁻¹) hfin hpin
  exact H D hD hd κ hκ hκc κr ρr hκr hκrc hρr hκs p J g ch ν B
    (fun n α => (hs n α).1) (fun n α => (hs n α).2) hB

/-- Label conversion commutes with a degree- and word-dependent scalar. -/
theorem referencePlanar_labelConversion_smul
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (z : ∀ f : ℕ, (Fin f → Bool × Bool) → ℂ)
    (n : ℕ) (α : Fin (n+2) → Fin 4) :
    referenceTorus_uvLimitMarkMeasure (fun f α => z f α • ν f α) n α =
      z (n+2) (referenceTorus_jetToLabel ∘ α) •
        referenceTorus_uvLimitMarkMeasure ν n α := by
  classical
  unfold referenceTorus_uvLimitMarkMeasure
  split_ifs <;> simp [VectorMeasure.map_smul]

/-- The converted frame endpoint retains finite variation and pinning after
multiplication by the transported external-leg factors. -/
theorem referencePlanar_adaptedMark_support_of_converted_frame
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (z : ∀ f : ℕ, (Fin f → Bool × Bool) → ℂ)
    (h : ∀ n α, IsFiniteMeasure (referenceTorus_uvLimitMarkMeasure ν n α).variation ∧
      (∀ᵐ x ∂(referenceTorus_uvLimitMarkMeasure ν n α).variation, x 0 = 0)) :
    ∀ n α, IsFiniteMeasure (referenceTorus_uvLimitMarkMeasure
      (fun f α => z f α • ν f α) n α).variation ∧
      (∀ᵐ x ∂(referenceTorus_uvLimitMarkMeasure
        (fun f α => z f α • ν f α) n α).variation, x 0 = 0) := by
  intro n α
  rw [referencePlanar_labelConversion_smul, VectorMeasure.variation_smul]
  haveI := (h n α).1
  constructor
  · infer_instance
  · apply Measure.ae_smul_measure _ _
    exact (h n α).2

/-- The sampled budget uses precisely the converted endpoint support. -/
theorem referencePlanar_adaptedMark_budget_of_converted_frame [JetSamplingKernel] :
    ∃ cS c C c₀ : ℝ, 1 ≤ cS ∧ 0 < c ∧ 0 < C ∧ 0 < c₀ ∧
    ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 →
      2 * infraredScale D 0 ≤ 1 →
    ∀ κ : ℝ, 0 ≤ κ → κ ≤ c₀ * Real.sqrt (infraredScale D 0) / 4 →
    ∀ κr ρr : ℝ, 0 < κr → κr ≤ c → 0 ≤ ρr →
      2 * κr * Real.sqrt (infraredScale D 0) ≤ 2 * κ →
    ∀ (p : Fin 2 → ℝ × ℝ) (J g : ℂ) (ch : Bool → ℂ)
      (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
        VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (B : ℝ≥0∞),
    let μ := fun f α => (J * g * (ch false * ch true) *
      (∏ i, if (α i).2 then ch (α i).1 else 1)⁻¹) • ν f α
    (∀ n α, IsFiniteMeasure (referenceTorus_uvLimitMarkMeasure ν n α).variation ∧
      (∀ᵐ x ∂(referenceTorus_uvLimitMarkMeasure ν n α).variation, x 0 = 0)) →
    let s := infraredScale D 0
    let a := ENNReal.ofReal (2 * ρr * Real.sqrt s) *
      ENNReal.ofReal ((2 + 48 / (c₀ * Real.sqrt s / 2)^4) * C)
    (∑' f, (a * max 1 (max ‖(ch false)⁻¹‖ₑ ‖(ch true)⁻¹‖ₑ))^f *
      ∑ α : Fin f → Bool × Bool,
        ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation) ≤ B →
    (referencePlanar_physicalAdaptedMark D p μ).normAt κr ρr s ≤
      ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κr^4) *
        (ENNReal.ofReal (s^(-2 : ℝ)) * ‖J*g*(ch false*ch true)‖ₑ * B)) := by
  obtain ⟨cS, c, C, c₀, hcS, hc, hC, hc₀, H⟩ :=
    referencePlanar_adaptedMark_budget_of_frame
  refine ⟨cS, c, C, c₀, hcS, hc, hC, hc₀, ?_⟩
  intro D hD hd κ hκ hκc κr ρr hκr hκrc hρr hκs p J g ch ν B μ hsupport s a hB
  have hs := referencePlanar_adaptedMark_support_of_converted_frame ν
    (fun f α => J * g * (ch false * ch true) *
      (∏ i, if (α i).2 then ch (α i).1 else 1)⁻¹) hsupport
  exact H D hD hd κ hκ hκc κr ρr hκr hκrc hρr hκs p J g ch ν B
    (fun n α => (hs n α).1) (fun n α => (hs n α).2) hB

end TiltedIsing.Impl.RG
