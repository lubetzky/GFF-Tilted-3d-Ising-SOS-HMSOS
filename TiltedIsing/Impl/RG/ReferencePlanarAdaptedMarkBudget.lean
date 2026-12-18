-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedChiralBound
import Mathlib.Tactic

/-! # Adapted sampled mark budget

The retained-leg factors are paid by a larger fugacity in the width-frame
variation estimate. The sampler and pinning hypotheses are stated explicitly;
they are supplied by the width endpoint construction in the remaining assembly.
-/

public section
open MeasureTheory
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- Transfer a width-frame variation reserve through the actual chiral factors
and the sampled-mark estimate. -/
theorem referencePlanar_adaptedMark_budget_of_frame [JetSamplingKernel] :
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
    (∀ n α, IsFiniteMeasure (referenceTorus_uvLimitMarkMeasure μ n α).variation) →
    (∀ n α, ∀ᵐ z ∂(referenceTorus_uvLimitMarkMeasure μ n α).variation, z 0 = 0) →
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
    referencePlanar_endpointMark_normAt_le_of_variation
  refine ⟨cS, c, C, c₀, hcS, hc, hC, hc₀, ?_⟩
  intro D hD hd κ hκ hκc κr ρr hκr hκrc hρr hκs p J g ch ν B μ hfin hpin s a hB
  have hm := (H D hD hd κ hκ hκc κr ρr hκr hκrc hρr hκs p μ hfin hpin).2
  have hv := referencePlanar_adapted_chiralWeighted_bound_of_frame κ a B J g ch ν hB
  change (referencePlanar_physicalAdaptedMark D p μ).normAt κr ρr s ≤ _
  unfold referencePlanar_physicalAdaptedMark
  refine hm.trans ?_
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (by
    calc
      _ ≤ ENNReal.ofReal (s^(-2 : ℝ)) * (‖J*g*(ch false*ch true)‖ₑ * B) :=
        mul_le_mul' le_rfl hv
      _ = _ := by ring))

/-- Scalar transport preserves finite variation and the pinned support needed
by the sampled mark. -/
theorem referencePlanar_adaptedMark_support_of_frame
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (z : ∀ f : ℕ, (Fin f → Bool × Bool) → ℂ)
    (hfin : ∀ f α, IsFiniteMeasure (ν f α).variation)
    (hpin : ∀ (n : ℕ) α, Even (n+2) → ∀ᵐ x ∂(ν (n+2) α).variation,
      x (Sum.inl 0) = 0) :
    ∀ n α, IsFiniteMeasure (referenceTorus_uvLimitMarkMeasure
      (fun f α => z f α • ν f α) n α).variation ∧
      (∀ᵐ x ∂(referenceTorus_uvLimitMarkMeasure
        (fun f α => z f α • ν f α) n α).variation, x 0 = 0) := by
  apply referencePlanar_labelConversion_support
  · intro f α
    haveI := hfin f α
    rw [VectorMeasure.variation_smul]
    infer_instance
  · intro n α he
    rw [VectorMeasure.variation_smul]
    apply Measure.ae_smul_measure _ _
    exact hpin n α he

end TiltedIsing.Impl.RG
