-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarPhysicalPositions
public import TiltedIsing.Impl.RG.ReferencePlanarSamplerBound
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedFrameBudget
import Mathlib.Tactic

/-! # Weighted transport to the sampled physical initial mark -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The all-degree weighted endpoint budget on the physical chart pays a
single polynomial stretch factor, independent of fermionic degree. -/
theorem referencePlanar_positionMap_degreeSum_le
    (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (κ κ' : ℝ) (hκ : 0 ≤ κ)
    (L : ℝ) (hL : 1 ≤ L) (he : ‖e.toContinuousLinearMap‖ ≤ L)
    (hκ' : Real.sqrt L * κ ≤ κ') (a : ℝ≥0∞)
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (hzero : ∀ α, ν 0 α = 0) :
    (∑' f, a^f * ∑ α : Fin f → Bool × Bool, ∫⁻ x, referencePlanar_steinerWeight κ x
      ∂((ν f α).map fun x => e ∘ x).variation) ≤
      ENNReal.ofReal (L^2) * ∑' f, a^f * ∑ α : Fin f → Bool × Bool,
        ∫⁻ x, referencePlanar_steinerWeight κ' x ∂(ν f α).variation := by
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro f
  cases f with
  | zero => simp [hzero]
  | succ f =>
    haveI : Nonempty (Fin (f+1) ⊕ Fin 0) := ⟨Sum.inl 0⟩
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (f+1) → Bool × Bool)))
      (fun α _ =>
      referencePlanar_positionMap_weightedVariation_le e κ κ' hκ L hL he hκ' (ν (f+1) α))
    rw [← Finset.mul_sum] at h
    exact (mul_le_mul' (le_rfl (a := a^(f+1))) h).trans_eq (mul_left_comm _ _ _)

/-- Dropping the empty source slots commutes with the position map. -/
theorem referencePlanar_positionMap_labelConversion
    (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (n : ℕ) (α : Fin (n+2) → Fin 4) :
    referenceTorus_uvLimitMarkMeasure (fun f β => (ν f β).map (fun x => e ∘ x)) n α =
      (referenceTorus_uvLimitMarkMeasure ν n α).map (fun x => e ∘ x) := by
  classical
  have hm {I : Type} [Fintype I] : Measurable (fun x : I → ℝ × ℝ => e ∘ x) :=
    Measurable.of_eval fun i => e.continuous.measurable.comp (measurable_pi_apply i)
  have hd : Measurable (referenceTorus_dropSources (n+2)) :=
    Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i)
  unfold referenceTorus_uvLimitMarkMeasure
  split_ifs
  · ext S hS
    dsimp only
    rw [VectorMeasure.map_apply _ hd hS, VectorMeasure.map_apply _ hm (hd hS),
      VectorMeasure.map_apply _ hm hS, VectorMeasure.map_apply _ hd (hm hS)]
    rfl
  · exact (VectorMeasure.map_zero _).symm

/-- Sample the endpoint on the physical lattice and trim it using the 
sampling kernel whose plateau covers the adapted low region. -/
@[expose] noncomputable def referencePlanar_p115_initialMark
    (D : AdaptedInfraredCutoffData)
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) : JetKernel D.shell.p :=
  letI : JetSamplingKernel := jetF54SamplingKernel D
  referencePlanar_initialMark D.shell D.shell.p (JetSamplingKernel.kernel D.shell 0)
    (referencePlanar_endpointMarks ν)

/-- At fixed width and scale, the variation estimate at a compatible
exponent controls the actual mark after inverse position transport. -/
theorem referencePlanar_p115_initialMark_bound_of_variation
    (D : AdaptedInfraredCutoffData) :
    ∃ cS c C₀ c₀ : ℝ, 1 ≤ cS ∧ 0 < c ∧ 0 < C₀ ∧ 0 < c₀ ∧
    ∀ (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (L : ℝ), 1 ≤ L → ‖e.toContinuousLinearMap‖ ≤ L →
    ∀ κ κ' κr ρr : ℝ, 0 ≤ κ → √L * κ ≤ κ' →
      κ ≤ c₀ * √(infraredScale D.shell 0) / 4 →
      0 < κr → κr ≤ c → 0 ≤ ρr → κr * √(infraredScale D.shell 0) ≤ κ →
    ∀ (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
    (∀ α, ν 0 α = 0) →
    (∀ n α, IsFiniteMeasure (referenceTorus_uvLimitMarkMeasure ν n α).variation ∧
      ∀ᵐ z ∂(referenceTorus_uvLimitMarkMeasure ν n α).variation, z 0 = 0) →
    let s := infraredScale D.shell 0
    let a := ENNReal.ofReal (2 * ρr * √s) *
      ENNReal.ofReal ((2 + 48 / (c₀ * √s / 2)^4) * C₀)
    let V := referencePlanar_p115_initialMark D (fun f α => (ν f α).map
      (fun x => e ∘ x))
    V.IsIrrelevant ∧ V.normAt κr ρr s ≤
      ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κr^4) *
        (ENNReal.ofReal (s^(-2 : ℝ)) * (ENNReal.ofReal (L^2) *
          ∑' f, a^f * ∑ α : Fin f → Bool × Bool,
            ∫⁻ x, referencePlanar_steinerWeight κ' x ∂(ν f α).variation))) := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  obtain ⟨cS,c,C₀,c₀,hcS,hc,hC₀,hc₀,H⟩ :=
    referencePlanar_samplingKernel_endpointMark_normAt_le_of_variation
  refine ⟨cS,c,C₀,c₀,hcS,hc,hC₀,hc₀,?_⟩
  intro e L hL he κ κ' κr ρr hκ hκ' hκc hκr hκrc hρr hκs ν hzero hsupport s a V
  have H' := H D.shell (jetF54SamplingKernel_valid D 0) κ hκ hκc κr ρr hκr hκrc hρr
    (by linarith) D.shell.p (fun f α => (ν f α).map (fun x => e ∘ x))
    (fun n α => by
      rw [referencePlanar_positionMap_labelConversion]
      haveI := (hsupport n α).1
      infer_instance)
    (fun n α => by
      rw [referencePlanar_positionMap_labelConversion]
      exact referencePlanar_positionMap_pin e 0 _ (hsupport n α).2)
  refine ⟨H'.1, H'.2.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (mul_le_mul' le_rfl ?_)))⟩
  exact referencePlanar_positionMap_degreeSum_le e κ κ' hκ L hL he hκ' a ν hzero

end TiltedIsing.Impl.RG
