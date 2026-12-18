-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarSamplerBound
import all TiltedIsing.Impl.RG.ReferencePlanarSamplerBound
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusBulkLift
import Mathlib.Tactic

/-! # Variation bound in the native quasi-momentum gauge -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The trim of a phase-free pinned sample, with the physical Fermi
points retained in the translation law of the jet carrier. -/
@[expose] noncomputable def packet7C3PhaseFreeInitialMark [JetSamplingKernel]
    (D : InfraredShellData) (p : Fin 2 → ℝ × ℝ) (k : ℝ × ℝ → ℂ)
    (μ : (n : ℕ) → (Fin (n + 1) → Fin 4) → VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) :
    JetKernel p :=
  (JetKernel.ofRelative p (referencePlanar_markRelative 0 k μ)).trim D 0

private theorem packet7C3PhaseFree_initialMark_normAt_le_of_variation [JetSamplingKernel] :
    ∃ cS c C c₀ : ℝ, 1 ≤ cS ∧ 0 < c ∧ 0 < C ∧ 0 < c₀ ∧
    ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 →
    ∀ κ : ℝ, 0 ≤ κ → κ ≤ c₀ * Real.sqrt (infraredScale D 0) / 4 →
    ∀ κr ρr : ℝ, 0 < κr → κr ≤ c → 0 ≤ ρr →
      2 * κr * Real.sqrt (infraredScale D 0) ≤ 2 * κ →
    ∀ (p : Fin 2 → ℝ × ℝ)
      (μ : (n : ℕ) → (Fin (n + 1) → Fin 4) → VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ),
      (∀ n ℓ, IsFiniteMeasure (μ n ℓ).variation) →
      (∀ n ℓ, ∀ᵐ u ∂(μ n ℓ).variation, u 0 = 0) →
      let s := infraredScale D 0
      let B := ENNReal.ofReal ((2 + 48 / (c₀ * Real.sqrt s / 2) ^ 4) * C)
      let k := JetSamplingKernel.kernel D 0
      (packet7C3PhaseFreeInitialMark D p k μ).IsIrrelevant ∧
      (packet7C3PhaseFreeInitialMark D p k μ).normAt κr ρr s ≤
        ENNReal.ofReal (3 * cS) * (ENNReal.ofReal (2 + 48 / κr ^ 4) *
          ∑' n : ℕ, ENNReal.ofReal ((2 * ρr) ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
            ∑ ℓ : Fin (n + 2) → Fin 4, B ^ (n + 2) *
              ∫⁻ u, ENNReal.ofReal (letI : DecidableEq (ℝ × ℝ) := Classical.decEq _;
                referenceUV_steinerTupleWeight κ u) ∂(μ (n + 1) ℓ).variation) := by
  let _ : DecidableEq (ℝ × ℝ) := Classical.decEq _
  obtain ⟨cS, c, hcS, hc, htrim⟩ := JetKernel.trim_initialMomentNorm_le
  obtain ⟨C, c₀, hC, hc₀, hrow⟩ := referencePlanar_samplingKernel_steinerRow_le
  refine ⟨cS, c, C, c₀, hcS, hc, hC, hc₀, ?_⟩
  intro D hD κ hκ hκc κr ρr hκr hκrc hρr hκs p μ hfin hpin s B k
  refine ⟨JetKernel.trim_isIrrelevant _ D 0, ?_⟩
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hk : Measurable k := (JetSamplingKernel.continuous D 0).measurable
  have hr := hrow D 0 hD κ hκ hκc
  let f := referencePlanar_markRelative 0 k μ
  have hT := htrim κr hκr.le hκrc D 0 hD ρr p (JetKernel.ofRelative p f)
  have hM := referencePlanar_ofRelative_initialMomentNorm_le p f κr ρr s hκr hs.le
  refine hT.trans (mul_le_mul' le_rfl (hM.trans (mul_le_mul' le_rfl ?_)))
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hR := referencePlanar_markRelative_mass_le κ (2 * κr) s (by positivity) hs.le hκs 0 k μ n
  have hrows (ℓ : Fin (n + 2) → Fin 4) := by
    haveI := hfin (n + 1) ℓ
    exact referencePlanar_sampledValue_weighted_le κ hκ k hk B hr (n + 1) (μ (n + 1) ℓ)
      (hpin (n + 1) ℓ)
  have hW := finiteVolume_degreeWeight_factorial_le ρr s hρr hs n
  have hfac0 : ((Nat.factorial (n + 2) : ℝ≥0∞)) ≠ 0 := by simp [Nat.factorial_ne_zero]
  have hfact : ((Nat.factorial (n + 2) : ℝ≥0∞)) ≠ ⊤ := by simp
  calc ENNReal.ofReal (ρr ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
        ((Nat.factorial (n + 1) : ℝ≥0∞)⁻¹ * jetRelativeMass f (2 * κr) s (n + 1))
      = (ENNReal.ofReal (ρr ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
          (Nat.factorial (n + 1) : ℝ≥0∞)⁻¹) * jetRelativeMass f (2 * κr) s (n + 1) := by ring
    _ ≤ (ENNReal.ofReal ((2 * ρr) ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
          (Nat.factorial (n + 2) : ℝ≥0∞)⁻¹) *
        ((Nat.factorial (n + 2) : ℝ≥0∞) * ∑ ℓ : Fin (n + 2) → Fin 4,
          B ^ (n + 1 + 1) * ∫⁻ u, ENNReal.ofReal (referenceUV_steinerTupleWeight κ u)
            ∂(μ (n + 1) ℓ).variation) :=
        mul_le_mul' hW (hR.trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun ℓ _ => hrows ℓ)))
    _ = _ := by
      rw [mul_assoc, ← mul_assoc (Nat.factorial (n + 2) : ℝ≥0∞)⁻¹,
        ENNReal.inv_mul_cancel hfac0 hfact, one_mul]

/-- The endpoint degree sum controls the initial norm with the same
sampler in the interpolation kernel and in the trim. -/
theorem packet7C3PhaseFree_endpointMark_normAt_le_of_variation [JetSamplingKernel] :
    ∃ cS c C c₀ : ℝ, 1 ≤ cS ∧ 0 < c ∧ 0 < C ∧ 0 < c₀ ∧
    ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 →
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
      let k := JetSamplingKernel.kernel D 0
      (packet7C3PhaseFreeInitialMark D p k (referencePlanar_endpointMarks ν)).IsIrrelevant ∧
      (packet7C3PhaseFreeInitialMark D p k (referencePlanar_endpointMarks ν)).normAt κr ρr s ≤
        ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κr^4) *
          (ENNReal.ofReal (s^(-2 : ℝ)) *
            ∑' f : ℕ, (ENNReal.ofReal (2*ρr * Real.sqrt s)*B)^f *
              ∑ α : Fin f → Bool × Bool,
                ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation)) := by
  classical
  obtain ⟨cS, c, C, c₀, hcS, hc, hC, hc₀, H⟩ :=
    packet7C3PhaseFree_initialMark_normAt_le_of_variation
  refine ⟨cS, c, C, c₀, hcS, hc, hC, hc₀, ?_⟩
  intro D hD κ hκ hκc κr ρr hκr hκrc hρr hκs p ν hfin hpin s B k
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
  obtain ⟨hi, hb⟩ := H D hD κ hκ hκc κr ρr hκr hκrc hρr hκs p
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

end TiltedIsing.Impl.Reference
