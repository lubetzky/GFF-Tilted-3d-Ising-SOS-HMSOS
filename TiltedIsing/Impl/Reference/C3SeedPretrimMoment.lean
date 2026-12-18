-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarSamplerBound
import Mathlib.Tactic

/-! # The sampled continuum endpoint before subtraction -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The same row bound used for subtraction controls both position
moments before subtraction. The estimate is on the actual full
lattice sample and allows the phase convention of the relative
coefficient to be chosen independently (the proof of Lemma 5.49 [`lem:gaussian-uv-input`]). -/
theorem packet7C3_sampledPretrim_initialMomentNorm_le [JetSamplingKernel] :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧
    ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 →
    ∀ κ : ℝ, 0 ≤ κ → κ ≤ c₀ * Real.sqrt (infraredScale D 0) / 4 →
    ∀ κr ρr : ℝ, 0 < κr → 0 ≤ ρr →
      2 * κr * Real.sqrt (infraredScale D 0) ≤ 2 * κ →
    ∀ (p pPhase : Fin 2 → ℝ × ℝ)
      (μ : (n : ℕ) → (Fin (n + 1) → Fin 4) → VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ),
      (∀ n ℓ, IsFiniteMeasure (μ n ℓ).variation) →
      (∀ n ℓ, ∀ᵐ u ∂(μ n ℓ).variation, u 0 = 0) →
      let s := infraredScale D 0
      let B := ENNReal.ofReal ((2 + 48 / (c₀ * Real.sqrt s / 2) ^ 4) * C)
      let k := JetSamplingKernel.kernel D 0
      (JetKernel.ofRelative p (referencePlanar_markRelative pPhase k μ)).initialMomentNorm κr ρr s ≤
        ENNReal.ofReal (2 + 48 / κr ^ 4) *
          ∑' n : ℕ, ENNReal.ofReal ((2 * ρr) ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
            ∑ ℓ : Fin (n + 2) → Fin 4, B ^ (n + 2) *
              ∫⁻ u, ENNReal.ofReal (letI : DecidableEq (ℝ × ℝ) := Classical.decEq _;
                referenceUV_steinerTupleWeight κ u) ∂(μ (n + 1) ℓ).variation := by
  let spatialDecidableEq : DecidableEq (ℝ × ℝ) := Classical.decEq _
  obtain ⟨C, c₀, hC, hc₀, hrow⟩ := referencePlanar_samplingKernel_steinerRow_le
  refine ⟨C, c₀, hC, hc₀, ?_⟩
  intro D hD κ hκ hκc κr ρr hκr hρr hκs p pPhase μ hfin hpin s B k
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hk : Measurable k := (JetSamplingKernel.continuous D 0).measurable
  have hr := hrow D 0 hD κ hκ hκc
  let f := referencePlanar_markRelative pPhase k μ
  have hM := referencePlanar_ofRelative_initialMomentNorm_le p f κr ρr s hκr hs.le
  refine hM.trans (mul_le_mul' le_rfl ?_)
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hR := referencePlanar_markRelative_mass_le κ (2 * κr) s (by positivity) hs.le hκs pPhase k μ n
  have hrows (ℓ : Fin (n + 2) → Fin 4) := by
    let finiteRow := hfin (n + 1) ℓ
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

/-- The initial moment norm controls the ordinary degree norm of the
same pretrim kernel, at the same degree and spatial weights. -/
theorem packet7C3_pretrim_normAt_le_initialMomentNorm
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ ρ s : ℝ) (hs : 0 ≤ s) :
    K.normAt κ ρ s ≤ K.initialMomentNorm κ ρ s := by
  unfold JetKernel.normAt JetKernel.initialMomentNorm
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_right
  apply (K.degreeNorm_le_initialMomentMass κ s hs n).trans
  apply mul_le_mul_left
  apply ENNReal.inv_le_inv.mpr
  exact_mod_cast Nat.factorial_le (show n + 1 ≤ n + 2 by omega)

/-- The full pretrim sample is bounded by the endpoint mass after 
label conversion. The estimate uses precisely the degree weight of the
pretrim norm, so it can be applied with the reserve for normalization. -/
theorem packet7C3_sampledPretrim_normAt_le_of_endpointMass [JetSamplingKernel] :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧
    ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 →
    ∀ κ : ℝ, 0 ≤ κ → κ ≤ c₀ * Real.sqrt (infraredScale D 0) / 4 →
    ∀ κr ρr : ℝ, 0 < κr → 0 ≤ ρr →
      2 * κr * Real.sqrt (infraredScale D 0) ≤ 2 * κ →
    ∀ (p pPhase : Fin 2 → ℝ × ℝ)
      (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
        VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
      (∀ n α, IsFiniteMeasure (referencePlanar_endpointMarks ν n α).variation) →
      (∀ n α, ∀ᵐ z ∂(referencePlanar_endpointMarks ν n α).variation, z 0 = 0) →
      let s := infraredScale D 0
      let B := ENNReal.ofReal ((2 + 48 / (c₀ * Real.sqrt s / 2)^4) * C)
      let k := JetSamplingKernel.kernel D 0
      (JetKernel.ofRelative p
        (referencePlanar_markRelative pPhase k (referencePlanar_endpointMarks ν))).normAt κr ρr s ≤
        ENNReal.ofReal (2 + 48 / κr^4) * (ENNReal.ofReal (s^(-2 : ℝ)) *
          ∑' f : ℕ, (ENNReal.ofReal (2*ρr * Real.sqrt s)*B)^f *
            ∑ α, ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation) := by
  classical
  obtain ⟨C,c₀,hC,hc₀,H⟩ := packet7C3_sampledPretrim_initialMomentNorm_le
  refine ⟨C,c₀,hC,hc₀,?_⟩
  intro D hD κ hκ hκc κr ρr hκr hρr hκs p pPhase ν hfin hpin s B k
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  refine (packet7C3_pretrim_normAt_le_initialMomentNorm _ κr ρr s hs.le).trans
    ((H D hD κ hκ hκc κr ρr hκr hρr hκs p pPhase _ hfin hpin).trans (mul_le_mul' le_rfl ?_))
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
