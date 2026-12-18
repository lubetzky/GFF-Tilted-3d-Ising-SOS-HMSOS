-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointMarkBound
public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
import Mathlib.Tactic

/-! # Initial mark sampling on the plateau

The Steiner row and initial variation estimates depend on the row bound
and continuity of the sampling kernel. This permits the enlarged plateau
on the adaptive carrier to be used for both interpolation and trimming.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The fixed-scale Steiner row estimate for any valid sampler. -/
theorem referencePlanar_samplingKernel_steinerRow_le [JetSamplingKernel] :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (D : InfraredShellData) (h : ℕ),
      JetSamplingKernel.Valid D h → ∀ κ : ℝ, 0 ≤ κ →
      κ ≤ c * Real.sqrt (infraredScale D h) / 4 → ∀ x : ℝ × ℝ,
      (∑' z : ℤ × ℤ, ENNReal.ofReal
        (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z)) *
          ‖JetSamplingKernel.kernel D h
            (x - rgIntegerDisplacement z)‖ₑ) ≤
        ENNReal.ofReal ((2 + 48 / (c * Real.sqrt (infraredScale D h) / 2) ^ 4) * C) := by
  obtain ⟨C, c, hC, hc, hb⟩ := JetSamplingKernel.row_bound
  refine ⟨C, c, hC, hc, ?_⟩
  intro D h hd κ hκ hκc x
  let s := infraredScale D h
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  let σ := Real.sqrt s
  have hσ : 0 < σ := Real.sqrt_pos.mpr hs
  let β := c * σ / 2
  have hβ : 0 < β := by positivity
  let A := 2 + 48 / β ^ 4
  let k := JetSamplingKernel.kernel D h
  have hpt (z : ℤ × ℤ) :
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ x (rgIntegerDisplacement z)) ≤
        ENNReal.ofReal A * ENNReal.ofReal
          (Real.exp (c * Real.sqrt (s * ‖x - rgIntegerDisplacement z‖))) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    let d := ‖x - rgIntegerDisplacement z‖
    let u := Real.sqrt d
    have hd0 : 0 ≤ d := norm_nonneg _
    have hu0 : 0 ≤ u := Real.sqrt_nonneg d
    have hud : u ^ 2 = d := Real.sq_sqrt hd0
    have hsd : Real.sqrt (s * d) = σ * u := Real.sqrt_mul hs.le d
    have hpoly := referenceTorus_sq_one_add_sq_le_exp β hβ u hu0
    have hκu : 2 * κ * u ≤ β * u := by
      apply mul_le_mul_of_nonneg_right _ hu0
      dsimp [β]
      linarith
    unfold referenceUV_steinerEdgeWeight
    rw [dist_eq_norm]
    change (1 + d) ^ 2 * Real.exp (2 * κ * u) ≤ A * Real.exp (c * Real.sqrt (s * d))
    rw [hsd, ← hud]
    calc
      (1 + u ^ 2) ^ 2 * Real.exp (2 * κ * u) ≤ (A * Real.exp (β * u)) * Real.exp (β * u) :=
        mul_le_mul hpoly (Real.exp_le_exp.mpr hκu) (by positivity) (by positivity)
      _ = A * Real.exp (c * (σ * u)) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp [β]
        ring
  have hrow := hb D h hd c hc.le le_rfl x
  calc
    _ ≤ ∑' z : ℤ × ℤ, ENNReal.ofReal A * (‖k (x - rgIntegerDisplacement z)‖ₑ *
        ENNReal.ofReal (Real.exp (c * Real.sqrt (s * ‖x - rgIntegerDisplacement z‖)))) := by
      apply ENNReal.tsum_le_tsum
      intro z
      refine (mul_le_mul' (hpt z) le_rfl).trans_eq ?_
      ring
    _ = ENNReal.ofReal A * ∑' z : ℤ × ℤ, ‖k (x - rgIntegerDisplacement z)‖ₑ *
        ENNReal.ofReal (Real.exp (c * Real.sqrt (s * ‖x - rgIntegerDisplacement z‖))) :=
      ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal C := mul_le_mul' le_rfl hrow
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

/-- Interpolation and trimming using the same valid sampler obey the
initial weighted-variation estimate. -/
theorem referencePlanar_samplingKernel_initialMark_normAt_le_of_variation [JetSamplingKernel] :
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
      (referencePlanar_initialMark D p k μ).IsIrrelevant ∧
      (referencePlanar_initialMark D p k μ).normAt κr ρr s ≤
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
  refine ⟨referencePlanar_initialMark_isIrrelevant D p k μ, ?_⟩
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hk : Measurable k := (JetSamplingKernel.continuous D 0).measurable
  have hr := hrow D 0 hD κ hκ hκc
  let f := referencePlanar_markRelative p k μ
  have hT := htrim κr hκr.le hκrc D 0 hD ρr p (referencePlanar_sampledKernel p k μ)
  have hM := referencePlanar_ofRelative_initialMomentNorm_le p f κr ρr s hκr hs.le
  refine hT.trans (mul_le_mul' le_rfl (hM.trans (mul_le_mul' le_rfl ?_)))
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hR := referencePlanar_markRelative_mass_le κ (2 * κr) s (by positivity) hs.le hκs p k μ n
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
theorem referencePlanar_samplingKernel_endpointMark_normAt_le_of_variation [JetSamplingKernel] :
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
      (referencePlanar_initialMark D p k (referencePlanar_endpointMarks ν)).IsIrrelevant ∧
      (referencePlanar_initialMark D p k (referencePlanar_endpointMarks ν)).normAt κr ρr s ≤
        ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κr^4) *
          (ENNReal.ofReal (s^(-2 : ℝ)) *
            ∑' f : ℕ, (ENNReal.ofReal (2*ρr * Real.sqrt s)*B)^f *
              ∑ α : Fin f → Bool × Bool,
                ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation)) := by
  classical
  obtain ⟨cS, c, C, c₀, hcS, hc, hC, hc₀, H⟩ :=
    referencePlanar_samplingKernel_initialMark_normAt_le_of_variation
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

end TiltedIsing.Impl.RG
