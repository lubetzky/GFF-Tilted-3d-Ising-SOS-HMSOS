-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlane
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticeScaledRow
import Mathlib.Tactic

/-! # Scaled physical-lattice rows on the selected C.3 chart

The proof of Lemma 5.49 [`lem:gaussian-uv-input`]. In the shell-scale position norm, the
inverse change of length units cancels the first shell scale. The
remaining matrix has entries equal to the original oriented velocities.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG

/-- The canonical initial length factor is positive on the selected chart. -/
theorem packet7C3PositionScale_pos (G : AdaptedInfraredCutoffData) :
    0 < packet7InitialRadius G / 2 := by
  unfold packet7InitialRadius
  exact div_pos (div_pos (mul_pos (by norm_num) G.shell.dStar.property)
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos G))) (by norm_num)

/-- The selected physical position map expressed in the initial shell units. -/
@[expose] noncomputable def packet7C3ScaledPhysicalPosition (G : AdaptedInfraredCutoffData) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let s := packet7InitialRadius G / 2
  let σ := infraredScale G.shell 0
  let hσ : 0 < σ := div_pos G.shell.dStar.property (by positivity)
  (nativeUVC3PositionEquiv (packet7C3Parameters G) s (packet7C3PositionScale_pos G)).symm.trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 σ hσ.ne'))

/-- In these units the inverse position map involves only the velocities.
In particular its operator norm has no inverse power of the scale. -/
theorem packet7C3ScaledPhysicalPosition_apply (G : AdaptedInfraredCutoffData) (x : ℝ × ℝ) :
    let P := packet7C3Parameters G
    packet7C3ScaledPhysicalPosition G x =
      (-P.alpha2 * x.1 + P.alpha1 * x.2, -P.beta2 * x.1 + P.beta1 * x.2) := by
  intro P
  let σ := infraredScale G.shell 0
  let s := packet7InitialRadius G / 2
  have hs : 0 < s := packet7C3PositionScale_pos G
  have hP : P.sqrtDisc = Real.sqrt (referenceLatticeOrientedMatrix G).det := by
    rw [GMT20Parameters.sqrtDisc, packet7C3_discriminant_eq]
  have hs' : s = σ / P.sqrtDisc := by
    unfold s σ packet7InitialRadius infraredScale
    rw [hP, pow_zero, div_one]
    ring
  have hσs : σ * s⁻¹ = P.sqrtDisc := by
    rw [← div_eq_mul_inv]
    apply (div_eq_iff hs.ne').mpr
    rw [hs']
    field_simp [P.sqrtDisc_pos.ne']
  change σ • P.chartInvTranspose (s⁻¹ • x) = _
  have hscalar : σ * (P.sqrtDisc⁻¹ * s⁻¹) = 1 := by
    rw [mul_comm P.sqrtDisc⁻¹, ← mul_assoc, hσs, mul_inv_cancel₀ P.sqrtDisc_pos.ne']
  ext <;> simp only [chartInvTranspose, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination (-P.alpha2 * x.1 + P.alpha1 * x.2) * hscalar
  · linear_combination (-P.beta2 * x.1 + P.beta1 * x.2) * hscalar

/-- A norm bound on the physical position map that is uniform on bounded
families of the oriented velocities. -/
theorem packet7C3ScaledPhysicalPosition_norm_le (G : AdaptedInfraredCutoffData) :
    let P := packet7C3Parameters G
    ‖(packet7C3ScaledPhysicalPosition G).toContinuousLinearMap‖ ≤
      max (|P.alpha2| + |P.alpha1|) (|P.beta2| + |P.beta1|) := by
  intro P
  apply ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (by positivity))
  intro x
  change ‖packet7C3ScaledPhysicalPosition G x‖ ≤ _
  rw [packet7C3ScaledPhysicalPosition_apply, Prod.norm_def]
  apply max_le
  · calc
      _ ≤ ‖-P.alpha2 * x.1‖ + ‖P.alpha1 * x.2‖ := norm_add_le _ _
      _ ≤ (|P.alpha2| + |P.alpha1|) * ‖x‖ := by
        rw [add_mul]
        simp only [Real.norm_eq_abs, abs_mul, abs_neg]
        exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le x) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (norm_snd_le x) (abs_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · calc
      _ ≤ ‖-P.beta2 * x.1‖ + ‖P.beta1 * x.2‖ := norm_add_le _ _
      _ ≤ (|P.beta2| + |P.beta1|) * ‖x‖ := by
        rw [add_mul]
        simp only [Real.norm_eq_abs, abs_mul, abs_neg]
        exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le x) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (norm_snd_le x) (abs_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

/-- The sampled plane row of any pinned canonical coefficient obeys
the scaled physical spatial bound on the selected chart. The row
constant is shared by all degrees and all charts. Only the velocity
bound sets the change in spatial exponent. -/
theorem packet7C3PlaneSample_weighted_le :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (G : AdaptedInfraredCutoffData) (A κ κ' : ℝ), 1 ≤ A →
        ‖(packet7C3ScaledPhysicalPosition G).toContinuousLinearMap‖ ≤ A →
        0 ≤ κ → κ ≤ c → Real.sqrt A * κ ≤ κ' →
      ∀ (n : ℕ) (μ : VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation],
        (∀ᵐ u ∂μ.variation, u 0 = 0) →
        let s := packet7InitialRadius G / 2
        let σ := infraredScale G.shell 0
        let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) s
          (packet7C3PositionScale_pos G)).symm
        let ν := μ.map (fun x => e ∘ x)
        let k := (jetF54SamplingKernel G).kernel G.shell 0
        (∑' y : RGAnchoredPositionTuple n,
          referencePlanar_steinerWeight κ (fun i => σ • rgIntegerDisplacement (y.val i)) *
            ‖referencePlanar_sampledValue k ν y.val‖ₑ) ≤
          B^(n+1) * (ENNReal.ofReal (A^2) * ∫⁻ x, referencePlanar_steinerWeight κ' x ∂μ.variation) := by
  obtain ⟨B,hB,c,hc,H⟩ := nativeUVC3_f54ScaledRow_bound
  refine ⟨B,hB,c,hc,?_⟩
  intro G A κ κ' hA hnorm hκ hκc hκ' n μ hμ hpin s σ e ν k
  let E (x : Fin (n+1) → ℝ × ℝ) := e ∘ x
  let W (x : Fin (n+1) → ℝ × ℝ) := referencePlanar_steinerWeight κ (fun i => σ • x i)
  have hE : Measurable E :=
    Measurable.of_eval fun i => e.continuous.measurable.comp (measurable_pi_apply i)
  have hW : Measurable W := (referencePlanar_steinerWeight_measurable κ).comp
    (Measurable.of_eval fun i => (measurable_pi_apply i).const_smul σ)
  letI : IsFiniteMeasure ν.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hr := nativeUVC3_sampledValue_scaledWeight_le σ κ hκ k
    ((jetF54SamplingKernel G).continuous G.shell 0).measurable B (H G 0 κ hκ hκc)
    n ν (referencePlanar_positionMap_pin e 0 μ hpin)
  refine hr.trans (mul_le_mul' le_rfl ?_)
  change (∫⁻ x, W x ∂(μ.map E).variation) ≤ _
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
  rw [lintegral_map hW hE, ← lintegral_const_mul _ (referencePlanar_steinerWeight_measurable κ')]
  apply lintegral_mono
  intro x
  exact referencePlanar_steinerWeight_positionMap_le
    (packet7C3ScaledPhysicalPosition G) κ κ' hκ A hA hnorm hκ' x

end TiltedIsing.Impl.Reference
