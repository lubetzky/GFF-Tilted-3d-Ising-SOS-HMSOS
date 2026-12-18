-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumSourceJet
public import TiltedIsing.Impl.Reference.SelectedCenteredLine
import all TiltedIsing.Impl.Reference.SelectedCenteredReadout
import Mathlib.Tactic

/-! # Shell costs of the selected centered covariance perturbation -/

public section

open Filter Finset MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters TwoBlock

private theorem exp_displacement_le_sourceWeight {d r c : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hc : c ≤ 1) (x : (ℝ × ℝ) × (ℝ × ℝ)) :
    Real.exp (d * √(c * r * (‖x.1‖ + ‖x.2‖))) ≤ (continuumSourceJetWeight d r x).toReal := by
  classical
  let z (i : Fin 2 ⊕ Fin 1) :=
    r • Sum.elim (Fin.cons x.1 (Fin.cons x.2 Fin.elim0)) (fun _ => (0 : ℝ × ℝ)) i
  let S := Finset.univ.image z
  have hz₁ : r • x.1 ∈ S := Finset.mem_image.mpr ⟨.inl 0, Finset.mem_univ _, rfl⟩
  have hz₂ : r • x.2 ∈ S := Finset.mem_image.mpr ⟨.inl 1, Finset.mem_univ _, rfl⟩
  have hz₀ : (0 : ℝ × ℝ) ∈ S := Finset.mem_image.mpr ⟨.inr 0, Finset.mem_univ _, smul_zero _⟩
  let ℓ := referenceUV_steinerLength S
  have hℓ : 0 ≤ ℓ := referenceUV_steinerLength_nonneg S ⟨0, hz₀⟩
  have h₁ : √(r * ‖x.1‖) ≤ ℓ := by
    simpa only [dist_zero_right, norm_smul, Real.norm_of_nonneg hr] using
      referenceUV_sqrt_dist_le_steinerLength hz₁ hz₀
  have h₂ : √(r * ‖x.2‖) ≤ ℓ := by
    simpa only [dist_zero_right, norm_smul, Real.norm_of_nonneg hr] using
      referenceUV_sqrt_dist_le_steinerLength hz₂ hz₀
  have hs : √(c * r * (‖x.1‖ + ‖x.2‖)) ≤ 2 * ℓ := by
    calc
      _ ≤ √(r * (‖x.1‖ + ‖x.2‖)) := Real.sqrt_le_sqrt (by
        exact mul_le_mul_of_nonneg_right
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hr)
          (by positivity))
      _ ≤ √(r * ‖x.1‖) + √(r * ‖x.2‖) := by
        apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_add]
        nlinarith [Real.sq_sqrt (mul_nonneg hr (norm_nonneg x.1)),
          Real.sq_sqrt (mul_nonneg hr (norm_nonneg x.2)),
          mul_nonneg (Real.sqrt_nonneg (r * ‖x.1‖)) (Real.sqrt_nonneg (r * ‖x.2‖))]
      _ ≤ _ := by linarith
  let B := (1 + Metric.diam (S : Set (ℝ × ℝ)))^2
  have hB : 1 ≤ B := one_le_pow₀ (by linarith [Metric.diam_nonneg (s := (S : Set (ℝ × ℝ)))])
  change Real.exp _ ≤ (ENNReal.ofReal (B * Real.exp (2*d*ℓ))).toReal
  rw [ENNReal.toReal_ofReal (by positivity)]
  calc
    _ ≤ Real.exp (2*d*ℓ) := Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hs hd])
    _ ≤ _ := le_mul_of_one_le_left (by positivity) hB

/-- On the covariance disc of the centered readout, the added Fourier
line fits the receiving Haar budget and the residual Gram budget.
The extra inverse shell radius of the squared multiplier determines
the radius of the covariance disc (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem selectedCenteredCovariancePerturbation_shellBudget
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C Γ κ : ℝ, 0 < C ∧ 0 < Γ ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (w : ℤˣ)
        {L : ℝ}, 0 < L → ∀ (x : (ℝ × ℝ) × (ℝ × ℝ)) (κ' σ : ℝ) (τ : ℂ),
        0 ≤ κ' → κ' ≤ κ / 4 → 0 ≤ σ →
        let G := packet7C3SelectedChart P i
        let c := packet7InitialRadius G
        let r := ((2 : ℝ)^j)⁻¹
        let t := c * r
        let z := nativeStepRatio G g j
        let p := adaptedMode L (0, 0)
        let X := ‖x.1‖ + ‖x.2‖
        let m q := (packet7C3Parameters G).shellMultiplier c j z w q ^ 2 *
          (sourceBilinearPhase q q x - sourceBilinearPhase p p x)
        ‖z‖ ≤ 1 / 2 → σ ≤ t → ‖p‖ ≤ t →
        ‖τ‖ * (X * (continuumSourceJetWeight κ r x).toReal) ≤ 1 →
        (∫⁻ y in Metric.closedBall (0 : ℝ × ℝ) (L / 2),
          ENNReal.ofReal (referenceUV_steinerEdgeWeight κ' (σ • y) 0) *
            ‖τ * torusProbeKernel c L m y‖ₑ) ≤ ENNReal.ofReal (C / t) ∧
        (L ^ 2)⁻¹ * ∑ n ∈ irModes c L, ‖τ * m (adaptedMode L n)‖ ≤ Γ * t := by
  obtain ⟨A, κ, hA, hκ, H⟩ := selectedNativeCenteredMark_weightedMass P
  let Γ := 9216 / (Real.pi ^ 2 * s.val ^ 2)
  refine ⟨A, Γ, κ, hA, by dsimp [Γ]; positivity [Real.pi_pos, s.property], hκ, ?_⟩
  intro i g j w L hL x κ' σ τ hκ' hκκ hσ G c r t z p X m hz hσt hp hτ
  have hc : 0 < c := packet7Radius_pos G
  have hc₁ : c ≤ 1 := by
    have H := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.2
    change c / 2 ≤ 1 / 2 at H
    linarith
  have hr : 0 < r := by dsimp [r]; positivity
  have ht : 0 < t := mul_pos hc hr
  let K := (continuumSourceJetWeight κ r x).toReal
  have hK : Real.exp (κ * √(t * X)) ≤ K := exp_displacement_le_sourceWeight hκ.le hr.le hc₁ x
  have hK₁ : 1 ≤ K := (Real.one_le_exp (by positivity)).trans hK
  have hτ₁ : ‖τ‖ * X ≤ 1 := by
    calc
      _ ≤ (‖τ‖ * X) * K := le_mul_of_one_le_right (by positivity) hK₁
      _ = ‖τ‖ * (X * K) := by ring
      _ ≤ _ := hτ
  have hτ₂ : ‖τ‖ * X * Real.exp (κ * √(t * X)) ≤ 1 := by
    calc
      _ ≤ ‖τ‖ * X * K := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = ‖τ‖ * (X * K) := by ring
      _ ≤ _ := hτ
  constructor
  · let W (y : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ' (σ • y) 0)
    have h := H i g j w hL x κ' σ hκ' hκκ hσ hz hσt hp
    change (∫⁻ y in Metric.closedBall (0 : ℝ × ℝ) (L / 2),
      W y * ‖torusProbeKernel c L m y‖ₑ) ≤ _ at h
    calc
      _ = ‖τ‖ₑ * ∫⁻ y in Metric.closedBall (0 : ℝ × ℝ) (L / 2),
          W y * ‖torusProbeKernel c L m y‖ₑ := by
        simp only [enorm_mul, W]
        rw [← lintegral_const_mul' _ _ enorm_ne_top]
        congr with y
        ac_rfl
      _ ≤ ‖τ‖ₑ * ENNReal.ofReal (A * (t * X) * Real.exp (κ * √(t * X)) / t ^ 2) :=
        mul_le_mul' le_rfl h
      _ ≤ _ := by
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = (A / t) * (‖τ‖ * X * Real.exp (κ * √(t * X))) := by field_simp
          _ ≤ _ := mul_le_of_le_one_right (by positivity) hτ₂
  · have h := sum_norm_absorbedTorusShell_centeredMark_le
      (packet7C3Parameters G) hc hL j hz w p x hp
    have hΓ : 9216 / (Real.pi ^ 2 * (packet7C3Parameters G).sqrtDisc ^ 2) ≤ Γ := by
      unfold Γ
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity [Real.pi_pos, s.property])
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ s.property.le (packet7C3SelectedChart_sqrtDisc_ge P i) 2) (by positivity))
    simp only [norm_mul, ← Finset.mul_sum]
    calc
      _ = ‖τ‖ * ((L ^ 2)⁻¹ * ∑ n ∈ irModes c L, ‖m (adaptedMode L n)‖) := by ring
      _ ≤ ‖τ‖ * (Γ * (t * X)) :=
        mul_le_mul_of_nonneg_left (h.trans
          (mul_le_mul_of_nonneg_right hΓ (by positivity))) (norm_nonneg _)
      _ = (Γ * t) * (‖τ‖ * X) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by dsimp [Γ]; positivity [Real.pi_pos, s.property]) hτ₁

end TiltedIsing.Impl.Reference.Packet7R1
