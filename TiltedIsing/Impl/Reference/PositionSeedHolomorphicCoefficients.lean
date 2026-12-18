-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredInputSeries
public import TiltedIsing.Impl.Reference.SelectedCenteredKineticRestoration
public import TiltedIsing.Impl.Reference.PositionUniformSteiner
import TiltedIsing.Impl.Reference.PositionFirstKineticHolomorphy
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import all TiltedIsing.Impl.Reference.SelectedUVStart
import Mathlib.Tactic

/-! # Holomorphic coupling dependence of the signed UV seed coefficients -/

public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem centeredC3KineticCoefficient_linear
    (P : GMT20Parameters) (s T : ℝ) (j : ℕ) (z a : ℂ) (ω : ℤˣ) :
    nativeCenteredC3KineticCoefficient P s T j z a ω =
      z • nativeCenteredC3KineticCoefficient P s T j 1 a ω := by
  classical
  unfold nativeCenteredC3KineticCoefficient pinnedKineticCoefficient
  rw [← VectorMeasure.map_smul, ← withDensityᵥ_smul]
  congr 2
  ext x
  simp only [Pi.smul_apply, smul_eq_mul, torusProbeKernel, nativeCenteredKineticSymbol]
  simp only [one_mul, neg_mul]
  rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The pinned incoming seed has holomorphic evaluations on measurable
sets. The ordinary UV orders are fixed measures multiplied by monomials
and inverse divisors. The kinetic subtraction is linear in the ratio
before its single field division. -/
theorem nativeCenteredZeroMeasure_differentiableOn_of_ratio
    {d : ℝ} (Q : GMT20Parameters) (s T : ℝ) (a : ℂ) (z : ℂ → ℂ)
    (U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hz : DifferentiableOn ℂ z (ball 0 d)) (hne : ∀ g ∈ ball (0 : ℂ) d, 1 + z g ≠ 0)
    (l : NativeCenteredZeroIndex)
    (A : Set ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ)) :
    DifferentiableOn ℂ (fun g => nativeCenteredZeroMeasure (z g) (g / (Q.discriminant : ℂ))
      U (nativeCenteredC3KineticCoefficient Q s T 0 (z g) a) l A) (ball 0 d) := by
  have hInv : DifferentiableOn ℂ (fun g => (1 + z g)⁻¹) (ball 0 d) :=
    (hz.const_add 1).inv hne
  have hCoupling : DifferentiableOn ℂ (fun g : ℂ => g / (Q.discriminant : ℂ)) (ball 0 d) :=
    differentiableOn_id.div_const _
  cases l with
  | inl v =>
    simp only [nativeCenteredZeroMeasure]
    exact ((hInv.pow _).mul (hCoupling.pow _)).mul_const _
  | inr ω =>
    simp only [nativeCenteredZeroMeasure, centeredC3KineticCoefficient_linear Q s T 0 (z _) a ω,
      VectorMeasure.smul_apply, smul_eq_mul]
    exact hInv.neg.mul (hz.mul_const _)

/-- The true initial ratio is holomorphic on a chart-uniform coupling disc.
The native finite kinetic test supplies the bounded holomorphic
approximants and the selected UV readout supplies their limit. -/
theorem selectedNativeInitialRatio_differentiableOn_disc
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ i : W.weights × DressedSourceParameter s.val b,
      DifferentiableOn ℂ (fun g => nativeStepRatio (packet7C3SelectedChart P i) g 0) (ball 0 d) := by
  obtain ⟨a, ha, hFinite⟩ := selectedPositionOrdinaryFirstKinetic_holomorphic_bounded_on_disc P
  let K := Icc (s.val / (4 * (1 + b * s.val))) (1/2)
  have hLow : 0 < s.val / (4 * (1 + b * s.val)) :=
    div_pos s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  obtain ⟨γ, _, hγ, _, hUV⟩ := nativeOrdinaryUVRestart_kinetic_on_compact K isCompact_Icc
    (fun _ w => hLow.trans_le w.1)
  let d := min a (γ * s.val^2)
  refine ⟨d, lt_min ha (mul_pos hγ (pow_pos s.property 2)), ?_⟩
  intro i
  let D := packet7C3SelectedChart P i
  obtain ⟨M, hM, hK⟩ := hFinite i 0 (by omega)
  obtain ⟨J, _, hJ⟩ := hUV D (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hDiv := nativeDivisor_differentiableOn_ball_of_boundedKineticTests D 0 (d := d) hM
    (hK.mono fun _ hL => ⟨hL.1.differentiableOn.mono (ball_subset_ball (min_le_left ..)),
      fun g hg => hL.2 g (ball_subset_ball (min_le_left ..) hg)⟩)
    (fun g hg => ?_)
  · exact (hDiv.sub_const 1).congr fun g _ => by
      simp only [D, nativeDivisor, nativeStepRatio, add_sub_cancel_left]
  · have hSmall := (norm_selected_div_discriminant_le P i g).trans_lt
      ((div_lt_iff₀ (pow_pos s.property 2)).2 ((mem_ball_zero_iff.mp hg).trans_le (min_le_right ..)))
    exact ⟨J g, by
      simp only [nativeKineticTestTwo_eq_grad]
      exact (hJ g hSmall).1⟩

end TiltedIsing.Impl.Reference.Packet7R1
