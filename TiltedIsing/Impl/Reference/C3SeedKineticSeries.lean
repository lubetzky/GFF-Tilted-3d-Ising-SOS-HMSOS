-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticSeedTestPairing
public import TiltedIsing.Impl.Reference.GMT20UVFourierMesh
import Mathlib.Tactic

/-! # First moments of the evaluated quadratic restart -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG

/-- The same signed sum that evaluates the ordinary UV coefficients
also evaluates their second-axis Fourier derivative. The weighted
absolute mass gives the second moment needed for differentiation. -/
theorem packet7C3Seed_firstMomentTwo_hasSum_of_weightedMass
    (μ : ℕ → VectorMeasure (ℝ × ℝ) ℂ) (hμ : (∑' r, (μ r).variation univ) ≠ ⊤)
    (hMass : (∑' r, ∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂(μ r).variation) ≠ ⊤) :
    let V := referenceUV_sumCoefficients μ hμ
    Integrable (fun x : ℝ × ℝ => ‖x‖^2) V.variation ∧
      HasSum (fun r => twoPointFourierFirstMomentTwo (μ r)) (twoPointFourierFirstMomentTwo V) := by
  intro V
  let F (x : ℝ × ℝ) := Complex.I * (x.2 : ℂ)
  have hF : Measurable F := (continuous_const.mul
    (Complex.continuous_ofReal.comp continuous_snd)).measurable
  have hLe (x : ℝ × ℝ) : ‖F x‖ₑ ≤ 1 + ENNReal.ofReal (‖x‖^2) := by
    rw [← ofReal_norm, show F x = Complex.I * (x.2 : ℂ) from rfl, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((norm_snd_le x).trans (by nlinarith [sq_nonneg (‖x‖ - 1)]))
  refine ⟨?_, packet7C3Seed_test_hasSum μ hμ F hF
    (ne_top_of_le_ne_top hMass (ENNReal.tsum_le_tsum fun r => lintegral_mono hLe))⟩
  have hSq : Continuous (fun x : ℝ × ℝ => ‖x‖^2) := continuous_norm.pow 2
  apply (lintegral_ofReal_ne_top_iff_integrable hSq.aestronglyMeasurable
    (ae_of_all _ fun x => sq_nonneg ‖x‖)).mp
  refine ne_top_of_le_ne_top hMass ?_
  refine (lintegral_mono' (referenceUV_sumCoefficients_variation_le μ hμ)
    (fun x => le_add_of_nonneg_left zero_le_one)).trans_eq ?_
  rw [lintegral_sum_measure]

/-- A displacement pushforward commutes with evaluation of the signed
coefficient series under its absolute variation bound. -/
theorem packet7C3Seed_map_sumCoefficients {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (D : X → Y) (hD : Measurable D)
    (μ : ℕ → VectorMeasure X ℂ) (hμ : (∑' r, (μ r).variation univ) ≠ ⊤)
    (hDμ : (∑' r, ((μ r).map D).variation univ) ≠ ⊤) :
    (referenceUV_sumCoefficients μ hμ).map D =
      referenceUV_sumCoefficients (fun r => (μ r).map D) hDμ := by
  ext E hE
  rw [VectorMeasure.map_apply _ hD hE]
  change (∑' r, μ r (D ⁻¹' E)) = ∑' r, (μ r).map D E
  simp only [VectorMeasure.map_apply _ hD hE]

/-- A geometric bound on mass and the second absolute moment pays for
the first-moment interchange at every strictly smaller coupling. -/
theorem packet7C3Seed_weightedMass_of_geometric
    (V : ℕ → VectorMeasure (ℝ × ℝ) ℂ) (u : ℂ) {γ A : ℝ≥0∞}
    (hu : ‖u‖ₑ < γ) (hγ : γ ≠ ⊤) (hA : A ≠ ⊤)
    (hV : ∀ r, γ^(r+1) *
      (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂(V r).variation) ≤ A) :
    (∑' r, ∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂((u^(r+1) : ℂ) • V r).variation) ≠ ⊤ := by
  have hγ₀ : γ ≠ 0 := (zero_le.trans_lt hu).ne'
  let q := ‖u‖ₑ / γ
  have hq : q < 1 := by
    change ‖u‖ₑ / γ < 1
    rwa [ENNReal.div_lt_iff (Or.inl hγ₀) (Or.inl hγ), one_mul]
  have hGeom : (∑' r : ℕ, q^(r+1) * A) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_add_one]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ne_top_of_lt hq)
      (ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_iff_lt.mpr hq)))) hA
  refine ne_top_of_le_ne_top hGeom (ENNReal.tsum_le_tsum fun r => ?_)
  have hScale : ‖u^(r+1)‖ₑ = q^(r+1) * γ^(r+1) := by
    rw [enorm_pow, ← mul_pow, ENNReal.div_mul_cancel hγ₀ hγ]
  simp only [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def,
    smul_eq_mul, ← enorm_eq_nnnorm, hScale, mul_assoc]
  exact mul_le_mul' le_rfl (hV r)

/-- The evaluated pinned measure has an integrable second displacement
moment and its signed derivative is obtained by summing the derivatives
of the same pinned orders. -/
theorem packet7C3Seed_firstMomentTwo_hasSum_of_geometricDisplacement
    {X : Type*} [MeasurableSpace X] (D : X → ℝ × ℝ) (hD : Measurable D)
    (V : ℕ → VectorMeasure X ℂ) (u : ℂ)
    (hμ : (∑' r : ℕ, ((u^(r+1) : ℂ) • V r).variation univ) ≠ ⊤)
    {γ A : ℝ≥0∞} (hu : ‖u‖ₑ < γ) (hγ : γ ≠ ⊤) (hA : A ≠ ⊤)
    (hV : ∀ r, γ^(r+1) *
      (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂((V r).map D).variation) ≤ A) :
    let μ := (referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • V r) hμ).map D
    Integrable (fun x : ℝ × ℝ => ‖x‖^2) μ.variation ∧
      HasSum (fun r : ℕ => twoPointFourierFirstMomentTwo (u^(r+1) • (V r).map D))
        (twoPointFourierFirstMomentTwo μ) := by
  intro μ
  let M (r : ℕ) := (u^(r+1) : ℂ) • (V r).map D
  have hMass : (∑' r, ∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂(M r).variation) ≠ ⊤ :=
    packet7C3Seed_weightedMass_of_geometric (fun r => (V r).map D) u hu hγ hA hV
  have hM : (∑' r, (M r).variation univ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hMass (ENNReal.tsum_le_tsum fun r => ?_)
    rw [← lintegral_one]
    exact lintegral_mono fun _ => le_add_of_nonneg_right bot_le
  have hMapSample : (fun r : ℕ => (((u^(r+1) : ℂ) • V r).map D)) = M :=
    funext fun _ => VectorMeasure.map_smul _
  have hM' : (∑' r : ℕ, (((u^(r+1) : ℂ) • V r).map D).variation univ) ≠ ⊤ := by
    simpa only [VectorMeasure.map_smul] using hM
  have hEq : μ = referenceUV_sumCoefficients M hM := by
    simpa only [hMapSample] using
      packet7C3Seed_map_sumCoefficients D hD (fun r : ℕ => u^(r+1) • V r) hμ hM'
  rw [hEq]
  exact packet7C3Seed_firstMomentTwo_hasSum_of_weightedMass M hM hMass

end TiltedIsing.Impl.Reference
