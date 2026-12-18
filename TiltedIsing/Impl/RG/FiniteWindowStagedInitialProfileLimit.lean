-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedInitialTransfers
public import TiltedIsing.Impl.RG.UVProfileSampleMass
public import TiltedIsing.Impl.RG.WardInputs
public import TiltedIsing.Impl.Reference.C3WardSpatialSource
import Mathlib.Analysis.Normed.Group.FunctionSeries
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePhysicalRow

/-! # Exhaustion of the actual finite UV profile test -/

public section

open MeasureTheory Filter AddCircle TiltedIsing.Impl.Reference
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- At fixed period the UV transfer mask exhausts the absolutely
summable Schwartz Fourier series uniformly on the position torus. -/
theorem packet9StageZero_spatialProfile_tendstoUniformly
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (J : 𝓢(ReferenceSamplingPlane, ℂ)) :
    let T := packet7InitialRadius D / 2 * L
    let a := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J)
    TendstoUniformly (fun M : ℕ =>
      packet7C3WardSpatialProfile T (packet7C3WardTransferSet L (M : ℤ)) a)
      (fun z => ∑' q, a q * referenceUV_densityPhase T (-q) z) atTop := by
  intro T a
  have hMass : Summable (fun q => ‖a q‖) := by
    have h := packet9BareProfileFourier_sample_norm_summable D
      (fun (_ : Fin 1) _ => J) (fun _ => 1) hL 0 1
    simpa only [a, packet7C3WardPeriodizedFourier, packet8ProfileFourier, packet9BareProfileFourier,
      inv_one, one_mul, div_eq_mul_inv, mul_comm, packet8UVTransfer, packet7C3WardPeriodicMode,
      Prod.smul_mk, smul_eq_mul] using h
  have hterm (q : ℤ × ℤ) (z : ReferenceUVSquareTorus T) :
      ‖a q * referenceUV_densityPhase T (-q) z‖ ≤ ‖a q‖ := by
    simp [referenceUV_densityPhase, norm_mul, fourier_apply]
  have hUniform := tendstoUniformly_tsum hMass hterm
  have hK : Tendsto (fun M : ℕ => packet7C3WardTransferSet L (M : ℤ)) atTop atTop :=
    tendsto_atTop.2 (packet9WardTransferSet_eventually_contains L hL)
  rw [Metric.tendstoUniformly_iff] at hUniform ⊢
  exact fun ε hε => hK.eventually (hUniform ε hε)

/-- Bounds for the complete profile yield eventual bounds for its actual
cutoff Fourier sums. The cutoff threshold may depend on the period, so
uniform convergence can make the absolute integral of the error at most one. -/
theorem packet9StageZero_spatialProfile_eventually_bounded_of_fullProfile
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (J : 𝓢(ReferenceSamplingPlane, ℂ)) (B : ℝ≥0∞) (C : ℝ) :
    let T := packet7InitialRadius D / 2 * L
    letI : Fact (0 < T) := ⟨mul_pos (packet7C3PositionScale_pos D) hL⟩
    let a := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J)
    let F := fun z => ∑' q, a q * referenceUV_densityPhase T (-q) z
    let G := fun M : ℕ => packet7C3WardSpatialProfile T (packet7C3WardTransferSet L (M : ℤ)) a
    (∫⁻ x, ‖F x‖ₑ) ≤ B → (∀ x, ‖F x‖ ≤ C) →
    ∀ᶠ M : ℕ in atTop, (∫⁻ x, ‖G M x‖ₑ) ≤ B + 1 ∧ ∀ x, ‖G M x‖ ≤ C+1 := by
  intro T a F G hB hC
  letI : Fact (0 < T) := ⟨mul_pos (packet7C3PositionScale_pos D) hL⟩
  let v := volume (Set.univ : Set (ReferenceUVSquareTorus T))
  have hv : v ≠ ⊤ := (measure_lt_top _ _).ne
  let ε := (v.toReal + 1)⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hε₁ : ε ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left ENNReal.toReal_nonneg)
  have hVol : ENNReal.ofReal ε * v ≤ 1 := by
    calc
      _ = ENNReal.ofReal (ε * v.toReal) := by rw [ENNReal.ofReal_mul hε.le, ENNReal.ofReal_toReal hv]
      _ ≤ ENNReal.ofReal 1 := by
        apply ENNReal.ofReal_le_ofReal
        unfold ε
        rw [inv_mul_le_iff₀ (by positivity)]
        linarith
      _ = 1 := ENNReal.ofReal_one
  have hF : Measurable F := by
    apply Measurable.tsum
    intro q
    apply measurable_const.mul
    unfold referenceUV_densityPhase
    exact ((fourier _).continuous.measurable.comp measurable_fst).mul
      ((fourier _).continuous.measurable.comp measurable_snd)
  have hLim : TendstoUniformly G F atTop := packet9StageZero_spatialProfile_tendstoUniformly D hL J
  filter_upwards [Metric.tendstoUniformly_iff.mp hLim ε hε] with M hM
  have hpoint (x : ReferenceUVSquareTorus T) : ‖G M x‖ ≤ ‖F x‖ + ε := by
    have ht : ‖G M x - F x‖ ≤ ε := by rw [← dist_eq_norm, dist_comm]; exact (hM x).le
    calc
      ‖G M x‖ = ‖(G M x - F x) + F x‖ := by rw [sub_add_cancel]
      _ ≤ ‖G M x - F x‖ + ‖F x‖ := norm_add_le _ _
      _ ≤ ‖F x‖ + ε := by simpa only [add_comm] using add_le_add_right ht ‖F x‖
  refine ⟨?_, fun x => (hpoint x).trans (add_le_add (hC x) hε₁)⟩
  calc
    _ ≤ ∫⁻ x, ‖F x‖ₑ + ENNReal.ofReal ε := by
      refine lintegral_mono fun x => ?_
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) hε.le]
      exact ENNReal.ofReal_le_ofReal (hpoint x)
    _ = (∫⁻ x, ‖F x‖ₑ) + ENNReal.ofReal ε * v := by
      rw [lintegral_add_left hF.enorm, lintegral_const]
    _ ≤ _ := add_le_add hB hVol

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
