-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledBulkScalar
import Mathlib.Tactic

/-! # Smooth quadratic normalization on the sampled stopping history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory

/-- The smooth part of the sampled Gaussian logarithm on the full shifted
grid differs from its infinite-volume density by order `η`, where `η`
bounds the adjacent reference ratios. The chart, volume and stopping
bounds are fixed before the torus and twist (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledSmoothGrid_bulkError_of_chartBounds
    (H B C A I lo Vcap hi : ℝ) (hH : 0 < H) (hB : 0 < B) (hC : 0 < C)
    (hA : 0 < A) (hI : 0 < I) (hlo : 0 < lo) (hVcap : 0 ≤ Vcap) :
    ∃ K > 0, ∀ (D : AdaptedInfraredCutoffData)
      (_ : ‖D.A.toContinuousLinearMap‖ ≤ A)
      (_ : ‖D.A.symm.toContinuousLinearMap‖ ≤ I)
      (_ : ∀ i q, ‖iteratedFDeriv ℝ i (fun x => (D.shell.chi x : ℂ)) q‖ ≤
        C * B ^ i * (Nat.factorial i : ℝ) ^ 2)
      (F : SourceCriticalHistory) (η : ℝ), 0 ≤ η → η ≤ 1 / 2 →
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D F.lambda)
      (∀ j, |R.z (j + 1)| ≤ η) →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) →
      (rgTorusVolume T : ℝ) ≤ Vcap * (T.scale : ℝ)^2 →
      ∀ (y : Fin 3 → ℂ) (J : ℕ),
      lo ≤ (T.scale : ℝ) * infraredScale D.shell (J + 1) →
      (T.scale : ℝ) * infraredScale D.shell (J + 1) ≤ hi →
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      let density j := ∑ ν : Fin 2, ∫ k : FourierTorus,
        lastModeGridSmoothLog D (R.z (j + 1)) (j + 1)
          (lastModeCenteredMomentum (k - rgFourierProjection (D.shell.p ν)))
      ‖(∑ j ∈ Finset.range J, ∑ k : FiniteVolumeBBFGrid Γ,
          lastModeGridSmoothLog D (R.z (j + 1)) (j + 1) (finiteVolumeBBFGridMomentum Γ τ k)) -
        ((rgTorusVolume T : ℝ) / (2 * Real.pi)^2 : ℝ) * (∑' j, density j)‖ ≤ K * η := by
  obtain ⟨K, hK, hgrid⟩ :=
    lastMode_smoothGridLog_sumError_le_of_chartBounds H B C A I lo hH hB hC hA hI hlo
  let L := Vcap / (2 * Real.pi)^2 * (64 * I^2 * (4 / 3)) * hi^2
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  refine ⟨K + L, add_pos_of_pos_of_nonneg hK hL, ?_⟩
  intro D hA₀ hI₀ hχ F η hη hη₁ R hz T hshape hN hvol y J hloStop hhiStop Γ τ _ density
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let z : ℕ → ℝ
    | 0 => 0
    | j + 1 => R.z (j + 1)
  have hz' (j : ℕ) : |z j| ≤ η := by
    cases j with
    | zero => simpa [z] using hη
    | succ j => exact hz j
  let density' j := ∑ ν : Fin 2, ∫ k : FourierTorus,
    lastModeGridSmoothLog D (z j) j
      (lastModeCenteredMomentum (k - rgFourierProjection (D.shell.p ν)))
  let gridSum j := ∑ k : FiniteVolumeBBFGrid Γ,
    lastModeGridSmoothLog D (z j) j (finiteVolumeBBFGridMomentum Γ τ k)
  let pref := (rgTorusVolume T : ℝ) / (2 * Real.pi)^2
  have hpref : 0 ≤ pref := by dsimp only [pref]; positivity
  have hhead : ‖(∑ j ∈ Finset.range (J + 1), gridSum j) -
      (pref : ℂ) * ∑ j ∈ Finset.range (J + 1), density' j‖ ≤ K * η :=
    hgrid D hA₀ hI₀ hχ T hshape hN y (J + 1) hloStop z η hη hη₁ (fun j _ => hz' j)
  obtain ⟨hbulk, htail⟩ := lastMode_smoothGridLog_bulkTail_le D z η hη hη₁ hz' (J + 1)
  let s := infraredScale D.shell (J + 1)
  have hNs : 0 ≤ (T.scale : ℝ) * s := by
    exact mul_nonneg (by positivity) (div_nonneg D.shell.dStar.property.le (by positivity))
  have htail' : ‖(pref : ℂ) * (∑' l, density' ((J + 1) + l))‖ ≤ L * η := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpref]
    calc
      _ ≤ pref * ((64 * η * ‖D.A.symm.toContinuousLinearMap‖^2) * s^2 * (4 / 3)) :=
        mul_le_mul_of_nonneg_left htail hpref
      _ ≤ (Vcap * (T.scale : ℝ)^2 / (2 * Real.pi)^2) * ((64 * η * I^2) * s^2 * (4 / 3)) := by
        dsimp only [pref]
        gcongr
      _ = (Vcap / (2 * Real.pi)^2 * (64 * I^2 * (4 / 3)) * η) *
          ((T.scale : ℝ) * s)^2 := by ring
      _ ≤ L * η := by
        apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNs hhiStop 2) (by positivity)).trans_eq
        dsimp only [L]
        ring
  have hsplit : (∑ j ∈ Finset.range (J + 1), density' j) + (∑' l, density' ((J + 1) + l)) =
      ∑' j, density' j := by
    simpa only [add_comm (J + 1)] using hbulk.of_norm.sum_add_tsum_nat_add (J + 1)
  have hfull : ‖(∑ j ∈ Finset.range (J + 1), gridSum j) -
      (pref : ℂ) * (∑' j, density' j)‖ ≤ (K + L) * η := by
    rw [← hsplit, mul_add, ← sub_sub]
    exact (norm_sub_le _ _).trans ((add_le_add hhead htail').trans_eq (by ring))
  have hd₀ : density' 0 = 0 := by simp [density', z, lastModeGridSmoothLog]
  have hg₀ : gridSum 0 = 0 := by simp [gridSum, z, lastModeGridSmoothLog]
  have hd : (∑' j, density' j) = ∑' j, density j := by
    symm
    have hsummable : Summable density' := hbulk.of_norm
    simpa only [Finset.sum_range_one, hd₀, zero_add] using hsummable.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_succ', hg₀, add_zero, hd] at hfull
  exact hfull

end TiltedIsing.Impl.Transfer
