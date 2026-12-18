-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCausalBeta
public import TiltedIsing.Impl.RG.CriticalFlowBallCoordinates
import Mathlib.Tactic

/-! # The physical two-history estimate in the Banach coordinates -/

public section
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The three weighted coordinates of the physical history. -/
abbrev SourceCriticalCoordinates := CriticalTailCoordinates
  (CriticalNuJet (Fin 2)) (CriticalVJet (Fin 2 × Fin 2))

/-- The weight times each quartic increment is bounded by the Banach norm. -/
private theorem sourceCritical_weighted_increment_le (x : SourceCriticalCoordinates)
    (t : ℝ) (j : ℕ) :
    criticalFlowHistoryWeight j *
      |criticalHistoryQuartic t x.2.2 (j + 1) - criticalHistoryQuartic t x.2.2 j| ≤ ‖x‖ := by
  rw [criticalHistoryQuartic_step]
  calc
    _ ≤ criticalFlowHistoryWeight j * (criticalTailRatio ^ j * ‖x.2.2‖) :=
      mul_le_mul_of_nonneg_left (criticalHistoryIncrement_abs_le x.2.2 j)
        (criticalFlowHistoryWeight_positive j).le
    _ = ‖x.2.2‖ := by rw [← mul_assoc, criticalFlowHistoryWeight_mul_ratio, one_mul]
    _ ≤ ‖x‖ := (le_max_right _ _).trans (le_max_right _ _)

/-- The history reconstructed from the weighted Banach coordinates. -/
@[expose] noncomputable def sourceCriticalHistoryOfCoordinates
    (t : ℝ) (x : SourceCriticalCoordinates) : SourceCriticalHistory where
  q := criticalHistoryQuadratic x
  lambda := criticalHistoryQuartic t x.2.2
  lambdaIncrementWeightedBounded :=
    ⟨‖x‖, by rintro _ ⟨j, rfl⟩; exact sourceCritical_weighted_increment_le x t j⟩

/-- The history distance is controlled by the distance in the weighted
coordinates, with constant one. -/
theorem sourceCriticalHistoryDistance_coordinates_le
    (t : ℝ) (x y : SourceCriticalCoordinates) :
    sourceCriticalHistoryDistance (sourceCriticalHistoryOfCoordinates t x)
      (sourceCriticalHistoryOfCoordinates t y) ≤ ENNReal.ofReal ‖x - y‖ := by
  apply iSup_le
  intro j
  apply ENNReal.ofReal_le_ofReal
  change criticalFlowHistoryWeight j *
    max ‖criticalHistoryQuadratic x j - criticalHistoryQuadratic y j‖
      |(criticalHistoryQuartic t x.2.2 (j + 1) - criticalHistoryQuartic t x.2.2 j) -
       (criticalHistoryQuartic t y.2.2 (j + 1) - criticalHistoryQuartic t y.2.2 j)| ≤ _
  rw [criticalHistoryQuartic_step, criticalHistoryQuartic_step]
  have hq : criticalHistoryQuadratic x j - criticalHistoryQuadratic y j =
      criticalHistoryQuadratic (x - y) j := by
    apply Prod.ext <;> simp [criticalHistoryQuadratic, smul_sub]
  have hm : criticalHistoryIncrement x.2.2 j - criticalHistoryIncrement y.2.2 j =
      criticalHistoryIncrement (x - y).2.2 j := by simp [criticalHistoryIncrement, mul_sub]
  rw [hq, hm, mul_max_of_nonneg _ _ (criticalFlowHistoryWeight_positive j).le]
  apply max_le
  · calc
      _ ≤ criticalFlowHistoryWeight j * (criticalTailRatio ^ j * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (criticalHistoryQuadratic_le (x - y) j)
          (criticalFlowHistoryWeight_positive j).le
      _ = _ := by rw [← mul_assoc, criticalFlowHistoryWeight_mul_ratio, one_mul]
  · rw [← criticalHistoryQuartic_step t (x - y).2.2 j]
    exact sourceCritical_weighted_increment_le (x - y) t j

/-- Restricting the source ball gives exactly the hypotheses of the
two-history estimate. -/
theorem sourceCriticalHistorySmall_of_coordinates
    {ε ρ t : ℝ} (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε)
    (ht : |t| + criticalFlowHistoryDecayConstant * ρ ≤ ε)
    (x : SourceCriticalCoordinates) (hx : ‖x‖ ≤ ρ) :
    SourceCriticalHistorySmall (sourceCriticalHistoryOfCoordinates t x) ε ρ := by
  obtain ⟨_, hq, hm⟩ := (criticalFlowHistory_inBall_iff_coordinates (sourceCriticalHistoryOfCoordinates t x) t hρ).mpr
    ⟨x, hx, rfl, rfl⟩
  refine ⟨fun j => ?_, hq, hm, hρε⟩
  apply (criticalHistoryQuartic_abs_le t x.2.2 j).trans
  apply le_trans _ ht
  gcongr
  · exact inv_nonneg.mpr (sub_nonneg.mpr criticalTailRatio_lt_one.le)
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans hx

/-- Read the real quartic component and flatten the slope coordinates. -/
@[expose] noncomputable def sourceCriticalForcingCoordinate (B : JetFlowLocalVector) :
    CriticalNuJet (Fin 2) × CriticalVJet (Fin 2 × Fin 2) × ℝ :=
  (B.1, fun wa => B.2.1 wa.1 wa.2, B.2.2.re)

/-- Encoding the forcing is contractive for the maximum norm. -/
theorem sourceCriticalForcingCoordinate_norm_le (B : JetFlowLocalVector) :
    ‖sourceCriticalForcingCoordinate B‖ ≤ ‖B‖ := by
  refine max_le (le_max_left _ _) (max_le ?_ ?_)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro wa
    exact (norm_le_pi_norm (B.2.1 wa.1) wa.2).trans
      ((norm_le_pi_norm B.2.1 wa.1).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · exact (Complex.abs_re_le_norm _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Put a bounded weighted force into the product of sequence spaces. -/
@[expose] noncomputable def sourceCriticalWeightedForce
    (B : ℕ → JetFlowLocalVector) (M : ℝ)
    (h : ∀ j, criticalFlowHistoryWeight j * ‖B j‖ ≤ M) : SourceCriticalCoordinates :=
  let entry := fun j => criticalFlowHistoryWeight j • sourceCriticalForcingCoordinate (B j)
  have he (j : ℕ) : ‖entry j‖ ≤ M := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (criticalFlowHistoryWeight_positive j)]
    exact (mul_le_mul_of_nonneg_left (sourceCriticalForcingCoordinate_norm_le _)
      (criticalFlowHistoryWeight_positive j).le).trans (h j)
  (⟨fun j => (entry j).1, memℓp_infty ⟨M, by
      rintro _ ⟨j, rfl⟩; exact (le_max_left _ _).trans (he j)⟩⟩,
   ⟨fun j => (entry j).2.1, memℓp_infty ⟨M, by
      rintro _ ⟨j, rfl⟩; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (he j)⟩⟩,
   ⟨fun j => (entry j).2.2, memℓp_infty ⟨M, by
      rintro _ ⟨j, rfl⟩; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (he j)⟩⟩)

/-- Bounded weighted forces preserve the pointwise difference bound
in the Banach norm. -/
theorem sourceCriticalWeightedForce_sub_norm_le
    (B B' : ℕ → JetFlowLocalVector) (M N L : ℝ)
    (h : ∀ j, criticalFlowHistoryWeight j * ‖B j‖ ≤ M)
    (h' : ∀ j, criticalFlowHistoryWeight j * ‖B' j‖ ≤ N)
    (hL : ∀ j, criticalFlowHistoryWeight j * ‖B j - B' j‖ ≤ L) :
    ‖sourceCriticalWeightedForce B M h - sourceCriticalWeightedForce B' N h'‖ ≤ L := by
  have he (j : ℕ) :
      ‖criticalFlowHistoryWeight j • sourceCriticalForcingCoordinate (B j - B' j)‖ ≤ L := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (criticalFlowHistoryWeight_positive j)]
    exact (mul_le_mul_of_nonneg_left (sourceCriticalForcingCoordinate_norm_le _)
      (criticalFlowHistoryWeight_positive j).le).trans (hL j)
  have hsub (j : ℕ) :
      criticalFlowHistoryWeight j • sourceCriticalForcingCoordinate (B j - B' j) =
      criticalFlowHistoryWeight j • sourceCriticalForcingCoordinate (B j) -
        criticalFlowHistoryWeight j • sourceCriticalForcingCoordinate (B' j) := by
    rw [← smul_sub]
    congr 1
  refine max_le (lp.norm_le_of_forall_le' _ fun j => ?_)
    (max_le (lp.norm_le_of_forall_le' _ fun j => ?_) (lp.norm_le_of_forall_le' _ fun j => ?_))
  · have hj := he j
    rw [hsub] at hj
    exact (le_max_left _ _).trans hj
  · have hj := he j
    rw [hsub] at hj
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hj
  · have hj := he j
    rw [hsub] at hj
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans hj

/-- The size estimate is the case of comparison with the zero force. -/
theorem sourceCriticalWeightedForce_norm_le
    (B : ℕ → JetFlowLocalVector) (M : ℝ)
    (h : ∀ j, criticalFlowHistoryWeight j * ‖B j‖ ≤ M) :
    ‖sourceCriticalWeightedForce B M h‖ ≤ M := by
  have h0 : sourceCriticalWeightedForce (fun _ => 0) 0 (by simp) = 0 := by
    apply Prod.ext
    · apply lp.ext
      funext j
      change (criticalFlowHistoryWeight j • (0 : CriticalNuJet (Fin 2))) = 0
      exact smul_zero _
    · apply Prod.ext <;> apply lp.ext <;> funext j <;>
        simp [sourceCriticalWeightedForce, sourceCriticalForcingCoordinate, Pi.zero_def]
      funext wa
      simp
  simpa only [h0, sub_zero] using
    sourceCriticalWeightedForce_sub_norm_le B (fun _ => 0) M 0 M h (by simp) (by simpa using h)

end TiltedIsing.Impl.RG
