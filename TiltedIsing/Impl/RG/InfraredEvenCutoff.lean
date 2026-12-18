-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.Packet
import Mathlib.Tactic

/-! # Even real first-integration cutoffs

See the proof of Proposition 5.16 [`prop:infrared-input`]. Averaging an admissible real cutoff with its reflection
preserves its radius, plateaux, support and quantitative Gevrey order.
Thus evenness is a choice, rather than a new hypothesis on the model.
-/

@[expose] public section
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- Symmetric average of the actual first-integration cutoff. -/
noncomputable def firstIntegrationEvenProfile (D : FirstIntegrationCutoff)
    (k : ℝ × ℝ) : ℝ := (1/2 : ℝ) • (D.chi k + D.chi (-k))

theorem firstIntegrationEvenProfile_smooth (D : FirstIntegrationCutoff) :
    ContDiff ℝ ∞ (firstIntegrationEvenProfile D) :=
  (D.chi_smooth.add (D.chi_smooth.comp contDiff_id.neg)).const_smul _

theorem firstIntegrationEvenProfile_even (D : FirstIntegrationCutoff) (k : ℝ × ℝ) :
    firstIntegrationEvenProfile D (-k) = firstIntegrationEvenProfile D k := by
  simp [firstIntegrationEvenProfile,add_comm]

theorem firstIntegration_reflected_root_distance (w : LiquidHoneycombWeights)
    (k : ℝ × ℝ) :
    momentumNorm (-k-liquidRootPlus w) = momentumNorm (k-liquidRootMinus w) ∧
    momentumNorm (-k-liquidRootMinus w) = momentumNorm (k-liquidRootPlus w) := by
  simp [momentumNorm,liquidRootPlus,liquidRootMinus,sub_eq_add_neg]
  constructor <;> congr 1 <;> ring

theorem firstIntegrationEvenProfile_gevrey (D : FirstIntegrationCutoff) :
    ∃ C : ℝ, 0 < C ∧ ∀ m k,
      ‖iteratedFDeriv ℝ m (firstIntegrationEvenProfile D) k‖ ≤
        C^(m+1)*(Nat.factorial m : ℝ)^2*(D.d.1⁻¹)^m := by
  obtain ⟨C,hC,h⟩ := D.chi_gevrey_two
  refine ⟨C,hC,fun m k => ?_⟩
  have hs : ContDiff ℝ ∞ (fun k => D.chi k + D.chi (-k)) :=
    D.chi_smooth.add (D.chi_smooth.comp contDiff_id.neg)
  have hn : ‖iteratedFDeriv ℝ m (fun k => D.chi (-k)) k‖ =
      ‖iteratedFDeriv ℝ m D.chi (-k)‖ :=
    (LinearIsometryEquiv.neg ℝ (E := ℝ × ℝ)).norm_iteratedFDeriv_comp_right D.chi k m
  change ‖iteratedFDeriv ℝ m (fun k => (1/2 : ℝ) • (D.chi k + D.chi (-k))) k‖ ≤ _
  rw [
    iteratedFDeriv_const_smul_apply' (hs.contDiffAt.of_le (by simp)),norm_smul]
  rw [show (fun k => D.chi k + D.chi (-k)) = D.chi + (fun k => D.chi (-k)) from rfl,
    iteratedFDeriv_add_apply (f := D.chi) (g := fun q => D.chi (-q))
      (D.chi_smooth.contDiffAt.of_le (by simp))
      ((D.chi_smooth.comp contDiff_id.neg).contDiffAt.of_le (by simp))]
  have ht := norm_add_le (iteratedFDeriv ℝ m D.chi k)
    (iteratedFDeriv ℝ m (fun k => D.chi (-k)) k)
  rw [hn] at ht
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  linarith [h m k,h m (-k)]

/-- An admissible even real cutoff with the same weights and radius.
No support or Gevrey condition is discarded in making the choice. -/
noncomputable def firstIntegrationEvenCutoff (D : FirstIntegrationCutoff) :
    FirstIntegrationCutoff where
  weights := D.weights
  d := D.d
  chi := firstIntegrationEvenProfile D
  chi_smooth := firstIntegrationEvenProfile_smooth D
  chi_range := by
    intro k
    dsimp [firstIntegrationEvenProfile]
    have h := D.chi_range k
    have hn := D.chi_range (-k)
    constructor <;> linarith
  chi_support := by
    intro k hk
    by_cases h : D.chi k = 0
    · have hn : D.chi (-k) ≠ 0 := by
        intro hn
        exact hk (by simp [firstIntegrationEvenProfile,h,hn])
      have hr := firstIntegration_reflected_root_distance D.weights k
      simpa only [hr.1,hr.2,or_comm] using D.chi_support (-k) hn
    · exact D.chi_support k h
  chi_one := by
    intro k hk
    have hr := firstIntegration_reflected_root_distance D.weights k
    have hn : momentumNorm (-k-liquidRootPlus D.weights) < D.d.1 ∨
        momentumNorm (-k-liquidRootMinus D.weights) < D.d.1 := by
      simpa only [hr.1,hr.2,or_comm] using hk
    norm_num [firstIntegrationEvenProfile,D.chi_one k hk,D.chi_one (-k) hn]
  chi_gevrey_two := firstIntegrationEvenProfile_gevrey D

end TiltedIsing.Impl.RG
