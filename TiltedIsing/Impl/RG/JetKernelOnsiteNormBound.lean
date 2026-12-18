-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelExteriorMass
import Mathlib.Tactic

/-!
# Norm bound of a local exterior monomial

§5.4.1 [`sec:infrared-scales`]. The n! occurrence count cancels
the degree normalization, leaving the canonical coefficient with its
jet and engineering scale powers.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Factorial normalization cancels the entire occurrence-word mass
of an actual on-site monomial. -/
theorem JetKernel.onsite_degreeNorm_le (p : Fin 2 → ℝ × ℝ)
    (n : ℕ) (he : Even (n + 2)) (b : Fin (n + 2) → JetLeg)
    (hb : InfraredBalancedLabels (fun i => (b i).1))
    (hm : jetWordMomentum p b = 0) (c : ℂ) (κ s : ℝ) (hs : 0 ≤ s) :
    (JetKernel.onsite p (n + 2) (by omega) he b hb hm c).degreeNorm κ s n ≤
      ENNReal.ofReal (‖c‖ * s ^ jetWordOrder b) := by
  let K := JetKernel.onsite p (n + 2) (by omega) he b hb hm c
  have hK : K.IsOnsite := JetKernel.onsite_isOnsite _ _ _ _ _ _ _ _
  have hv (a : Fin (n + 2) → JetLeg) : K.value (n + 2) a (fun _ => 0) =
      c * jetWordDelta b a := by
    simp only [K, JetKernel.onsite_value, jetWordDelta, Function.comp_id]
    simp
  have hsum : (∑ a : Fin (n + 2) → JetLeg,
      ENNReal.ofReal (‖c * jetWordDelta b a‖ * s ^ jetWordOrder a)) ≤
      (Nat.factorial (n + 2) : ENNReal) * ENNReal.ofReal (‖c‖ * s ^ jetWordOrder b) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ =>
      mul_nonneg (norm_nonneg _) (pow_nonneg hs _))]
    have hh := ENNReal.ofReal_le_ofReal (jetWordDelta_weighted_mass_le b c s hs)
    simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using hh
  change K.degreeNorm κ s n ≤ _
  unfold degreeNorm
  simp_rw [hK.sectorNorm_eq κ s (n + 1), hv]
  rw [tsum_fintype]
  calc
    _ ≤ (Nat.factorial (n + 2) : ENNReal)⁻¹ *
        ((Nat.factorial (n + 2) : ENNReal) *
          ENNReal.ofReal (‖c‖ * s ^ jetWordOrder b)) := mul_le_mul_right hsum _
    _ = _ := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp), one_mul]

/-- Only the monomial's own degree contributes to its norm. -/
theorem JetKernel.onsite_normAt_eq (p : Fin 2 → ℝ × ℝ)
    (n : ℕ) (he : Even (n + 2)) (b : Fin (n + 2) → JetLeg)
    (hb : InfraredBalancedLabels (fun i => (b i).1))
    (hm : jetWordMomentum p b = 0) (c : ℂ) (κ ρ s : ℝ) :
    (JetKernel.onsite p (n + 2) (by omega) he b hb hm c).normAt κ ρ s =
      ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
        (JetKernel.onsite p (n + 2) (by omega) he b hb hm c).degreeNorm κ s n := by
  unfold normAt
  apply tsum_eq_single n
  intro j hj
  rw [JetKernel.degreeNorm_eq_zero_of_value_zero]
  · exact mul_zero _
  · intro a x
    have hn : j + 2 ≠ n + 2 := by omega
    simp [JetKernel.onsite, hj]

/-- The dimensionless norm of a local exterior monomial has no extra
permutation constant. -/
theorem JetKernel.onsite_normAt_le (p : Fin 2 → ℝ × ℝ)
    (n : ℕ) (he : Even (n + 2)) (b : Fin (n + 2) → JetLeg)
    (hb : InfraredBalancedLabels (fun i => (b i).1))
    (hm : jetWordMomentum p b = 0) (c : ℂ) (κ ρ s : ℝ) (hs : 0 ≤ s) :
    (JetKernel.onsite p (n + 2) (by omega) he b hb hm c).normAt κ ρ s ≤
      ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
        ENNReal.ofReal (‖c‖ * s ^ jetWordOrder b) := by
  rw [JetKernel.onsite_normAt_eq]
  exact mul_le_mul_right (JetKernel.onsite_degreeNorm_le p n he b hb hm c κ s hs) _

end TiltedIsing.Impl.RG
