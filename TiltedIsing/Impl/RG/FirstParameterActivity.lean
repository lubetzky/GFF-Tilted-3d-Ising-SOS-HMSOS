-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstParameterRooted
public import TiltedIsing.Impl.RG.FirstParameterSeries
import Mathlib.Tactic

/-! # Actual infinite rooted support sums

Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]. The sums range over the actual planar RG patterns,
and the only counting inputs below are fields of the admissible
coefficient family. A predicate indicates which supports contribute.
-/

@[expose] public section
open Classical Filter
open scoped Topology
namespace TiltedIsing.Impl.RG
open Lozenge

/-- Rooted size-envelope weight on the actual planar pattern carrier. -/
noncomputable def firstRootedPatternWeight (root : HexVertex)
    (family : RGPlanarPattern → Prop) (q : ℝ) (P : RGPlanarPattern) : ℝ :=
  if root ∈ rgPlanarPatternSupport P.1 ∧ family P then q^rgPlanarPatternSize P else 0

/-- Infinite sum of the rooted size envelopes, Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]. -/
noncomputable def firstRootedPatternActivity (root : HexVertex)
    (family : RGPlanarPattern → Prop) (q : ℝ) : ℝ :=
  ∑' P, firstRootedPatternWeight root family q P

theorem firstRootedPatternWeight_nonneg (root : HexVertex)
    (family : RGPlanarPattern → Prop) (q : ℝ) (hq : 0 ≤ q) (P : RGPlanarPattern) :
    0 ≤ firstRootedPatternWeight root family q P := by
  unfold firstRootedPatternWeight
  split_ifs <;> positivity

theorem firstRootedPatternActivity_le_of_counts (root : HexVertex)
    (family : RGPlanarPattern → Prop) (k : ℕ) (r q : ℝ)
    (hr : 0 ≤ r) (hq : 0 ≤ q) (hrq : r*q < 1)
    (hsize : ∀ P, family P → k ≤ rgPlanarPatternSize P)
    (hcount : ∀ m : ℕ, ((rgPlanarRootedPatterns root m family).ncard : ℝ) ≤ r^m) :
    Summable (firstRootedPatternWeight root family q) ∧
      firstRootedPatternActivity root family q ≤ (r*q)^k/(1-r*q) := by
  apply firstPlanarRooted_sum_le_of_bounds root family _ k r q hr hq hrq
    (firstRootedPatternWeight_nonneg root family q hq)
  · intro P hP
    have h : root ∈ rgPlanarPatternSupport P.1 ∧ family P := by
      by_contra h
      simp [firstRootedPatternWeight,h] at hP
    exact ⟨h.1,h.2,hsize P h.2⟩
  · intro P
    unfold firstRootedPatternWeight
    split_ifs <;> simp [pow_nonneg hq]
  · exact hcount

theorem firstPlanarPatternSize_pos (P : RGPlanarPattern) : 0 < rgPlanarPatternSize P :=
  (Set.ncard_pos P.2.1).mpr P.nonempty

/-- Both admissible pattern classes contribute to the thin split.
Their actual rooted sums are bounded separately, without silently
treating an infinite `ncard` as a finite count. -/
theorem firstRootedAllPatternActivity_le {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ F.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ F.parameterRange) (root : HexVertex) (q : ℝ)
    (hq : 0 ≤ q) (ht : F.C₀*q < 1) (hf : Real.exp (F.epsilon β)*q < 1) :
    Summable (firstRootedPatternWeight root (fun _ => True) q) ∧
      firstRootedPatternActivity root (fun _ => True) q ≤
        (F.C₀*q)/(1-F.C₀*q)+
          (Real.exp (F.epsilon β)*q)/(1-Real.exp (F.epsilon β)*q) := by
  have hthin := firstRootedPatternActivity_le_of_counts root (F.planarThin β ξ)
    1 F.C₀ q F.C₀_pos.le hq ht (fun P _ => firstPlanarPatternSize_pos P)
    (fun m => by exact_mod_cast F.planar_thin_root_count β hβ ξ hξ root m)
  have hfat := firstRootedPatternActivity_le_of_counts root (F.planarFat β ξ)
    1 (Real.exp (F.epsilon β)) q (Real.exp_pos _).le hq hf
    (fun P _ => firstPlanarPatternSize_pos P) (fun m => by
      simpa only [← Real.exp_nat_mul,mul_comm] using F.planar_fat_root_count β hβ ξ hξ root m)
  have hmajorant (P : RGPlanarPattern) : firstRootedPatternWeight root (fun _ => True) q P ≤
      firstRootedPatternWeight root (F.planarThin β ξ) q P+
        firstRootedPatternWeight root (F.planarFat β ξ) q P := by
    by_cases hroot : root ∈ rgPlanarPatternSupport P.1
    · rcases F.planar_classified β hβ ξ hξ P with htP | hfP
      · simp only [firstRootedPatternWeight,hroot,htP,true_and,and_self,ite_true]
        apply le_add_of_nonneg_right
        split_ifs <;> positivity
      · simp only [firstRootedPatternWeight,hroot,hfP,true_and,and_self,ite_true]
        apply le_add_of_nonneg_left
        split_ifs <;> positivity
    · simp [firstRootedPatternWeight,hroot]
  have hsum := hthin.1.add hfat.1
  have hs := hsum.of_nonneg_of_le
    (firstRootedPatternWeight_nonneg root (fun _ => True) q hq) hmajorant
  refine ⟨hs,?_⟩
  apply (hs.tsum_le_tsum hmajorant hsum).trans
  rw [hthin.1.tsum_add hfat.1]
  simpa only [pow_one,firstRootedPatternActivity] using add_le_add hthin.2 hfat.2

end TiltedIsing.Impl.RG
