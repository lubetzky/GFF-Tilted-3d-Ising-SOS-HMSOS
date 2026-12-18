-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyExternalProfiles
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic

/-! # Compact-uniform normalization of the exterior root profiles -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Dimers
open scoped BigOperators Classical

/-- A common absolute ordinary row gives a common weighted row also for
all restricted exterior columns. The only translations are the three
fixed honeycomb displacements. Step 1 of the proof of Proposition 5.12 [`st:first-external`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]. -/
theorem coefficientRgExternalKernelFamily_weighted_majorant_of_ordinary
    {X : Type*} (w : X → LiquidHoneycombWeights) (f : X → (ℤ × ℤ) → ℂ)
    {a : ℝ} (ha : 0 ≤ a) (row : (ℤ × ℤ) → ℝ) (hrow₀ : ∀ z, 0 ≤ row z)
    (hrow : Summable fun z => firstIntegrationSpatialWeight a z * row z)
    (hmajor : ∀ t z, ‖f t z‖ ≤ row z) :
    ∃ m : (ℤ × ℤ) → ℝ, (∀ z, 0 ≤ m z) ∧ Summable m ∧
      ∀ t j z, firstIntegrationSpatialWeight a z *
        ‖firstStepFamilyExternalKernelFamily (w t) (f t) j z‖ ≤ m z := by
  let offset : Fin 3 → ℤ × ℤ := ![(0, 0), (1, 0), (0, 1)]
  have hoff (r : Fin 3) (z : ℤ × ℤ) : fatPatternSymbolNeighbor z r = z + offset r := by
    fin_cases r <;> simp [offset, fatPatternSymbolNeighbor]
  let g (r : Fin 3) (z : ℤ × ℤ) := firstIntegrationSpatialWeight a z * row (z + offset r)
  have hg (r : Fin 3) : Summable (g r) := by
    have hs : Summable fun z => firstIntegrationSpatialWeight a z * ‖(row z : ℂ)‖ := by
      simpa only [Complex.norm_real, Real.norm_of_nonneg (hrow₀ _)] using hrow
    simpa only [g, Complex.norm_real, Real.norm_of_nonneg (hrow₀ _)] using
      firstIntegration_weightedSummable_shift ha hs (offset r)
  have hg₀ (r : Fin 3) (z : ℤ × ℤ) : 0 ≤ g r z :=
    mul_nonneg (Real.exp_pos _).le (hrow₀ _)
  refine ⟨fun z => ∑ r, g r z, fun z => Finset.sum_nonneg fun r _ => hg₀ r z,
    summable_sum (fun r _ => hg r), ?_⟩
  intro t j z
  cases j with
  | none =>
    have hterm := mul_le_mul_of_nonneg_left (hmajor t z) (show 0 ≤ firstIntegrationSpatialWeight a z from (Real.exp_pos _).le)
    exact (show _ ≤ g 0 z by simpa [g, offset, firstStepFamilyExternalKernelFamily, show (0, 0) = (0 : ℤ × ℤ) from rfl] using hterm).trans
      (Finset.single_le_sum (fun r _ => hg₀ r z) (Finset.mem_univ 0))
  | some R =>
    have hcol : ‖firstStepFamilyExternalKernelFamily (w t) (f t) (some R) z‖ ≤
        ∑ r : Fin 3, row (z + offset r.rev) := by
      unfold firstStepFamilyExternalKernelFamily
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro r _
      split_ifs
      · rw [norm_mul, hoff]
        have hw : ‖((![(w t).c, (w t).b, (w t).a] r : ℝ) : ℂ)‖ ≤ 1 := by
          have he : (![ (w t).c, (w t).b, (w t).a ] r : ℝ) =
              fatPatternSymbolWeight (w t) r.rev := by
            fin_cases r <;> rfl
          rw [he, Complex.norm_real, Real.norm_of_nonneg
            (fatPatternSymbolWeight_bounds (w t) r.rev).1]
          exact (fatPatternSymbolWeight_bounds (w t) r.rev).2
        exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (hmajor t _)
      · simpa only [norm_zero] using hrow₀ (z + offset r.rev)
    have hm := mul_le_mul_of_nonneg_left hcol
      (show 0 ≤ firstIntegrationSpatialWeight a z from (Real.exp_pos _).le)
    rw [Finset.mul_sum] at hm
    refine hm.trans_eq ?_
    exact Fintype.sum_equiv Fin.revPerm _ _ (fun r => rfl)

/-- Normalize the common exterior row on a compact weight chart. The
active columns have positive mass, and the empty restriction contributes
zero. Each mass is continuous by the same summable row used to dominate
the numerator. Step 5 of the proof of Proposition 5.12 [`st:first-trees`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]. -/
theorem coefficientRgExternalCommonProfile_majorant_of_compact
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (w : X → LiquidHoneycombWeights) (f : X → (ℤ × ℤ) → ℂ)
    (a : ℝ) (m : (ℤ × ℤ) → ℝ) (hm₀ : ∀ z, 0 ≤ m z) (hm : Summable m)
    (hmajor : ∀ t j z, firstIntegrationSpatialWeight a z *
      ‖firstStepFamilyExternalKernelFamily (w t) (f t) j z‖ ≤ m z)
    (hcont : ∀ j z, Continuous fun t => firstStepFamilyExternalKernelFamily (w t) (f t) j z)
    (hactive : ∀ t j, j ≠ some ∅ → ∃ z, firstStepFamilyExternalKernelFamily (w t) (f t) j z ≠ 0) :
    ∃ M : (ℤ × ℤ) → ℝ, (∀ z, 0 ≤ M z) ∧ Summable M ∧
      ∀ t z, firstStepFamilyExternalCommonProfile (w t) (f t) a z ≤ M z := by
  classical
  let q (t : X) (j : FirstTreeExternalKernelType) (z : ℤ × ℤ) :=
    firstIntegrationSpatialWeight a z * ‖firstStepFamilyExternalKernelFamily (w t) (f t) j z‖
  have hq₀ (t) (j) (z) : 0 ≤ q t j z := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  let mass (j : FirstTreeExternalKernelType) (t : X) := ∑' z, q t j z
  have hc (j : FirstTreeExternalKernelType) : Continuous (mass j) :=
    continuous_tsum (fun z => continuous_const.mul (hcont j z).norm) hm
      (fun z t => (Real.norm_of_nonneg (hq₀ t j z)).le.trans (hmajor t j z))
  have hpos (j : FirstTreeExternalKernelType) (hj : j ≠ some ∅) (t : X) : 0 < mass j t := by
    obtain ⟨z, hz⟩ := hactive t j hj
    exact (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hz)).trans_le
      ((hm.of_nonneg_of_le (hq₀ t j) (hmajor t j)).le_tsum z fun z _ => hq₀ t j z)
  have hlower (j : FirstTreeExternalKernelType) : ∃ b : ℝ, 0 < b ∧
      ∀ t, j ≠ some ∅ → b ≤ mass j t := by
    by_cases hj : j = some ∅
    · exact ⟨1, one_pos, fun _ hne => (hne hj).elim⟩
    · obtain ⟨b, hb, hbound⟩ := isCompact_univ.exists_forall_le' (hc j).continuousOn
        (fun t _ => hpos j hj t)
      exact ⟨b, hb, fun t _ => hbound t (Set.mem_univ t)⟩
  choose b hb hbmass using hlower
  let M (z : ℤ × ℤ) := ∑ j : FirstTreeExternalKernelType, m z / b j
  refine ⟨M, fun z => Finset.sum_nonneg fun j _ => div_nonneg (hm₀ z) (hb j).le,
    summable_sum (fun j _ => hm.div_const (b j)), ?_⟩
  intro t z
  change (∑ j : FirstTreeExternalKernelType, q t j z / mass j t) ≤ M z
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : j = some ∅
  · subst j
    have hq : q t (some ∅) z = 0 := by simp [q, firstStepFamilyExternalKernelFamily]
    rw [hq, zero_div]
    exact div_nonneg (hm₀ z) (hb _).le
  · exact (div_le_div_of_nonneg_right (hmajor t j z) (hpos j hj t).le).trans
      (div_le_div_of_nonneg_left (hm₀ z) (hb j) (hbmass j t hj))

end TiltedIsing.Impl.RG
