-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTrimAssembly
public import TiltedIsing.Impl.RG.JetKernelPretrimNorm
import Mathlib.Tactic

/-!
# Exact mass partition before trimming
 The unchanged sectors and the sectors requiring
Taylor subtraction partition the input word sum. Their norms add
exactly, so the constant-one carry is not charged a sampling constant
or counted a second time in the remainder bound.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The complement of the unchanged irrelevant sectors. Cross-flavor
quadratics are retained in this input partition and deleted by trimming. -/
@[expose] noncomputable def JetKernel.nonIrrelevant {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) : JetKernel p where
  value n a x := if jetIrrelevantWord a then 0 else K.value n a x
  antisymmetric n a x π := by
    simp only [jetIrrelevantWord_comp]
    split_ifs <;> simp [K.antisymmetric]
  support n a h x := by
    split_ifs <;> simp [K.support n a h x]
  translate n a x z := by
    split_ifs <;> simp [K.translate]

/-- The partition is an exact coefficient identity on full kernels. -/
theorem JetKernel.retainIrrelevant_add_nonIrrelevant {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) : K.retainIrrelevant.add K.nonIrrelevant = K := by
  apply JetKernel.ext_value
  funext n a x
  change (if jetIrrelevantWord a then K.value n a x else 0) +
    (if jetIrrelevantWord a then 0 else K.value n a x) = K.value n a x
  split_ifs <;> simp

/-- The mass of each word belongs to precisely one part of the
partition, for every weight (not only a positive shell scale). -/
theorem JetKernel.sectorNorm_partition {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) (n : ℕ) (a : Fin (n + 1) → JetLeg) :
    K.retainIrrelevant.sectorNorm κ s n a + K.nonIrrelevant.sectorNorm κ s n a =
      K.sectorNorm κ s n a := by
  rw [K.retainIrrelevant.sectorNorm_eq_at κ s n a 0,
    K.nonIrrelevant.sectorNorm_eq_at κ s n a 0, K.sectorNorm_eq_at κ s n a 0]
  by_cases ha : jetIrrelevantWord a
  · simp [retainIrrelevant, nonIrrelevant, ha]
  · simp [retainIrrelevant, nonIrrelevant, ha]

/-- The original degree factorial is unchanged by the input partition. -/
theorem JetKernel.degreeNorm_partition {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) (n : ℕ) :
    K.retainIrrelevant.degreeNorm κ s n + K.nonIrrelevant.degreeNorm κ s n =
      K.degreeNorm κ s n := by
  unfold degreeNorm
  rw [← mul_add, ← ENNReal.tsum_add]
  simp_rw [K.sectorNorm_partition]

/-- Full norm mass is partitioned exactly, including infinite masses. -/
theorem JetKernel.normAt_partition {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ ρ s : ℝ) :
    K.retainIrrelevant.normAt κ ρ s + K.nonIrrelevant.normAt κ ρ s =
      K.normAt κ ρ s := by
  unfold normAt
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro n
  rw [← mul_add, K.degreeNorm_partition]

/-- The same exact partition holds when spatial and jet scales differ. -/
theorem JetKernel.pretrimDegreeNorm_partition {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ s : ℝ) (n : ℕ) :
    K.retainIrrelevant.pretrimDegreeNorm κ s n +
      K.nonIrrelevant.pretrimDegreeNorm κ s n = K.pretrimDegreeNorm κ s n := by
  unfold pretrimDegreeNorm
  rw [← mul_add, ← ENNReal.tsum_add]
  congr 1
  apply tsum_congr
  intro a
  simp_rw [RenormalizedCovariantKernel.pinnedNorm_eq_anchorMass _ _ 0]
  by_cases ha : jetIrrelevantWord a
  · simp [RenormalizedCovariantKernel.anchorMass, sector, retainIrrelevant,
      nonIrrelevant, ha]
  · simp [RenormalizedCovariantKernel.anchorMass, sector, retainIrrelevant,
      nonIrrelevant, ha]

/-- The pre-trimming input norm has an exact disjoint mass partition. -/
theorem JetKernel.pretrimNorm_partition {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ ρ s : ℝ) :
    K.retainIrrelevant.pretrimNorm κ ρ s + K.nonIrrelevant.pretrimNorm κ ρ s =
      K.pretrimNorm κ ρ s := by
  unfold pretrimNorm
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro n
  rw [← mul_add, K.pretrimDegreeNorm_partition]

end TiltedIsing.Impl.RG
