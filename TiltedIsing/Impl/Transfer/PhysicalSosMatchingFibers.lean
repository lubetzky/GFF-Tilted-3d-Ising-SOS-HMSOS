-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalSosStripRatio
public import TiltedIsing.Impl.Transfer.PhysicalSosTwoStageVolume
public import TiltedIsing.Impl.Transfer.RootingVolumeAggregate
import TiltedIsing.Impl.Tetris.SortingIteration

/-! # Complete physical SOS histories indexed by matchings

The fiber has no height cutoff. Its two intermediate
surfaces are the actual sorting maps; hence specifying the initial height
specifies the whole history. The reference is the lift in `[0,N₀)`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical BigOperators

/-- The final monotone surface of a physical SOS history. -/
def physicalSosFinalHeight (S : ℤ × ℤ → ℤ) : ℤ × ℤ → ℤ :=
  physicalSosT1Height (physicalSosT2Height S)

/-- Complete, unrestricted two-step histories ending at the canonical lift
of `M`. No finite-slab cutoff is imposed. -/
abbrev PhysicalSosMatchingFiber (n Θ₁ Θ₂ : ℕ+)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :=
  {S : PhysicalSosHeightClass n Θ₁ Θ₂ // physicalSosFinalHeight S.1 =
    diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2}

/-- The complete two-step fiber weight of the physical matching. -/
def physicalSosMatchingPartition (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) : ℝ :=
  ∑' S : PhysicalSosMatchingFiber n Θ₁ Θ₂ M, physicalSosHeightWeight β S.1

/-- The sorted reference belongs to the physical HMSOS carrier. -/
def physicalSosFinalClass {n Θ₁ Θ₂ : ℕ+} (S : PhysicalSosHeightClass n Θ₁ Θ₂) :
    PhysicalHmsosHeightClass n Θ₁ Θ₂ := by
  have h := SosSorting.physicalSosSortedStages n Θ₁ Θ₂ S.1 S.2
  exact ⟨physicalSosFinalHeight S.1,h.2.1,h.2.2.2⟩

/-- Sorting preserves the common strip for the complete history. -/
theorem physicalSosFinal_volume {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosHeightClass n Θ₁ Θ₂) :
    physicalHmsosVolume n (physicalSosFinalHeight S.1) = physicalHmsosVolume n S.1 := by
  have h := physicalSosSorting_volume n Θ₁ Θ₂ S.1 S.2
  simpa only [rootingVolume, physicalHmsosVolume, ← Fin.sum_univ_eq_sum_range,
    physicalSosFinalHeight] using (h.1.trans h.2).symm

/-- The final monotone graph is fixed by the outer sorting operation. -/
theorem physicalSosFinal_fixed {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosHeightClass n Θ₁ Θ₂) :
    rootingT1Config (physicalSosFinalHeight S.1) =
      occupiedCubeConfiguration (physicalSosFinalHeight S.1) := by
  have h := SosSorting.physicalSosSortedStages n Θ₁ Θ₂ S.1 S.2
  obtain ⟨M,hM⟩ := SosSorting.physicalSosSlab n Θ₁ Θ₂ _ h.2.1
  apply tetris_eq_self_of_antitone 0 _
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M _ hM 0)
  intro c
  have hc := h.2.2.1 (c.1,c.2.1)
  change physicalSosFinalHeight S.1 (c.1+1,c.2.1) ≤ physicalSosFinalHeight S.1 (c.1,c.2.1) at hc
  change decide (c.2.2 < physicalSosFinalHeight S.1 (c.1+1,c.2.1)) ≤
    decide (c.2.2 < physicalSosFinalHeight S.1 (c.1,c.2.1))
  by_cases hh : c.2.2 < physicalSosFinalHeight S.1 (c.1+1,c.2.1)
  · simp [hh, show c.2.2 < physicalSosFinalHeight S.1 (c.1,c.2.1) by omega]
  · simp [hh]

/-- Equality of occupied graphs determines the integer heights. -/
theorem physicalSosHeight_eq_of_graph_eq (S T : ℤ × ℤ → ℤ)
    (h : occupiedCubeConfiguration S = occupiedCubeConfiguration T) : S = T := by
  funext x
  have hh (z : ℤ) : decide (z < S x) = decide (z < T x) := congrFun h (x.1,x.2,z)
  have h1 := hh (S x)
  have h2 := hh (T x)
  by_contra hn
  rcases lt_or_gt_of_ne hn with hl | hl
  · have : ¬ S x < S x := lt_irrefl _
    have ht : S x < T x := hl
    simp [ht] at h1
  · have ht : T x < S x := hl
    simp [ht] at h2

/-- The canonical reference of a diagonal-strip history is exactly the final
sorted height; this is an equality of lifts, not just projected matchings. -/
theorem physicalSosFinal_eq_selected {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosDiagonalStrip n Θ₁ Θ₂) :
    physicalSosFinalHeight S.1.1 = physicalHmsosSelectedLift n Θ₁ Θ₂ (physicalSosFinalClass S.1) := by
  let p : RootingVolumePreimageBundle n Θ₁ Θ₂ :=
    ⟨physicalSosFinalClass S.1, by
      change 0 ≤ physicalHmsosVolume n (physicalSosFinalHeight S.1.1) ∧
        physicalHmsosVolume n (physicalSosFinalHeight S.1.1) < _
      rw [physicalSosFinal_volume S.1]
      exact S.2⟩
  have h := rootingVolumePreimageBundle_t1 n Θ₁ Θ₂ p
  rw [show p.1.1 = physicalSosFinalHeight S.1.1 from rfl, physicalSosFinal_fixed S.1] at h
  have hfix := diagonalTilingVolumeLift_t1_fixed n Θ₁ Θ₂
    (physicalHmsosSelectedTiling n Θ₁ Θ₂ p.1).1
    (physicalHmsosSelectedTiling n Θ₁ Θ₂ p.1).2
  change rootingT1Config (physicalHmsosSelectedLift n Θ₁ Θ₂ p.1) = _ at hfix
  rw [hfix] at h
  exact physicalSosHeight_eq_of_graph_eq _ _ h

/-- Disintegration of the diagonal strip into the actual complete two-step
fibers over compatible matchings. -/
def physicalSosMatchingFiberEquiv (n Θ₁ Θ₂ : ℕ+) :
    PhysicalSosDiagonalStrip n Θ₁ Θ₂ ≃
      Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂, PhysicalSosMatchingFiber n Θ₁ Θ₂ M where
  toFun S := ⟨physicalHmsosSelectedTiling n Θ₁ Θ₂ (physicalSosFinalClass S.1),
    ⟨S.1, physicalSosFinal_eq_selected S⟩⟩
  invFun p := ⟨p.2.1, by
    have hv := physicalSosFinal_volume p.2.1
    rw [p.2.2] at hv
    change 0 ≤ physicalHmsosVolume n p.2.1.1 ∧
      physicalHmsosVolume n p.2.1.1 < _
    rw [← hv]
    exact diagonalTilingVolumeLift_volume_window n Θ₁ Θ₂ p.1.1 p.1.2⟩
  left_inv S := by apply Subtype.ext; rfl
  right_inv p := by
    rcases p with ⟨M,S,hS⟩
    have hLift := diagonalTilingVolumeLift_rootingT1 n Θ₁ Θ₂ M.1 M.2
    have hphys : (physicalSosFinalClass S).1 ∈ physicalHmsosHeights n Θ₁ Θ₂ := by
      rw [← physicalHmsosRootingClass_eq_periods]
      exact (physicalSosFinalClass S).2
    have hselected : physicalHmsosSelectedTiling n Θ₁ Θ₂ (physicalSosFinalClass S) = M := by
      apply Subtype.ext
      change rootingT1TorusTiling n Θ₁ Θ₂ (physicalSosFinalHeight S.1) hphys = M.1
      have hbase := (rooting_volume_charge_and_bijection n Θ₁ Θ₂).2.2.1 M.1 M.2
      have hEq := rootingT1TorusTiling_eq_of_config_eq n Θ₁ Θ₂
        (physicalSosFinalHeight S.1) (diagonalTilingVolumeLift n Θ₁ Θ₂ M.1 M.2)
        hphys hLift.1 (congrArg rootingT1Config hS)
      exact hEq.trans hbase.2.2
    cases hselected
    rfl

/-- The matching-indexed partition ratio, for every
positive inverse temperature and every positive integral winding sector. -/
theorem physicalSos_partition_ratio (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    (∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      Summable (fun S : PhysicalSosMatchingFiber n Θ₁ Θ₂ M => physicalSosHeightWeight β S.1)) ∧
    Summable (fun M : RootingVolumeTorusTiling n Θ₁ Θ₂ => physicalSosMatchingPartition β M) ∧
    physicalSosAtomPartition β n Θ₁ Θ₂ =
      (((n : ℕ) : ℝ)^2 / ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)) *
        ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂, physicalSosMatchingPartition β M := by
  let e := physicalSosMatchingFiberEquiv n Θ₁ Θ₂
  let w := fun p : (Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      PhysicalSosMatchingFiber n Θ₁ Θ₂ M) => physicalSosHeightWeight β p.2.1
  have hs := (physicalSos_strip_ratio β hβ n Θ₁ Θ₂).1
  have hew (S) : w (e S) = physicalSosHeightWeight β S.1 := rfl
  have hsw : Summable w := e.summable_iff.mp (hs.congr (fun S => (hew S).symm))
  have hsplit := (summable_sigma_of_nonneg (f := w) (fun p => (Real.exp_pos _).le)).1 hsw
  refine ⟨hsplit.1,hsplit.2,?_⟩
  have he : physicalSosDiagonalPartition β n Θ₁ Θ₂ =
      ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂, physicalSosMatchingPartition β M := by
    unfold physicalSosDiagonalPartition
    calc
      (∑' S : PhysicalSosDiagonalStrip n Θ₁ Θ₂, physicalSosHeightWeight β S.1) =
          ∑' S : PhysicalSosDiagonalStrip n Θ₁ Θ₂, w (e S) := tsum_congr (fun S => (hew S).symm)
      _ = ∑' p, w p := e.tsum_eq w
      _ = _ := hsw.tsum_sigma
  rw [← he]
  exact (physicalSos_strip_ratio β hβ n Θ₁ Θ₂).2

end
end TiltedIsing.Impl.Transfer
