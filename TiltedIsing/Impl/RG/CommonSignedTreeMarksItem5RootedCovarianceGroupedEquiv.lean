-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceCutoff

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffRestore
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffFibre

/-! # Group the covariance subfamily of the original cutoff -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- At fixed relative requests the placements, covariance marks and
recursive occurrence tuple of an original branching column. -/
abbrev CovariancePlacementColumn {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent)
    (z : (i : Fin (r + 2)) → Item5ChildAllocation (L := JetLeg) d.family pivot owner i) :=
  Σ x : {x : Fin (r + 2) → Pt // x (owner 0) = 0},
    Σ k : Fin h.1.val.toList.length ⊕
        (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length)),
      (childFamily X Y j d ((rootedEquiv (u := 0) pivot).symm
        (⟨π, owner, h, ⟨c, .inr k⟩, z, x⟩ : Item5BranchRootedLabel d.family m pivot))).Ix

/-- Group the actual covariance columns by arity, color, exterior
permutation, allocation, complete history and relative child requests. -/
abbrev CovarianceGroupedColumn {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length) :=
  Σ r : ℕ, Σ d : JetKernelOneStepColorDatum (r + 2), Σ π : Equiv.Perm (Fin d.external),
    Σ owner : Fin (m + 1) → Fin (r + 2), Σ h : ChannelIx d.family,
    Σ c : Fin (r + 2) → Item5InputComponent,
    Σ z : (i : Fin (r + 2)) → Item5ChildAllocation (L := JetLeg) d.family (pivot r d) owner i,
      CovariancePlacementColumn X Y j d (pivot r d) π owner h c z

/-- The grouping preserves the selected mark and each dependent child
occurrence. Its range is the entire line and cofactor subfamily. -/
noncomputable def covarianceGroupedEquiv {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length) :
    CovarianceGroupedColumn X Y j m pivot ≃
      {v : Item5RootedCutoffColumn X Y j m pivot // ¬ isChildColumn v} where
  toFun := fun ⟨r, d, π, owner, h, c, z, x, k, a⟩ =>
    ⟨⟨r, d, ⟨π, owner, h, ⟨c, .inr k⟩, z, x⟩, a⟩, by rintro ⟨_, hk⟩; cases hk⟩
  invFun := fun ⟨⟨r, d, ⟨π, owner, h, ⟨c, mark⟩, z, x⟩, a⟩, hm⟩ => by
    cases mark with
    | inl k => exact (hm ⟨k, rfl⟩).elim
    | inr k => exact ⟨r, d, π, owner, h, c, z, x, k, a⟩
  left_inv := by rintro ⟨r, d, π, owner, h, c, z, x, k, a⟩; rfl
  right_inv := by
    rintro ⟨⟨r, d, ⟨π, owner, h, ⟨c, mark⟩, z, x⟩, a⟩, hm⟩
    cases mark with
    | inl k => exact (hm ⟨k, rfl⟩).elim
    | inr k => rfl

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
