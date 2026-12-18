-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceColorEnvelope

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffRestore
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffReindex
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceGroupedEquiv

/-! # Reorder the original covariance columns for the color count -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- Group the actual covariance occurrences by arity, ordered allocation,
component tuple and color. Each fixed color retains all exterior
permutations, histories, relative requests and recursive occurrences. -/
abbrev CovarianceColorGroup {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length) :=
  Σ r : ℕ, Σ owner : Fin (m + 1) → Fin (r + 2), Σ c : Fin (r + 2) → Item5InputComponent,
    Σ d : JetKernelOneStepColorDatum (r + 2), CovarianceColorColumn X Y j d (pivot r d) owner c

/-- The counted color grouping retains precisely the same dependent
covariance occurrences as the original rooted grouping. -/
noncomputable def covarianceColorGroupEquiv {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length) :
    CovarianceColorGroup X Y j m pivot ≃ CovarianceGroupedColumn X Y j m pivot where
  toFun := fun ⟨r, owner, c, d, π, h, z, x, mark, addr⟩ => ⟨r, d, π, owner, h, c, z, x, mark, addr⟩
  invFun := fun ⟨r, d, π, owner, h, c, z, x, mark, addr⟩ => ⟨r, owner, c, d, π, h, z, x, mark, addr⟩
  left_inv := by rintro ⟨r, owner, c, d, π, h, z, x, mark, addr⟩; rfl
  right_inv := by rintro ⟨r, d, π, owner, h, c, z, x, mark, addr⟩; rfl

/-- The reordered color group reads the same original cutoff row. -/
theorem covarianceColorGroup_row_eq {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length)
    (F : Item5Cutoff) (κ τ b : ℝ) (keep : List (Option ℕ) → Prop)
    (u : Pt) (v : CovarianceColorGroup X Y j m pivot) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let E := covarianceColorGroupEquiv X Y j m pivot
    let G := covarianceGroupedEquiv X Y j m pivot
    let R := Item5RootedCutoffColumn.placedEquiv X Y j m pivot
    Item5PlacedCutoffColumn.row F w κ b s t u (R (G (E v)).val) =
      CovarianceColorColumn.row F κ τ b keep u v.2.2.2.2 := by
  intro s t w E G R
  rcases v with ⟨r, owner, c, d, π, h, z, x, mark, addr⟩
  let v₀ : Item5BranchRootedLabel d.family m (pivot r d) := ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩
  let p : Item5PlacedCutoffColumn X Y j m := ⟨r, d, (rootedEquiv (u := 0) (pivot r d)).symm v₀, addr⟩
  let g : CovarianceGroupedColumn X Y j m pivot := ⟨r, d, π, owner, h, c, z, x, mark, addr⟩
  let a : CovarianceColorGroup X Y j m pivot := ⟨r, owner, c, d, π, h, z, x, mark, addr⟩
  let b₀ : Item5RootedCutoffColumn X Y j m pivot := ⟨r, d, v₀, addr⟩
  have he : E a = g := rfl
  have hg : (G g).val = b₀ := rfl
  have hp : R b₀ = p := rfl
  have hplaced := (congrArg (fun g => R (G g).val) he).trans ((congrArg R hg).trans hp)
  have h₁ := congrArg (Item5PlacedCutoffColumn.row F w κ b s t u) hplaced
  have h₂ : Item5PlacedCutoffColumn.row F w κ b s t u p =
      CovarianceColorColumn.row (X := X) (Y := Y) (j := j) (d := d)
        (pivot := pivot r d) (owner := owner) (c := c) F κ τ b keep u ⟨π, h, z, x, mark, addr⟩ := rfl
  with_reducible exact h₁.trans h₂

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
