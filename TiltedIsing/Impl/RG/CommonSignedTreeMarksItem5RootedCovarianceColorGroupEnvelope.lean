-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceColorGroups

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceColorEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceGroupedEnvelope

/-! # Sum the color groups on the original covariance cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- Bounds at each original color assemble into the entire covariance
subfamily on the original cutoff. The transfer continues to distinguish
the tree-line and residual-entry occurrence at every history. -/
theorem sourceWickCovariance_env_of_colorGroups {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length)
    (F : Item5Cutoff) (κ τ b : ℝ) (keep : List (Option ℕ) → Prop)
    (cap : ∀ r, (Fin (m + 1) → Fin (r + 2)) → (Fin (r + 2) → Item5InputComponent) →
      JetKernelOneStepColorDatum (r + 2) → ENNReal) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let A := X.sourceWickAddresses Y j false
    let covariance (a : Σ p : Item5RelativeSourceSlot m, (A (p.atAnchor 0)).Ix) :=
      X.sourceWickMarkKind Y j false (a.1.atAnchor 0) a.2 ≠ .child
    (∀ r owner c d, Env (CovarianceColorColumn.row (X := X) (Y := Y) (j := j)
      (d := d) (pivot := pivot r d) (owner := owner) (c := c) F κ τ b keep) (cap r owner c d)) →
    Env (fun u a => if covariance a then item5RelativeOccurrenceRow A
      (D.item5PositiveAddressTransport.wick X Y j false m) F w κ b s t u a else 0)
      (∑' r, ∑' owner, ∑' c, ∑' d, cap r owner c d) := by
  intro s t w A covariance henv
  let I := CovarianceColorGroup X Y j m pivot
  let E := covarianceColorGroupEquiv X Y j m pivot
  let G := covarianceGroupedEquiv X Y j m pivot
  let R := Item5RootedCutoffColumn.placedEquiv X Y j m pivot
  let read (u : Pt) (v : I) := CovarianceColorColumn.row F κ τ b keep u v.2.2.2.2
  have hslices r owner c d := henv r owner c d
  have hrow : Env read (∑' r, ∑' owner, ∑' c, ∑' d, cap r owner c d) :=
    covarianceEnv_sigma read _ fun r =>
      covarianceEnv_sigma _ _ fun owner =>
        covarianceEnv_sigma _ _ fun c => covarianceEnv_sigma _ _ fun d => hslices r owner c d
  refine original_covariance_env_of_groupedCovariance X Y j m pivot F w κ b s t _ ?_
  let placed (u : Pt) (v : CovarianceGroupedColumn X Y j m pivot) :=
    Item5PlacedCutoffColumn.row F w κ b s t u (R (G v).val)
  refine move_env_equiv E placed _ ?_
  exact hrow.of_le (fun u v => (covarianceColorGroup_row_eq X Y j m pivot F κ τ b keep u v).le) le_rfl

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
