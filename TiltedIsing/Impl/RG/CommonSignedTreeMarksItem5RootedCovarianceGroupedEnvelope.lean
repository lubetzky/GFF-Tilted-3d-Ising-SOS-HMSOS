-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceGroupedEquiv

/-! # Transport covariance envelopes from the grouped carrier -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

private theorem move_env_equiv {P I J : Type*} (E : I ≃ J)
    (row : P → J → ENNReal) (cap : ENNReal)
    (h : Env (fun u i => row u (E i)) cap) : Env row cap := by
  obtain ⟨B, hB, hsum⟩ := h
  refine ⟨B ∘ E.symm, ?_, (E.symm.tsum_eq B).trans_le hsum⟩
  intro u j
  simpa only [Function.comp_apply, E.apply_symm_apply] using hB u (E.symm j)

/-- Move an envelope on all grouped covariance columns to the original
recursive cutoff. The column index preserves every occurrence. -/
theorem original_covariance_env_of_groupedCovariance {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (cap : ENNReal) :
    let A := X.sourceWickAddresses Y j false
    let E := Item5RootedCutoffColumn.placedEquiv X Y j m pivot
    let G := covarianceGroupedEquiv X Y j m pivot
    let covariance (a : Σ p : Item5RelativeSourceSlot m, (A (p.atAnchor 0)).Ix) :=
      X.sourceWickMarkKind Y j false (a.1.atAnchor 0) a.2 ≠ .child
    Env (fun u v => Item5PlacedCutoffColumn.row F w κ b s t u (E (G v).val)) cap →
    Env (fun u a => if covariance a then
      item5RelativeOccurrenceRow A (D.item5PositiveAddressTransport.wick X Y j false m)
        F w κ b s t u a else 0) cap := by
  intro A E G covariance h
  let I := {v : Item5RootedCutoffColumn X Y j m pivot // ¬ isChildColumn v}
  let row (u : Pt) (v : I) := Item5PlacedCutoffColumn.row F w κ b s t u (E v.val)
  have hrooted := move_env_equiv G row cap h
  exact Item5RootedCutoffColumn.original_covariance_env_of_rooted X Y j m pivot F w κ b s t cap hrooted

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
