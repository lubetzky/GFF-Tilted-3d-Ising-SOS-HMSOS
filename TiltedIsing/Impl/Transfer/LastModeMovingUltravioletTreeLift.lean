-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletImage
public import TiltedIsing.Impl.Transfer.WitnessFirstStepVacuumTreeLift

/-! # Actual moving tree lines in the rooted physical lifts -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- Sum the moving BBF tree-line product over the physical lifts rooted
at one input cell. For each contracted pair the column is summed before
taking the product, and its entire period image becomes the principal
line in the lifted endpoints (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingSelectedTreeLines_hasSum_of_rootCell
    {T : RGTorusShape} {m : ℕ} {n t : Fin (m + 1) → ℕ}
    (patch : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (y : Fin 3 → ℂ)
    (b w : (v : Fin (m + 1)) → Fin (n v) → HexCoord)
    (hb : ∀ v j, (↑(b v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((patch v).black j).val.1)
    (hw : ∀ v j, (↑(w v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((patch v).white j).val.1)
    {q : ℕ} (rows columns : Fin q → Σ v, Fin (n v))
    (S : Finset (ForestPair (Fin (m + 1)))) (hS : S ∈ wickSpanningTrees (V := Fin (m + 1)))
    (h : ContractionHistory q S.toList.length)
    (root : Fin (m + 1)) (cells : Finset HexCoord) (x : HexCoord)
    (hcell : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) (cells : Set HexCoord))
    (hx : QuotientAddGroup.mk' (rgPeriodLattice T.basis) x ∈
      cells.image (QuotientAddGroup.mk' (rgPeriodLattice T.basis))) :
    let row i := rows ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm i))
    let col i := columns ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm i))
    (∀ i, s((row i).1, (col i).1) = s((S.toList.get i).1.1, (S.toList.get i).1.2)) →
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance patch F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ columns)
    let RootedLift := {Z : Fin (m + 1) → rgPeriodLattice T.basis //
      x ∈ @Finset.image HexCoord HexCoord (fun a b => Classical.propDecidable (a = b))
        (fun v => v + (Z root).val) cells}
    HasSum (fun Z : RootedLift => ∏ i, ∑ j, K (col i).1 j (col i).2 *
      lastMode_movingFastPairImage T F z y
        (b (col i).1 j + (Z.val (col i).1).val)
        (w (row i).1 (row i).2 + (Z.val (row i).1).val) 0)
      (contractionCovarianceProduct C h) := by
  classical
  intro row col hends C RootedLift
  obtain ⟨e, he⟩ := witnessFirstStepVacuum_treeLiftEquiv_of_rootCell
    (rgPeriodLattice T.basis) S hS (fun i => (row i).1) (fun i => (col i).1) hends
    root cells x hcell hx
  let mode := Equiv.arrowCongr' (Equiv.refl (Fin S.toList.length))
    (torusFirstStep_periodModeEquiv T).toEquiv
  let E : RootedLift ≃ (Fin S.toList.length → torusFirstStepModePeriodLattice T) := e.trans mode
  have hE (Z : RootedLift) (i : Fin S.toList.length) :
      E Z i = torusFirstStep_periodModeEquiv T (Z.val (row i).1 - Z.val (col i).1) := by
    change torusFirstStep_periodModeEquiv T (e Z i) = _
    rw [he]
  let line (i : Fin S.toList.length) (γ : torusFirstStepModePeriodLattice T) :=
    ∑ j, K (col i).1 j (col i).2 *
      lastMode_movingFastPairImage T F z y (b (col i).1 j) (w (row i).1 (row i).2) γ
  have hsum : HasSum (fun p : Fin S.toList.length → torusFirstStepModePeriodLattice T =>
      ∏ i, line i (p i)) (contractionCovarianceProduct C h) :=
    lastMode_movingSelectedTreeLines_hasSum patch K F z y b w hb hw rows columns h
  refine (E.hasSum_iff.mpr hsum).congr_fun fun Z => ?_
  symm
  change (∏ i, line i (E Z i)) = _
  apply Finset.prod_congr rfl
  intro i _
  unfold line
  rw [hE]
  apply Finset.sum_congr rfl
  intro j _
  rw [lastMode_movingFastPairImage_eq_principal_at_lifts]

end TiltedIsing.Impl.Transfer
