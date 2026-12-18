-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletTreeLift
import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum

/-! # Weighted tree-line mass over rooted moving lifts -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- The product of the weighted principal lines of the actual moving
forest is summable over its rooted lifts. Its mass is bounded by the
product of the periodized weighted rows at the actual input slots.
The distance is measured after lifting, as required to pay for a
nonprincipal residual image (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingSelectedTreeLines_weightedMass_le_of_rootCell
    {T : RGTorusShape} {m : ℕ} {n : Fin (m + 1) → ℕ}
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (y : Fin 3 → ℂ)
    (b w b₀ w₀ : (v : Fin (m + 1)) → Fin (n v) → HexCoord)
    {q : ℕ} (rows columns : Fin q → Σ v, Fin (n v))
    (S : Finset (ForestPair (Fin (m + 1)))) (hS : S ∈ wickSpanningTrees)
    (h : ContractionHistory q S.toList.length)
    (root : Fin (m + 1)) (cells : Finset HexCoord) (x : HexCoord)
    (hcell : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) (cells : Set HexCoord))
    (hx : QuotientAddGroup.mk' (rgPeriodLattice T.basis) x ∈
      cells.image (QuotientAddGroup.mk' (rgPeriodLattice T.basis)))
    (wt : HexCoord → ℝ) (hwt : ∀ u, 0 ≤ wt u) :
    let row i := rows ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm i))
    let col i := columns ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm i))
    (∀ i, s((row i).1, (col i).1) = s((S.toList.get i).1.1, (S.toList.get i).1.2)) →
    let RootedLift := {Z : Fin (m + 1) → rgPeriodLattice T.basis //
      x ∈ @Finset.image HexCoord HexCoord (fun a b => Classical.propDecidable (a = b))
        (fun v => v + (Z root).val) cells}
    let mass (i : Fin S.toList.length) (γ : torusFirstStepModePeriodLattice T) :=
      wt (b₀ (col i).1 (col i).2 - w₀ (row i).1 (row i).2 + γ.val) *
        ‖∑ j, K (col i).1 j (col i).2 *
          lastMode_movingFastPairImage T F z y (b (col i).1 j) (w (row i).1 (row i).2) γ‖
    ∀ (bound : Fin S.toList.length → ℝ),
      (∀ i, Summable (mass i)) → (∀ i, (∑' γ, mass i γ) ≤ bound i) →
    let liftedMass (Z : RootedLift) := ∏ i,
      wt ((b₀ (col i).1 (col i).2 - torusFirstStepModeCoordinates (Z.val (col i).1).val) -
        (w₀ (row i).1 (row i).2 - torusFirstStepModeCoordinates (Z.val (row i).1).val)) *
      ‖∑ j, K (col i).1 j (col i).2 *
        lastMode_movingFastPairImage T F z y
          (b (col i).1 j + (Z.val (col i).1).val)
          (w (row i).1 (row i).2 + (Z.val (row i).1).val) 0‖
    Summable liftedMass ∧ (∑' Z, liftedMass Z) ≤ ∏ i, bound i := by
  intro row col hends RootedLift mass bound hs hb liftedMass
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
  have heq (Z : RootedLift) : liftedMass Z = ∏ i, mass i (E Z i) := by
    apply Finset.prod_congr rfl
    intro i _
    unfold mass
    rw [hE]
    have hwtArg :
        (b₀ (col i).1 (col i).2 - torusFirstStepModeCoordinates (Z.val (col i).1).val) -
            (w₀ (row i).1 (row i).2 - torusFirstStepModeCoordinates (Z.val (row i).1).val) =
          b₀ (col i).1 (col i).2 - w₀ (row i).1 (row i).2 +
            (torusFirstStep_periodModeEquiv T (Z.val (row i).1 - Z.val (col i).1)).val := by
      change _ = _ + torusFirstStepModeCoordinates ((Z.val (row i).1).val - (Z.val (col i).1).val)
      rw [map_sub]
      abel
    rw [hwtArg]
    apply congrArg (_ * ·)
    apply congrArg norm
    apply Finset.sum_congr rfl
    intro j _
    rw [lastMode_movingFastPairImage_eq_principal_at_lifts]
  obtain ⟨hMass, hBound⟩ := jetKernelOneStep_fintype_product_rows mass bound
    (fun i γ => mul_nonneg (hwt _) (norm_nonneg _)) hs hb
  exact ⟨(E.summable_iff.mpr hMass).congr (fun Z => (heq Z).symm),
    (tsum_congr heq).trans_le ((E.tsum_eq _).trans_le hBound)⟩

end TiltedIsing.Impl.Transfer
