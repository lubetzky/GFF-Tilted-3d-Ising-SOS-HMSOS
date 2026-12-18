-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletLiftedExternalProduct
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletTreeLift
public import TiltedIsing.Impl.RG.TorusFirstStepImageBBFCoordinates
import Mathlib.Tactic

/-! # The moving BBF term on joint input and output lifts -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped BigOperators Classical

/-- Re-anchor joint input and output lifts at the retained output
used by the relative planar chart. The common shift moves the input
root freely and sets the chosen output period to zero. All edge
displacements are preserved. -/
@[expose] def lastMode_reanchorUltravioletLifts
    {V I H : Type*} [AddCommGroup H] (root : V) (pin : I) (p₀ : H) :
    ({Z : V → H // Z root = p₀} × (I → H)) ≃
      ((V → H) × {q : I → H // q pin = 0}) where
  toFun p := (fun v => p.1.val v - p.2 pin, ⟨fun i => p.2 i - p.2 pin, sub_self _⟩)
  invFun p := (⟨fun v => p.1 v + (p₀ - p.1 root),
    (add_comm _ _).trans (sub_add_cancel _ _)⟩, fun i => p.2.val i + (p₀ - p.1 root))
  left_inv p := by
    have hroot := p.1.property
    apply Prod.ext
    · apply Subtype.ext
      funext v
      change p.1.val v - p.2 pin + (p₀ - (p.1.val root - p.2 pin)) = _
      rw [hroot]
      abel
    · funext i
      change p.2 i - p.2 pin + (p₀ - (p.1.val root - p.2 pin)) = _
      rw [hroot]
      abel
  right_inv p := by
    have hpin := p.2.property
    apply Prod.ext
    · funext v
      change p.1 v + (p₀ - p.1 root) - (p.2.val pin + (p₀ - p.1 root)) = _
      rw [hpin, zero_add, add_sub_cancel_right]
    · apply Subtype.ext
      funext i
      change p.2.val i + (p₀ - p.1 root) - (p.2.val pin + (p₀ - p.1 root)) = _
      rw [hpin, zero_add, add_sub_cancel_right]

set_option backward.isDefEq.respectTransparency false in
/-- The actual moving torus BBF summand is a signed sum over the
rooted input lifts and the surviving output lifts. The torus residual
determinant stays attached to each lift, so its difference from the
planar residual can be estimated on those very same lines
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingBBFSummand_hasSum_of_rootedLifts
    {T : RGTorusShape} {m : ℕ} {n t : Fin (m + 1) → ℕ}
    (patch : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (cB cW : ℝ)
    (b w : (v : Fin (m + 1)) → Fin (n v) → HexCoord)
    (hb : ∀ v j, (↑(b v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((patch v).black j).val.1)
    (hw : ∀ v j, (↑(w v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((patch v).white j).val.1)
    {q d k : ℕ} (rows cols : Fin q → Σ v, Fin (n v))
    (a : GaussianOccurrenceFamily (Fin (m + 1)) (q + q + k))
    (hr : ∀ i, (rows i).1 = a.blackVertex i) (hc : ∀ j, (cols j).1 = a.whiteVertex j)
    (S : Finset (ForestPair (Fin (m + 1)))) (hS : S ∈ wickSpanningTrees)
    (h : ContractionHistory q S.toList.length)
    (hcompat : ContractionHistoryCompatible S.toList a.blackVertex a.whiteVertex h)
    (root : Fin (m + 1)) (cells : Finset HexCoord) (x₀ : HexCoord)
    (hcell : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) (cells : Set HexCoord))
    (hx₀ : QuotientAddGroup.mk' (rgPeriodLattice T.basis) x₀ ∈
      cells.image (QuotientAddGroup.mk' (rgPeriodLattice T.basis)))
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (l : Fin k → FirstTreePatchLabel n)
    (label : Fin k → Fin (2 * d)) (U : Finset (Fin (2 * d)))
    (x : Fin k → HexCoord)
    (hx : ∀ i, (↑(x i) : HexCoord ⧸ rgPeriodLattice T.basis) = (out (label i)).1) :
    let Γ := rgPeriodLattice T.basis
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance patch F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ cols)
    let RootedLift := {Z : Fin (m + 1) → Γ //
      x₀ ∈ @Finset.image HexCoord HexCoord (fun a b => Classical.propDecidable (a = b))
        (fun v => v + (Z root).val) cells}
    let entry (Z : RootedLift) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => ∑ v, K (cols j).1 v (cols j).2 *
        lastMode_movingFastPairImage T F z y
          (b (cols j).1 v + (Z.val (cols j).1).val)
          (w (rows i).1 (rows i).2 + (Z.val (rows i).1).val) 0
    let ext (Z : RootedLift) (v : Fin k → Γ) := ∏ i,
      lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w
        (l i) (out (label i)).2 (x i) (Z.val (l i).1.1) (v i)
    let e := torusFirstTreesTransformExternal K
      (torusFirstTreesPhysicalExternalVector patch D y cB cW out)
    let factor := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ k (fun i => Pi.single (label i) 1))
    let det := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex C s h).det
    HasSum (fun p : RootedLift × (Fin k → Γ) =>
      factor * (contractionCovarianceProduct (entry p.1) h * ext p.1 p.2) * det)
      (torusFirstStepBBFCoordinateSummand a C (e ∘ l) U S h label) := by
  intro Γ C RootedLift entry ext e factor det
  let line (Z : RootedLift) := contractionCovarianceProduct (entry Z) h
  have hends (i : Fin S.toList.length) :=
    contractionHistoryCompatible_get S.toList a.blackVertex a.whiteVertex h hcompat i
  have hline : HasSum line (contractionCovarianceProduct C h) := by
    refine (lastMode_movingSelectedTreeLines_hasSum_of_rootCell patch K F z y b w hb hw rows cols S hS h
      root cells x₀ hcell hx₀ (by simpa only [hr, hc] using hends)).congr_fun fun Z => ?_
    exact torusFirstStep_contractionCovarianceProduct_eq_selectedLines (entry Z) h
  let base (v : Fin k → Γ) := ∏ i, lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w
    (l i) (out (label i)).2 (x i) 0 (v i)
  have hbase : HasSum base (∏ i, e (l i) (label i)) :=
    lastMode_ultravioletLiftedExternalProduct_hasSum patch K D y cB cW out b w hb hw
      l label x hx (fun _ => 0)
  let rel : RootedLift × (Fin k → Γ) ≃ RootedLift × (Fin k → Γ) :=
    Equiv.prodCongrRight (fun Z : RootedLift => Equiv.subRight (fun i : Fin k => Z.val (l i).1.1))
  have hrel (p : RootedLift × (Fin k → Γ)) : ext p.1 p.2 = base (rel p).2 := by
    apply Finset.prod_congr rfl
    intro i _
    exact lastMode_ultravioletLiftedExternalEntry_sub_period K D y cB cW b w
      (l i) (out (label i)).2 (x i) (p.1.val (l i).1.1) (p.2 i)
  have hnorm : Summable (fun p : RootedLift × (Fin k → Γ) => ‖line p.1 * base p.2‖) := by
    simp only [norm_mul]
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 ⟨?_, ?_⟩
    · exact fun Z => hbase.summable.norm.mul_left ‖line Z‖
    · simpa only [tsum_mul_left] using hline.summable.norm.mul_right (∑' v, ‖base v‖)
  have hprod : HasSum (fun p : RootedLift × (Fin k → Γ) => line p.1 * base p.2)
      (contractionCovarianceProduct C h * ∏ i, e (l i) (label i)) := by
    refine hnorm.of_norm.hasSum_iff.mpr ?_
    rw [← hline.summable.tsum_mul_tsum hbase.summable hnorm.of_norm, hline.tsum_eq, hbase.tsum_eq]
  have H : HasSum (fun p : RootedLift × (Fin k → Γ) => line p.1 * ext p.1 p.2)
      (contractionCovarianceProduct C h * ∏ i, e (l i) (label i)) :=
    (rel.hasSum_iff.mpr hprod).congr_fun (fun p => congrArg (line p.1 * ·) (hrel p))
  have hval : factor * (contractionCovarianceProduct C h * ∏ i, e (l i) (label i)) * det =
      torusFirstStepBBFCoordinateSummand a C (e ∘ l) U S h label := by
    unfold factor det torusFirstStepBBFCoordinateSummand
    simp only [Function.comp_apply]
    ring
  rw [← hval]
  exact (H.mul_left factor).mul_right det

end TiltedIsing.Impl.Transfer
