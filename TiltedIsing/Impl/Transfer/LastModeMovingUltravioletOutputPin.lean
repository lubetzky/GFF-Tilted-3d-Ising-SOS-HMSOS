-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletLiftedBBF
import Mathlib.Tactic

/-! # The moving BBF expansion rooted at a surviving field -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false in
/-- For a nonempty exterior word, anchor the moving BBF expansion at a
chosen output occurrence. Its period is fixed to zero and all input
periods are free. The reindexing preserves complex amplitudes before
absolute values, including the phases of the fast and external lines
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingBBFSummand_hasSum_at_outputPin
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
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (l : Fin k → FirstTreePatchLabel n)
    (label : Fin k → Fin (2 * d)) (U : Finset (Fin (2 * d)))
    (pin : Fin k) (x : Fin k → HexCoord)
    (hx : ∀ i, (↑(x i) : HexCoord ⧸ rgPeriodLattice T.basis) = (out (label i)).1) :
    let Γ := rgPeriodLattice T.basis
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance patch F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ cols)
    let entry (Z : Fin (m + 1) → Γ) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => ∑ v, K (cols j).1 v (cols j).2 *
        lastMode_movingFastPairImage T F z y
          (b (cols j).1 v + (Z (cols j).1).val)
          (w (rows i).1 (rows i).2 + (Z (rows i).1).val) 0
    let ext (Z : Fin (m + 1) → Γ) (v : Fin k → Γ) := ∏ i,
      lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w
        (l i) (out (label i)).2 (x i) (Z (l i).1.1) (v i)
    let e := torusFirstTreesTransformExternal K
      (torusFirstTreesPhysicalExternalVector patch D y cB cW out)
    let factor := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ k (fun i => Pi.single (label i) 1))
    let det := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex C s h).det
    HasSum (fun p : (Fin (m + 1) → Γ) × {v : Fin k → Γ // v pin = 0} =>
      factor * (contractionCovarianceProduct (entry p.1) h * ext p.1 p.2.val) * det)
      (torusFirstStepBBFCoordinateSummand a C (e ∘ l) U S h label) := by
  intro Γ C entry ext e factor det
  let root : Fin (m + 1) := 0
  let RootedLift := {Z : Fin (m + 1) → Γ //
    (0 : HexCoord) ∈ ({0} : Finset HexCoord).image (fun v => v + (Z root).val)}
  let E₀ : RootedLift ≃ {Z : Fin (m + 1) → Γ // Z root = 0} :=
    Equiv.subtypeEquivRight (fun Z => by
      simp only [Finset.image_singleton, zero_add, Finset.mem_singleton]
      constructor
      · intro hZ
        exact Subtype.ext hZ.symm
      · rintro hZ
        rw [hZ]
        rfl)
  let E := (E₀.prodCongr (Equiv.refl (Fin k → Γ))).trans
    (lastMode_reanchorUltravioletLifts root pin 0)
  have hE (Z : RootedLift) (v : Fin k → Γ) :
      (E (Z, v)).1 = (fun i => Z.val i - v pin) ∧
      (E (Z, v)).2.val = (fun i => v i - v pin) := ⟨rfl, rfl⟩
  have hentry (Z : Fin (m + 1) → Γ) (c : Γ) :
      entry (fun i => Z i - c) = entry Z := by
    ext i j
    apply Finset.sum_congr rfl
    intro v _
    apply congrArg (K (cols j).1 v (cols j).2 * ·)
    simp only [AddSubgroup.coe_sub]
    have hshift := lastMode_movingFastPairImage_eq_principal_at_lifts T F z y
      (b (cols j).1 v + (Z (cols j).1).val)
      (w (rows i).1 (rows i).2 + (Z (rows i).1).val) (-c) (-c)
    simpa only [sub_self, map_zero, AddSubgroup.coe_neg, sub_eq_add_neg, add_assoc] using hshift.symm
  have hext (Z : Fin (m + 1) → Γ) (v : Fin k → Γ) (c : Γ) :
      ext (fun i => Z i - c) (fun i => v i - c) = ext Z v := by
    apply Finset.prod_congr rfl
    intro i _
    rw [lastMode_ultravioletLiftedExternalEntry_sub_period,
      lastMode_ultravioletLiftedExternalEntry_sub_period K D y cB cW b w _ _ _ (Z (l i).1.1)]
    have hsub : v i - c - (Z (l i).1.1 - c) = v i - Z (l i).1.1 := by
      rw [sub_sub_sub_cancel_right]
    rw [hsub]
  apply E.hasSum_iff.mp
  have hcell : Set.InjOn (QuotientAddGroup.mk' Γ) (({0} : Finset HexCoord) : Set HexCoord) := by
    simpa only [Finset.coe_singleton] using Set.injOn_singleton (QuotientAddGroup.mk' Γ) (0 : HexCoord)
  refine (lastMode_movingBBFSummand_hasSum_of_rootedLifts patch K F z D y cB cW b w hb hw
    rows cols a hr hc S hS h hcompat root {0} 0 hcell (by simp) out l label U x hx).congr_fun ?_
  rintro ⟨Z, v⟩
  obtain ⟨hZ, hv⟩ := hE Z v
  symm
  change factor * (contractionCovarianceProduct (entry Z.val) h * ext Z.val v) * det =
    factor * (contractionCovarianceProduct (entry (E (Z, v)).1) h *
      ext (E (Z, v)).1 (E (Z, v)).2.val) * det
  rw [hZ, hv, hentry, hext]

end TiltedIsing.Impl.Transfer
