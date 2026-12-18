-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalWeightedMass
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletHistoryCases
import Mathlib.Tactic

/-! # Weighted signed moving BBF comparison on the positive exterior degrees -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

/-- The positive-degree torus coordinate of an actual contraction history
differs from its signed principal expansion by the weighted all-output
residual. The weight is a function of the physical support and is carried
through the assignment sum. The comparison is exact for an empty residual
block (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingBBF_weightedSignedCoordinate_le_fullChart
    {T : RGTorusShape} {m : ℕ} {n t : Fin (m + 1) → ℕ}
    (patch : ∀ v, RGTorusPatchSupport T (n v) (t v))
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (cB cW : ℝ)
    (b w : (v : Fin (m + 1)) → Fin (n v) → HexCoord)
    (hb : ∀ v j, (↑(b v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((patch v).black j).val.1)
    (hw₁ : ∀ v j, (↑(w v j) : HexCoord ⧸ rgPeriodLattice T.basis) = ((patch v).white j).val.1)
    {q d k : ℕ} (rows cols : Fin q → Σ v, Fin (n v))
    (a : GaussianOccurrenceFamily (Fin (m + 1)) (q + q + (k + 1)))
    (hr : ∀ i, (rows i).1 = a.blackVertex i) (hc : ∀ j, (cols j).1 = a.whiteVertex j)
    (S : Finset (ForestPair (Fin (m + 1))))
    (hS : S ∈ wickSpanningTrees) (h : ContractionHistory q S.toList.length)
    (hcompat : ContractionHistoryCompatible S.toList a.blackVertex a.whiteVertex h)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (hout : Function.Injective out) (l : Fin (k + 1) → FirstTreePatchLabel n)
    (weight : (HexCoord ⧸ rgPeriodLattice T.basis) ×
      (Fin k → (HexCoord ⧸ rgPeriodLattice T.basis)) → ℝ) (hw : ∀ p, 0 ≤ weight p) :
    let Γ := rgPeriodLattice T.basis
    let Q := HexCoord ⧸ Γ
    let support := {U : Finset (Fin (2 * d)) // U.card = k + 1}
    ∀ (v : support → Fin (k + 1) → Fin (2 * d)),
      (∀ U, Function.Injective (v U)) → (∀ U, Finset.univ.image (v U) = U.val) →
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance patch F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ cols)
    let entry (Z : Fin (m + 1) → Γ) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ v, K (cols j).1 v (cols j).2 * lastMode_movingFastPairImage T F z y
        (b (cols j).1 v + (Z (cols j).1).val)
        (w (rows i).1 (rows i).2 + (Z (rows i).1).val) 0
    let det (M : Matrix (Fin q) (Fin q) ℂ) := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex M s h).det
    let colour (i : Fin (k + 1)) := !(l i).2
    let error (p : ((Fin (m + 1) → Γ) × Q) × (Fin k → HexCoord)) :=
      (contractionCovarianceProduct (entry p.1.1) h * (det C - det (entry p.1.1))) *
        ∏ i, lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w (l i) (colour i)
          (Fin.cons (α := fun _ => HexCoord) (infraredTorusImageEquiv Γ (p.1.2, 0)) p.2 i)
          (p.1.1 (l i).1.1) 0
    ∀ (pin : Fin (k + 1)) (W : support → ℝ),
    let position (U : support) (σ : Equiv.Perm (Fin (k + 1))) :=
      ((out (v U (σ 0))).1, fun i => (out (v U (σ i.succ))).1)
    (∀ U σ, W U = weight (position U σ)) →
    (∀ U, 1 ≤ W U) →
    let I (j : Fin (k + 1)) := (Fin (m + 1) → Γ) × {δ : Fin (k + 1) → Γ // δ j = 0}
    let x (i : Fin (2 * d)) := infraredTorusImageEquiv Γ ((out i).1, 0)
    let e := torusFirstTreesTransformExternal K
      (torusFirstTreesPhysicalExternalVector patch D y cB cW out)
    let actual (U : support) :=
      ∑ label, torusFirstStepBBFCoordinateSummand a C (e ∘ l) U.val S h label
    let principal (U : support) (p : I pin) :=
      ∑ σ : Equiv.Perm (Fin (k + 1)),
        ((a.wickSign * (contractionHistorySign h : ℂ)) *
          (monomialBasis d).coord U.val (ExteriorAlgebra.ιMulti ℂ (k + 1)
            (fun i => Pi.single (v U (σ i)) 1))) *
          (contractionCovarianceProduct (entry p.1) h *
            ∏ i, lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w (l i) (out (v U (σ i))).2
              (x (v U (σ i))) (p.1 (l i).1.1) (p.2.val (σ i))) * det (entry p.1)
    let full (p : ((Fin (m + 1) → Γ) × Q) × (Fin k → HexCoord)) :=
      weight (p.1.2, fun i => ↑(p.2 i)) * ‖error p‖
    Summable full ∨ q - S.toList.length = 0 →
    (∀ U, Summable (principal U)) ∧
    ((∑ U, W U * ‖actual U - ∑' p, principal U p‖) ≤ ∑' p, full p) ∧
    (q - S.toList.length = 0 → ∀ U, actual U = ∑' p, principal U p) := by
  intro Γ Q support v hv hU C entry det colour error pin W position hW hOne I x e actual principal full hsource
  have hdet (hEmpty : q - S.toList.length = 0) (C' : Matrix (Fin q) (Fin q) ℂ) :
      det C' = 1 :=
    lastMode_movingResidualIntegral_eq_one_of_empty S a.blackVertex a.whiteVertex C' h hEmpty
  have hs : Summable full := by
    rcases hsource with hs | hEmpty
    · exact hs
    have hz : full = fun _ => 0 := by
      funext p
      dsimp only [full, error]
      rw [hdet hEmpty C, hdet hEmpty (entry p.1.1), sub_self, mul_zero, zero_mul, norm_zero, mul_zero]
    rw [hz]
    exact summable_zero
  obtain ⟨hraw, hbudget⟩ :=
    lastMode_movingBBF_physicalResidualMass_le_fullChart patch K F z D y cB cW b w rows cols a S h
      out hout l weight hw v hv hU pin W hW hOne hs
  have hx (i : Fin (2 * d)) : (↑(x i) : Q) = (out i).1 :=
    infraredTorusImageEquiv_quotient Γ (out i).1 0
  have hmain (U : support) : Summable (principal U) ∧
      ‖actual U - ∑' p, principal U p‖ ≤ ∑' p : I pin,
        ∑ σ : Equiv.Perm (Fin (k + 1)),
          ‖(contractionCovarianceProduct (entry p.1) h *
            ∏ i, lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w (l i) (out (v U (σ i))).2
              (x (v U (σ i))) (p.1 (l i).1.1) (p.2.val (σ i))) * (det C - det (entry p.1))‖ := by
    have hcompare := lastMode_movingBBF_assignmentSum_residual_le_at_physicalPin
      patch K F z D y cB cW b w hb hw₁ rows cols a hr hc S hS h hcompat out l
      (v U) (hv U) pin (x ∘ v U) (fun j => hx (v U j)) (hraw U)
    dsimp only at hcompare
    rw [hU U] at hcompare
    dsimp only [actual, principal, entry, det, e, C, I, Γ]
    exact hcompare
  refine ⟨fun U => (hmain U).1, ?_, ?_⟩
  · exact (Finset.sum_le_sum fun U _ =>
      mul_le_mul_of_nonneg_left (hmain U).2 (zero_le_one.trans (hOne U))).trans hbudget
  · intro hEmpty U
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    refine (hmain U).2.trans_eq ?_
    simp only [hdet hEmpty, sub_self, mul_zero, norm_zero, Finset.sum_const_zero, tsum_zero]

end TiltedIsing.Impl.Transfer
