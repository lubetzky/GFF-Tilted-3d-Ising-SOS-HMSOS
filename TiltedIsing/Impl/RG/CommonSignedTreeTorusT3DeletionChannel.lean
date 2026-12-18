-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3DeletionResidual
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterWinding
import Mathlib.Tactic

/-! # Signed selected and residual factors on relabelled BBF histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical MeasureTheory

/-- Relabelling a complete occurrence family preserves the original
order in each vertex. The native Wick multiplier therefore transforms
by exactly the sign of the change of slot labels. -/
theorem physicalT3OccurrenceRelabel_wickSign {V : Type*} [Fintype V] [LinearOrder V]
    {q n : ℕ} (a : GaussianOccurrenceFamily V (q + q + n))
    (e : Equiv.Perm (Fin (q + q + n))) :
    (firstTreeOccurrenceRelabel a e).wickSign = (e.sign : ℂ) * a.wickSign := by
  have hperm : gaussianOccurrencePermutation _ (firstTreeOccurrenceRelabel a e).partition =
      (gaussianOccurrencePermutation _ a.partition).trans e.symm := by
    have hList : List.ofFn (gaussianOccurrencePermutation _ (firstTreeOccurrenceRelabel a e).partition) =
        List.ofFn (e.symm ∘ gaussianOccurrencePermutation _ a.partition) := by
      rw [gaussianOccurrencePermutation_ofFn, ← List.map_ofFn, gaussianOccurrencePermutation_ofFn]
      simp only [firstTreeOccurrenceRelabel, List.map_flatten, List.map_map, Function.comp_def]
    exact Equiv.ext (congrFun (List.ofFn_injective hList))
  rw [GaussianOccurrenceFamily.wickSign, GaussianOccurrenceFamily.wickSign, hperm,
    Equiv.Perm.sign_trans]
  change (((e⁻¹).sign * (gaussianOccurrencePermutation _ a.partition).sign : ℤˣ) : ℂ) * _ = _
  simp only [Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul, mul_assoc]

/-- Relabelling the original selected slots transports their covariance
product without changing the forest-edge order. -/
theorem physicalT3DeletionRelabel_covariance {q r : ℕ}
    (b w : Equiv.Perm (Fin q)) (C : Matrix (Fin q) (Fin q) ℂ)
    (h : ContractionHistory q r) :
    contractionCovarianceProduct C (physicalT3DeletionRelabel r q b w h) =
      contractionCovarianceProduct (C.submatrix b w) h := by
  obtain ⟨hb, hw⟩ := physicalT3DeletionRelabel_selected b w h
  rw [jetKernelOneStep_history_covariance_slots, jetKernelOneStep_history_covariance_slots, hb, hw,
    List.zipWith_map]
  rfl

/-- At every point of the original BBF cube the change in deletion sign
is paired with the two determinant signs. This formula also holds when
the residual matrix is singular. -/
theorem physicalT3DeletionRelabel_signed_residual {V : Type*} [Fintype V] [LinearOrder V]
    {q : ℕ} (S : Finset (ForestPair V)) (b w : Equiv.Perm (Fin q))
    (black white : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ) (t : S → ℝ)
    (h : ContractionHistory q S.toList.length) :
    let h' := physicalT3DeletionRelabel S.toList.length q b w h
    (contractionHistorySign h' : ℂ) *
        (wickResidualMatrix S (black ∘ b) (white ∘ w) (C.submatrix b w) t h).det =
      (contractionHistorySign h : ℂ) * (b.sign : ℂ) * (w.sign : ℂ) *
        (wickResidualMatrix S black white C t h').det := by
  intro h'
  obtain ⟨rb, rw, hb, hw, hsign⟩ := physicalT3DeletionRelabel_residual b w h
  change ∀ i, contractionResidualBlack h' (rb i) = b (contractionResidualBlack h i) at hb
  change ∀ j, contractionResidualWhite h' (rw j) = w (contractionResidualWhite h j) at hw
  let M := wickResidualMatrix S black white C t h'
  have hmatrix : M.submatrix rb rw =
      wickResidualMatrix S (black ∘ b) (white ∘ w) (C.submatrix b w) t h := by
    ext i j
    simp only [M, Matrix.submatrix_apply, wickResidualMatrix, hb i, hw j, Function.comp_apply]
  have hdet : (M.submatrix rb rw).det = (rw.sign : ℂ) * ((rb.sign : ℂ) * M.det) := by
    rw [show M.submatrix rb rw = (M.submatrix rb id).submatrix id rw from rfl,
      Matrix.det_permute', Matrix.det_permute]
  rw [← hmatrix, hdet]
  have hs : (contractionHistorySign h' : ℂ) * (rb.sign : ℂ) * (rw.sign : ℂ) =
      (contractionHistorySign h : ℂ) * (b.sign : ℂ) * (w.sign : ℂ) := by
    exact_mod_cast congrArg (fun u : ℤˣ => (u : ℤ)) hsign
  change (contractionHistorySign h' : ℂ) * ((rw.sign : ℂ) * ((rb.sign : ℂ) * M.det)) = _
  rw [show (contractionHistorySign h' : ℂ) * ((rw.sign : ℂ) * ((rb.sign : ℂ) * M.det)) =
      ((contractionHistorySign h' : ℂ) * (rb.sign : ℂ) * (rw.sign : ℂ)) * M.det by ac_rfl,
    hs]

/-- Signed transport of the two contracted factors through the BBF
integral. The permutation signs are explicit for cancellation against
the native Wick permutation and the emitted ordering. -/
theorem physicalT3DeletionRelabel_signed_channel {V : Type*} [Fintype V] [LinearOrder V]
    {q : ℕ} (S : Finset (ForestPair V)) (b w : Equiv.Perm (Fin q))
    (black white : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ)
    (h : ContractionHistory q S.toList.length) :
    let h' := physicalT3DeletionRelabel S.toList.length q b w h
    (contractionHistorySign h' : ℂ) * contractionCovarianceProduct (C.submatrix b w) h *
        outerResidualIntegral S (black ∘ b) (white ∘ w) h (C.submatrix b w) =
      (contractionHistorySign h : ℂ) * (b.sign : ℂ) * (w.sign : ℂ) * contractionCovarianceProduct C h' *
        outerResidualIntegral S black white h' C := by
  intro h'
  have hI : (contractionHistorySign h' : ℂ) *
        outerResidualIntegral S (black ∘ b) (white ∘ w) h (C.submatrix b w) =
      (contractionHistorySign h : ℂ) * (b.sign : ℂ) * (w.sign : ℂ) *
        outerResidualIntegral S black white h' C := by
    unfold outerResidualIntegral
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall
      fun t => physicalT3DeletionRelabel_signed_residual S b w black white C t h)
  rw [← physicalT3DeletionRelabel_covariance b w C h]
  calc
    _ = ((contractionHistorySign h' : ℂ) *
          outerResidualIntegral S (black ∘ b) (white ∘ w) h (C.submatrix b w)) *
        contractionCovarianceProduct C h' := by ac_rfl
    _ = _ := by rw [hI]; ac_rfl

end TiltedIsing.Impl.RG.Packet3

