-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumSourceLifts
public import TiltedIsing.Impl.RG.JetKernelOneStepWickSplitFubini
import TiltedIsing.Impl.RG.JetKernelOneStepHistorySlots

/-! # The signed selected-line product on the lifted vacuum history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- The chosen Wick contractions determine which two complete endpoints
supply a selected-line image. The periods assigned to the source incidences
fix the common translation. Only the selected lines are expanded here. This
keeps the residual cofactor free to be marked entry by entry on the same lift.
See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem vacuumSourceLift_product_hasSum_of_images
    {Γ : Type*} [AddCommGroup Γ] {r m q : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (b w : Fin q → Fin (r + 1))
    (h : ContractionHistory q S.toList.length)
    (hc : ContractionHistoryCompatible S.toList b w h)
    (owner : Fin (m + 1) → Fin (r + 1)) (offset : Fin (m + 1) → Γ)
    (image : Fin q → Fin q → Γ → ℂ) (C : Matrix (Fin q) (Fin q) ℂ)
    (habs : ∀ i j, Summable (fun γ => ‖image i j γ‖))
    (himage : ∀ i j, HasSum (image i j) (C i j)) :
    let lifted (u : VacuumSourceLifts Γ owner offset) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => image i j (u.val.1 (b i) - u.val.1 (w j))
    Summable (fun u => ‖contractionCovarianceProduct (lifted u) h‖) ∧
      HasSum (fun u => contractionCovarianceProduct (lifted u) h)
        (contractionCovarianceProduct C h) := by
  intro lifted
  let B := jetKernelOneStepHistoryBlackEmbedding h
  let W := jetKernelOneStepHistoryWhiteEmbedding h
  let left := b ∘ B
  let right := w ∘ W
  let E := vacuumSourceLifts_equiv S hS left owner offset
  have hends (l : Fin S.toList.length) :
      s(left l, right l) = s((S.toList.get l).1.1, (S.toList.get l).1.2) :=
    contractionHistoryCompatible_get S.toList b w h hc l
  let row (γ : Fin S.toList.length → Γ) := ∏ l, image (B l) (W l) (γ l)
  have hRow (u : VacuumSourceLifts Γ owner offset) :
      row (E u) = contractionCovarianceProduct (lifted u) h := by
    rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines]
    apply Finset.prod_congr rfl
    intro l _
    rw [show E u l = u.val.1 (left l) - u.val.1 (right l) from
      vacuumSourceLifts_equiv_apply S hS left right hends owner offset u l]
    rfl
  have hnorm : Summable (fun γ => ‖row γ‖) := by
    simp only [row, norm_prod]
    exact (jetKernelOneStep_fintype_product_rows
      (fun l γ => ‖image (B l) (W l) γ‖)
      (fun l => ∑' γ, ‖image (B l) (W l) γ‖)
      (fun _ _ => norm_nonneg _) (fun l => habs (B l) (W l)) (fun _ => le_rfl)).1
  have hsum : HasSum row (contractionCovarianceProduct C h) := by
    rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines]
    exact jetWick_split_product_hasSum (fun l => image (B l) (W l))
      (fun l => C (B l) (W l)) (fun l => habs (B l) (W l)) (fun l => himage (B l) (W l))
  exact ⟨((E.summable_iff).2 hnorm).congr (fun u => congrArg norm (hRow u)),
    ((E.hasSum_iff).2 hsum).congr_fun (fun u => (hRow u).symm)⟩

end TiltedIsing.Impl.RG.Packet3

