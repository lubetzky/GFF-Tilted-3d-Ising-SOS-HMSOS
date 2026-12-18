-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCoordinates
import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum

/-! # Complete occurrence fibres for the winding mass -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- Every absolute occurrence table can be summed using one relative
word and one anchor per child. In these coordinates relative words
keep their individual labels and the original complete-slot order. -/
@[expose] noncomputable def hmsosSampledShell_absoluteOccurrenceEquiv
    {V : ℕ} {n : ℕ} {L X : Type*} [AddCommGroup X]
    (a : GaussianOccurrenceFamily (Fin V) n)
    (pivot : (i : Fin V) → Fin (a.words i).length) :
    (Fin n → L × X) ≃
      (((i : Fin V) → {z : Fin (a.words i).length → L × X // (z (pivot i)).2 = 0}) ×
        (Fin V → X)) where
  toFun z :=
    (fun i => ⟨fun j => ((z ((a.words i).get j)).1,
      (z ((a.words i).get j)).2 - (z ((a.words i).get (pivot i))).2), sub_self _⟩,
      fun i => (z ((a.words i).get (pivot i))).2)
  invFun p := (jetKernelOneStepWordEquiv a (L × X)).symm
    (fun i j => ((p.1 i).val j |>.1, ((p.1 i).val j).2 + p.2 i))
  left_inv z := by
    apply (jetKernelOneStepWordEquiv a (L × X)).injective
    rw [Equiv.apply_symm_apply]
    funext i j
    exact Prod.ext rfl (sub_add_cancel _ _)
  right_inv p := by
    let z (i : Fin V) (j : Fin (a.words i).length) : L × X :=
      (((p.1 i).val j).1, ((p.1 i).val j).2 + p.2 i)
    have h (i : Fin V) (j : Fin (a.words i).length) :
        ((jetKernelOneStepWordEquiv a (L × X)).symm z) ((a.words i).get j) = z i j := by
      change (jetKernelOneStepWordEquiv a (L × X))
        ((jetKernelOneStepWordEquiv a (L × X)).symm z) i j = z i j
      rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · funext i
      apply Subtype.ext
      funext j
      change
        (((jetKernelOneStepWordEquiv a (L × X)).symm z ((a.words i).get j)).1,
         ((jetKernelOneStepWordEquiv a (L × X)).symm z ((a.words i).get j)).2 -
           ((jetKernelOneStepWordEquiv a (L × X)).symm z ((a.words i).get (pivot i))).2) = (p.1 i).val j
      rw [h, h]
      dsimp only [z]
      rw [(p.1 i).property, zero_add, add_sub_cancel_right]
    · funext i
      change ((jetKernelOneStepWordEquiv a (L × X)).symm z ((a.words i).get (pivot i))).2 = _
      rw [h]
      dsimp only [z]
      rw [(p.1 i).property, zero_add]

/-- The relative word and the anchor used for a slot belong to its
original child. This equation also records the unchanged leg label. -/
theorem hmsosSampledShell_absoluteOccurrenceEquiv_symm_apply
    {V n : ℕ} {L X : Type*} [AddCommGroup X]
    (a : GaussianOccurrenceFamily (Fin V) n)
    (pivot : (i : Fin V) → Fin (a.words i).length)
    (z : (i : Fin V) → {y : Fin (a.words i).length → L × X // (y (pivot i)).2 = 0})
    (x : Fin V → X) (j : Fin n) :
    (hmsosSampledShell_absoluteOccurrenceEquiv a pivot).symm (z, x) j =
      (((z (a.owner j)).val (a.wordSlot j)).1,
        ((z (a.owner j)).val (a.wordSlot j)).2 + x (a.owner j)) := by
  let w (i : Fin V) (u : Fin (a.words i).length) :=
    (((z i).val u).1, ((z i).val u).2 + x i)
  have h := congrFun (congrFun ((jetKernelOneStepWordEquiv a (L × X)).apply_symm_apply w)
    (a.owner j)) (a.wordSlot j)
  change (jetKernelOneStepWordEquiv a (L × X)).symm w
    ((a.words (a.owner j)).get (a.wordSlot j)) = w (a.owner j) (a.wordSlot j) at h
  rw [a.get_wordSlot] at h
  exact h

/-- A bound on each relative-word fibre can be summed on the original
occurrence index. The optional additional index can carry the nonprincipal
periods. The anchor bound can already incorporate the full mass of each
marked child over its absolute anchor coordinate. -/
theorem hmsosSampledShell_windingOccurrenceMass_le_of_anchorFibre
    {V n : ℕ} {L X J : Type*} [AddCommGroup X]
    (a : GaussianOccurrenceFamily (Fin V) n)
    (pivot : (i : Fin V) → Fin (a.words i).length)
    (M : (i : Fin V) → {z : Fin (a.words i).length → L × X // (z (pivot i)).2 = 0} → ℝ)
    (hM : ∀ i z, 0 ≤ M i z) (hS : ∀ i, Summable (M i))
    {C : ℝ} (hC : 0 ≤ C)
    (row : ((Fin n → L × X) × J) → ℝ) (hrow : ∀ u, 0 ≤ row u) :
    let R := (i : Fin V) → {z : Fin (a.words i).length → L × X // (z (pivot i)).2 = 0}
    let e := hmsosSampledShell_absoluteOccurrenceEquiv (L := L) (X := X) a pivot
    let F (z : R) (u : (Fin V → X) × J) := row (e.symm (z, u.1), u.2)
    (∀ z, Summable (F z) ∧ (∑' u, F z u) ≤ C * ∏ i, M i (z i)) →
    Summable row ∧ (∑' u, row u) ≤ C * ∏ i, ∑' z, M i z := by
  intro R e F hF
  let eqv : (R × ((Fin V → X) × J)) ≃ ((Fin n → L × X) × J) :=
    (Equiv.prodAssoc R (Fin V → X) J).symm.trans (e.symm.prodCongr (Equiv.refl J))
  let g (z : R) := ∑' u, F z u
  have hProd := jetKernelOneStep_fintype_product_rows M (fun i => ∑' z, M i z)
    hM hS (fun _ => le_rfl)
  have hg : Summable g := (hProd.1.mul_left C).of_nonneg_of_le
    (fun z => tsum_nonneg fun u => hrow _) (fun z => (hF z).2)
  have hSum : Summable (row ∘ eqv) :=
    (summable_prod_of_nonneg (fun _ => hrow _)).2 ⟨fun z => (hF z).1, hg⟩
  refine ⟨eqv.summable_iff.mp hSum, ?_⟩
  calc
    (∑' u, row u) = ∑' p, row (eqv p) := (eqv.tsum_eq row).symm
    _ = ∑' z, g z := hSum.tsum_prod
    _ ≤ ∑' z : R, C * ∏ i, M i (z i) := hg.tsum_le_tsum (fun z => (hF z).2) (hProd.1.mul_left C)
    _ = C * ∑' z : R, ∏ i, M i (z i) := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hProd.2 hC

end TiltedIsing.Impl.Transfer

end
