-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareFastOrder
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Tactic

/-! # Retained embeddings of the physical bare contour -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

/-- Complete the prescribed retained embedding by one enumeration of its fast complement. -/
@[expose] noncomputable def bareRetainedLift {f n : ℕ}
    (e : Fin n ↪ Fin (f + n)) : Equiv.Perm (Fin (f + n)) := by
  classical
  let A := Equiv.ofInjective e e.injective
  have h : Fintype.card (↥(Set.range e)ᶜ : Type) = f := by
    rw [Fintype.card_compl_set, Fintype.card_fin, ← Fintype.card_congr A, Fintype.card_fin]
    omega
  let B := (Fintype.equivFinOfCardEq h).symm
  exact finSumFinEquiv.symm.trans
    (((Equiv.sumCongr B A).trans (Equiv.sumComm _ _)).trans (Equiv.sumCompl (· ∈ Set.range e)))

private theorem bareRetainedLift_external {f n : ℕ}
    (e : Fin n ↪ Fin (f + n)) (i : Fin n) : bareRetainedLift e (Fin.natAdd f i) = e i := by
  unfold bareRetainedLift
  simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr]
  rfl

/-- Extend a fast permutation by fixing each retained slot. -/
@[expose] def extendBareFastOrder {f n : ℕ}
    (u : Equiv.Perm (Fin f)) : Equiv.Perm (Fin (f + n)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr u (Equiv.refl (Fin n)))

private theorem extendBareFastOrder_external {f n : ℕ}
    (u : Equiv.Perm (Fin f)) (i : Fin n) : (extendBareFastOrder (n := n) u) (Fin.natAdd f i) =
      Fin.natAdd f i := by
  simp [extendBareFastOrder, Equiv.permCongr_apply]

private theorem extendBareFastOrder_fast {f n : ℕ}
    (u : Equiv.Perm (Fin f)) (i : Fin f) : extendBareFastOrder (n := n) u (Fin.castAdd n i) =
      Fin.castAdd n (u i) := by
  simp [extendBareFastOrder, Equiv.permCongr_apply]

private theorem extendBareFastOrder_sign {f n : ℕ}
    (u : Equiv.Perm (Fin f)) : Equiv.Perm.sign (extendBareFastOrder (n := n) u) =
      Equiv.Perm.sign u := by
  rw [extendBareFastOrder, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  simp

private def bareRetainedOrderMap {f n : ℕ}
    (L : (Fin n ↪ Fin (f + n)) → Equiv.Perm (Fin (f + n)))
    (p : (Fin n ↪ Fin (f + n)) × Equiv.Perm (Fin f)) : Equiv.Perm (Fin (f + n)) :=
  L p.1 * extendBareFastOrder p.2

private theorem bareRetainedOrderMap_external {f n : ℕ}
    (L : (Fin n ↪ Fin (f + n)) → Equiv.Perm (Fin (f + n)))
    (hL : ∀ e i, L e (Fin.natAdd f i) = e i)
    (p : (Fin n ↪ Fin (f + n)) × Equiv.Perm (Fin f)) (i : Fin n) :
    bareRetainedOrderMap L p (Fin.natAdd f i) = p.1 i := by
  rw [bareRetainedOrderMap, Equiv.Perm.mul_apply, extendBareFastOrder_external, hL]

private theorem bareRetainedOrderMap_bijective {f n : ℕ}
    (L : (Fin n ↪ Fin (f + n)) → Equiv.Perm (Fin (f + n)))
    (hL : ∀ e i, L e (Fin.natAdd f i) = e i) :
    Function.Bijective (bareRetainedOrderMap L) := by
  constructor
  · rintro ⟨e, u⟩ ⟨e', u'⟩ he
    have h : e = e' := Function.Embedding.ext fun i => by
      simpa only [bareRetainedOrderMap_external L hL] using congrArg (fun p => p (Fin.natAdd f i)) he
    subst e'
    refine Prod.ext ?_ ?_
    · rfl
    apply Equiv.ext
    intro i
    have hfast := congrArg (fun σ : Equiv.Perm (Fin (f + n)) => σ (Fin.castAdd n i)) he
    simp only [bareRetainedOrderMap, Equiv.Perm.mul_apply, extendBareFastOrder_fast] at hfast
    exact Fin.ext (congrArg (fun j : Fin (f + n) => j.val) ((L e).injective hfast))
  · intro σ
    let e : Fin n ↪ Fin (f + n) := (Fin.natAddEmb f).trans σ.toEmbedding
    let v := (L e)⁻¹ * σ
    have hv (i : Fin n) : v (Fin.natAdd f i) = Fin.natAdd f i := by
      change (L e).symm (e i) = _
      rw [← hL e i, Equiv.symm_apply_apply]
    let w := (finSumFinEquiv : Fin f ⊕ Fin n ≃ Fin (f + n)).symm.permCongr v
    have hw (i : Fin n) : w (.inr i) = .inr i := by
      simp only [w, Equiv.permCongr_apply, Equiv.symm_symm, finSumFinEquiv_apply_right, hv,
        finSumFinEquiv_symm_apply_natAdd]
    have hTo : Set.MapsTo w (Set.range Sum.inr) (Set.range Sum.inr) := by
      rintro _ ⟨i, rfl⟩
      exact ⟨i, (hw i).symm⟩
    obtain ⟨⟨r, s⟩, h⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
      ((Equiv.Perm.perm_mapsTo_inl_iff_mapsTo_inr w).mpr hTo)
    change Equiv.sumCongr r s = w at h
    have hId : s = Equiv.refl (Fin n) := by
      apply Equiv.ext
      intro i
      apply Sum.inr_injective (α := Fin f)
      change (Equiv.sumCongr r s) (.inr i) = .inr i
      rw [h, hw]
    rw [hId] at h
    refine ⟨⟨e, r⟩, ?_⟩
    have hExt : extendBareFastOrder (n := n) r = v := by
      rw [extendBareFastOrder, h]
      apply Equiv.ext
      intro k
      simp [w, Equiv.permCongr_apply]
    change L e * extendBareFastOrder r = σ
    rw [hExt]
    simp [v, ← mul_assoc]

/-- The full contour permutations partition into their ordered retained
embedding and the order of its fast complement. The one reference order
for each embedding appears with its full contour sign. -/
theorem printedPreparedBare_sum_by_retainedEmbedding_of_lift {f n : ℕ}
    (L : (Fin n ↪ Fin (f + n)) → Equiv.Perm (Fin (f + n)))
    (hL : ∀ e i, L e (Fin.natAdd f i) = e i)
    (F : Equiv.Perm (Fin (f + n)) → ℂ) :
    (∑ σ, (Equiv.Perm.sign σ : ℂ) * F σ) =
      ∑ e : Fin n ↪ Fin (f + n), (Equiv.Perm.sign (L e) : ℂ) *
        ∑ u : Equiv.Perm (Fin f), (Equiv.Perm.sign u : ℂ) *
          F (L e * extendBareFastOrder u) := by
  classical
  let E := Equiv.ofBijective (bareRetainedOrderMap L) (bareRetainedOrderMap_bijective L hL)
  let G (σ : Equiv.Perm (Fin (f + n))) := (Equiv.Perm.sign σ : ℂ) * F σ
  have hSum : (∑ p, G (bareRetainedOrderMap L p)) = ∑ σ, G σ := E.sum_comp G
  change (∑ σ, G σ) = _
  rw [← hSum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  change (Equiv.Perm.sign (L e * extendBareFastOrder u) : ℂ) * _ = _
  rw [Equiv.Perm.sign_mul, extendBareFastOrder_sign, Units.val_mul, Int.cast_mul, mul_assoc]
  rfl

/-- The full contour permutations partition into their ordered retained
embedding and the order of its fast complement. The one reference order
for each embedding appears with its full contour sign. -/
theorem printedPreparedBare_sum_by_retainedEmbedding {f n : ℕ}
    (F : Equiv.Perm (Fin (f + n)) → ℂ) :
    (∑ σ, (Equiv.Perm.sign σ : ℂ) * F σ) =
      ∑ e : Fin n ↪ Fin (f + n), (Equiv.Perm.sign (bareRetainedLift e) : ℂ) *
        ∑ u : Equiv.Perm (Fin f), (Equiv.Perm.sign u : ℂ) *
          F (bareRetainedLift e * extendBareFastOrder u) :=
  printedPreparedBare_sum_by_retainedEmbedding_of_lift bareRetainedLift bareRetainedLift_external F

end TiltedIsing.Impl.Reference.GMT17Printed
