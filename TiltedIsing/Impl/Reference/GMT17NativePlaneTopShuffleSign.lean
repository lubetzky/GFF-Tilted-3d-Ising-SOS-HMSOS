-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopChargedSelection
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopChargedSelection
import TiltedIsing.Impl.RG.TruncatedExpectationOccurrenceAssembly
import Mathlib.Data.List.NodupEquivFin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

/-! # The external shuffle sign as a permutation signature

The relative list order determines a permutation of the original
occurrences. Identifying the inversion count with its signature lets
the shuffle sign compose with separate reorderings of bare words
and of the two output lists.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem finPermutation_sign_eq_inversions {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) =
      (-1 : ℂ) ^ ((Equiv.Perm.finPairsLT n).filter (fun p => σ p.1 < σ p.2)).card := by
  have hsign (S : Multiset (Fin n)) (hS : ∀ x, x ∈ S) :
      Equiv.Perm.signAux3 σ hS = Equiv.Perm.signAux σ := by
    induction S using Quotient.inductionOn with
    | _ l =>
      change Equiv.Perm.signAux2 l σ = _
      simpa using (Equiv.Perm.signAux_eq_signAux2 l σ (Equiv.refl (Fin n))
        (fun x _ => hS x)).symm
  have he : Equiv.Perm.sign σ = Equiv.Perm.signAux σ := by
    unfold Equiv.Perm.sign
    exact hsign Finset.univ.val (fun x => Finset.mem_univ x)
  rw [he, Equiv.Perm.signAux]
  have hle (x : Σ _ : Fin n, Fin n) (hx : x ∈ Equiv.Perm.finPairsLT n) :
      σ x.1 ≤ σ x.2 ↔ σ x.1 < σ x.2 := by
    have hne : σ x.1 ≠ σ x.2 := fun h =>
      (ne_of_lt (Equiv.Perm.mem_finPairsLT.mp hx)) (σ.injective h).symm
    exact ⟨fun hh => lt_of_le_of_ne hh hne, le_of_lt⟩
  rw [Finset.prod_congr rfl (fun x hx => if_congr (hle x hx) rfl rfl)]
  simp only [Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
  push_cast
  norm_num

/-- The signed exchange putting the specified retained occurrences
first, followed by the fast occurrences in their original order. -/
theorem planeExternalSign_eq_signature {s m : ℕ} (D : PlaneWickDatum s m) :
    let l := planeSlots D.degree
    let k := List.ofFn (fun i => D.external i) ++ planeInternalSlots D
    let h := planeSlots_perm_selected D
    let e := List.Nodup.getEquivOfForallMemList l (planeSlots_nodup D.degree) (fun _ => planeSlots_mem _)
    let f := List.Nodup.getEquivOfForallMemList k (h.nodup_iff.mp (planeSlots_nodup D.degree))
      (fun i => h.mem_iff.mp (planeSlots_mem i))
    planeExternalSign D =
      ((Equiv.Perm.sign ((e.trans f.symm).trans (finCongr h.length_eq.symm)) : ℤ) : ℂ) := by
  intro l k h e f
  let σ : Equiv.Perm (Fin l.length) := (e.trans f.symm).trans (finCongr h.length_eq.symm)
  rw [finPermutation_sign_eq_inversions]
  let E : (Σ _ : Fin l.length, Fin l.length) ≃ (PlaneSlot D.degree × PlaneSlot D.degree) :=
    (Equiv.sigmaEquivProd _ _).trans ((Equiv.prodComm _ _).trans (e.prodCongr e))
  let S := (Equiv.Perm.finPairsLT l.length).filter (fun p => σ p.1 < σ p.2)
  have hE (p : Σ _ : Fin l.length, Fin l.length) :
      E p ∈ (Finset.univ.filter fun q : PlaneSlot D.degree × PlaneSlot D.degree =>
        l.idxOf q.1 < l.idxOf q.2 ∧ k.idxOf q.2 < k.idxOf q.1) ↔ p ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mem_finPairsLT]
    change l.idxOf (e p.2) < l.idxOf (e p.1) ∧ k.idxOf (e p.1) < k.idxOf (e p.2) ↔
      p.2 < p.1 ∧ σ p.1 < σ p.2
    have hl (i : Fin l.length) : l.idxOf (e i) = i := by
      change l.idxOf (l.get i) = i
      exact (planeSlots_nodup D.degree).idxOf_getElem i.val i.isLt
    have hk (i : Fin l.length) : k.idxOf (e i) = σ i := rfl
    rw [hl, hl, hk, hk]
    rfl
  have heq : (Finset.univ.filter fun q : PlaneSlot D.degree × PlaneSlot D.degree =>
        l.idxOf q.1 < l.idxOf q.2 ∧ k.idxOf q.2 < k.idxOf q.1) = S.map E.toEmbedding := by
    ext q
    obtain ⟨p, rfl⟩ := E.surjective q
    simpa using hE p
  exact congrArg (fun n : ℕ => (-1 : ℂ) ^ n)
    ((congrArg Finset.card heq).trans (Finset.card_map E.toEmbedding))

/-- Keep the actual signed shuffle when extracting the fast word. -/
theorem planeSlots_exteriorWord_selected_signed {s m : ℕ} (D : PlaneWickDatum s m)
    {M : Type*} [AddCommGroup M] [Module ℂ M] (v : PlaneSlot D.degree → M) :
    exteriorWord ((planeSlots D.degree).map v) =
      planeExternalSign D • (exteriorWord ((List.ofFn (fun i => D.external i)).map v) *
        exteriorWord ((planeInternalSlots D).map v)) := by
  let l := planeSlots D.degree
  let k := List.ofFn (fun i => D.external i) ++ planeInternalSlots D
  let h := planeSlots_perm_selected D
  let e := List.Nodup.getEquivOfForallMemList l (planeSlots_nodup D.degree) (fun _ => planeSlots_mem _)
  let f := List.Nodup.getEquivOfForallMemList k (h.nodup_iff.mp (planeSlots_nodup D.degree))
    (fun i => h.mem_iff.mp (planeSlots_mem i))
  let σ : Equiv.Perm (Fin l.length) := (e.trans f.symm).trans (finCongr h.length_eq.symm)
  have hin : List.ofFn (v ∘ e) = l.map v := by
    rw [← List.map_ofFn]
    exact congrArg (List.map v) (List.ofFn_get l)
  have hout : List.ofFn ((v ∘ e) ∘ σ.symm) = k.map v := by
    have he (i : Fin l.length) : e (σ.symm i) = f (Fin.cast h.length_eq i) := by
      change e (e.symm (f (Fin.cast h.length_eq i))) = _
      exact e.apply_symm_apply _
    change List.ofFn (fun i => v (e (σ.symm i))) = _
    simp_rw [he]
    rw [← List.ofFn_congr h.length_eq.symm (fun i => v (f i))]
    change List.ofFn (v ∘ k.get) = _
    rw [← List.map_ofFn]
    exact congrArg (List.map v) (List.ofFn_get k)
  have hperm := (ExteriorAlgebra.ιMulti ℂ l.length).map_perm (v ∘ e) σ.symm
  rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply] at hperm
  change (List.ofFn (ExteriorAlgebra.ι ℂ ∘ ((v ∘ e) ∘ σ.symm))).prod =
    (Equiv.Perm.sign σ.symm) • (List.ofFn (ExteriorAlgebra.ι ℂ ∘ (v ∘ e))).prod at hperm
  have hwout : (List.ofFn (ExteriorAlgebra.ι ℂ ∘ ((v ∘ e) ∘ σ.symm))).prod =
      exteriorWord (k.map v) := by
    rw [← List.map_ofFn, hout]
    rfl
  have hwin : (List.ofFn (ExteriorAlgebra.ι ℂ ∘ (v ∘ e))).prod =
      exteriorWord (l.map v) := by
    rw [← List.map_ofFn, hin]
    rfl
  rw [hwout, hwin, Equiv.Perm.sign_symm] at hperm
  have hs : planeExternalSign D = ((Equiv.Perm.sign σ : ℤ) : ℂ) :=
    planeExternalSign_eq_signature D
  have hsq : planeExternalSign D * planeExternalSign D = 1 := by
    rw [hs]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [hσ]
  have hword : exteriorWord (k.map v) = planeExternalSign D • exteriorWord (l.map v) := by
    rw [hs]
    simpa only [Units.smul_def, Int.cast_smul_eq_zsmul] using hperm
  change exteriorWord (l.map v) = planeExternalSign D •
    (exteriorWord ((List.ofFn (fun i => D.external i)).map v) * exteriorWord ((planeInternalSlots D).map v))
  rw [show exteriorWord ((List.ofFn (fun i => D.external i)).map v) *
    exteriorWord ((planeInternalSlots D).map v) = exteriorWord (k.map v) by
      simp only [k, List.map_append, exteriorWord, List.prod_append], hword, smul_smul, hsq, one_smul]

/-- The selected charged cumulant has exactly the signed coefficient
used in the rooted raw datum. The same shuffle multiplies every
partition mask. -/
theorem planeConnectedPfaffian_eq_signedSelectedCumulant {s m N d : ℕ}
    (D : PlaneWickDatum (s + 1) m) (w : Fin (2 * (m + 1)) → Leg)
    (index : PlaneSlot D.degree ≃ Fin N) (e : Fin (2 * (m + 1)) → GeneratorSpace d)
    (C : Leg → Leg → ℂ) (hskew : ∀ a b, C a b = -C b a) :
    gaussianCovarianceJointCumulant (planeSelectionCovariance D w index C)
        (fun i : Fin (s + 1) => ExteriorAlgebra.ιMulti ℂ (2 * (D.degree i + 1))
          (fun j => planeSelectionVector D index e ⟨i, j⟩)) =
      (planeExternalSign D * planeConnectedPfaffian C D w) • exteriorWord (List.ofFn e) := by
  let v := planeSelectionVector D index e
  have hs (i : Fin (s + 1)) :
      ExteriorAlgebra.ιMulti ℂ (2 * (D.degree i + 1)) (fun j => v ⟨i, j⟩) ∈
        Submodule.span ℂ (gaussianExternalWordsOn {a : Fin N | (index.symm a).1 = i}) := by
    apply gaussianExternalWordsOn_monomial
    intro j
    exact planeSelectionVector_support D index e ⟨i, j⟩
  rw [gaussianCovarianceJointCumulant_eq_replica_of_supported
    (planeSelectionCovariance D w index C) (fun a => (index.symm a).1)
    (fun i => 2 * (D.degree i + 1)) (fun i j => v ⟨i, j⟩)
    (fun i => even_two_mul _) hs, planeSelection_inputWord D index e,
    planeSlots_exteriorWord_selected_signed D v]
  have hf (i : PlaneSlot D.degree) (hi : i ∈ planeInternalSlots D) : (v i).2 = 0 := by
    dsimp only [v]
    rw [planeSelectionVector, dite_eq_right ((planeInternalSlots_mem D i).mp hi)]
  have hl (i : PlaneSlot D.degree) (hi : i ∈ List.ofFn (fun j => D.external j)) :
      (v i).1 = 0 := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
    simp only [v, planeSelectionVector_external]
  have hext : (List.ofFn (fun j => D.external j)).map (fun i => (v i).2) =
      List.ofFn e := by
    rw [List.map_ofFn]
    apply List.ofFn_inj.mpr
    funext j
    simp only [Function.comp_apply, v, planeSelectionVector_external]
  simp_rw [map_smul, planeTop_selected_maskedMoment _ _ _ _ _ hf hl
    (planeSelectionPairing_masked D w index e C hskew _), hext, smul_smul]
  rw [planeConnectedPfaffian_eq_replica_sum, Finset.mul_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl (fun P _ => by congr 1; ring)

end TiltedIsing.Impl.Reference.GMT17Native
