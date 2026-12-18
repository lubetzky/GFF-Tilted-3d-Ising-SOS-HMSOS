-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Finite.Perm
import Mathlib.Tactic

/-! # Multinomial weights of the bare labels of ordered blocks -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

private def blockOwner {I : Type*} {r : ℕ} {d : I → ℕ}
    (e : Fin r ≃ Σ i, Fin (d i)) (j : Fin r) : I := (e j).1

private def blockFiber {I : Type*} {r : ℕ} {d : I → ℕ}
    (e : Fin r ≃ Σ i, Fin (d i)) (i : I) :
    {j // blockOwner e j = i} ≃ Fin (d i) :=
  (e.subtypeEquiv (fun _ => Iff.rfl)).trans (Equiv.sigmaSubtype i)

/-- Split a bijection with ordered slots into the block owner of each
bare label and the independent bijections of the labels inside blocks. -/
noncomputable def referenceUV_blockLabelEquiv {I : Type*} {r : ℕ} (d : I → ℕ) :
    (Fin r ≃ Σ i, Fin (d i)) ≃
      (Σ p : Fin r → I, ∀ i, {j // p j = i} ≃ Fin (d i)) := by
  classical
  let F (e : Fin r ≃ Σ i, Fin (d i)) :
      Σ p : Fin r → I, ∀ i, {j // p j = i} ≃ Fin (d i) := ⟨blockOwner e, blockFiber e⟩
  let G (z : Σ p : Fin r → I, ∀ i, {j // p j = i} ≃ Fin (d i)) :
      Fin r ≃ Σ i, Fin (d i) :=
    (Equiv.sigmaFiberEquiv z.1).symm.trans (Equiv.sigmaCongrRight z.2)
  refine ⟨F,G,?_,?_⟩
  · intro e
    apply Equiv.ext
    intro j
    change (⟨(e j).1, (blockFiber e ((e j).1)) ⟨j,rfl⟩⟩ : Σ i, Fin (d i)) = e j
    exact Sigma.eta _
  · rintro ⟨p,e⟩
    have hp : blockOwner (G ⟨p,e⟩) = p := by funext j; rfl
    refine Sigma.ext hp ?_
    change HEq (blockFiber (G ⟨p,e⟩)) e
    have heq : (fun i => blockFiber (G ⟨p,e⟩) i) = e := by
      funext i
      ext j
      rcases j with ⟨j,hj⟩
      change p j = i at hj
      subst i
      rfl
    exact heq.heq

private theorem card_blockFiberEquiv {I : Type*} [Fintype I] {r : ℕ}
    (d : I → ℕ) (p : Fin r → I) :
    Nat.card (∀ i, {j // p j = i} ≃ Fin (d i)) =
      if ∀ i, Nat.card {j // p j = i} = d i then ∏ i, (d i).factorial else 0 := by
  classical
  split_ifs with h
  · rw [Nat.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    let e : {j // p j = i} ≃ Fin (d i) :=
      Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using h i)
    rw [Nat.card_congr (Equiv.equivCongr e (Equiv.refl (Fin (d i)))), Nat.card_perm]
    simp
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    haveI : IsEmpty (∀ i, {j // p j = i} ≃ Fin (d i)) :=
      ⟨fun e => hi (by simpa using Nat.card_congr (e i))⟩
    exact Nat.card_of_isEmpty

/-- The product of the block factorials cancels the number of label
allocations against the full bare factorial. The same count applies
separately to coupling labels and to source labels. -/
theorem referenceUV_blockLabelCount {I : Type*} [Fintype I] {r : ℕ} (d : I → ℕ)
    (hd : ∑ i, d i = r) :
    Nat.card {p : Fin r → I // ∀ i, Nat.card {j // p j = i} = d i} *
      (∏ i, (d i).factorial) = r.factorial := by
  classical
  have hs : Fintype.card (Σ i, Fin (d i)) = Fintype.card (Fin r) := by
    simpa [Fintype.card_sigma] using hd
  let e : (Σ i, Fin (d i)) ≃ Fin r := Fintype.equivOfCardEq hs
  have h := (Nat.card_congr (referenceUV_blockLabelEquiv (r := r) d)).symm
  rw [Nat.card_sigma, Nat.card_congr (Equiv.equivCongr (Equiv.refl (Fin r)) e),
    Nat.card_perm] at h
  simp_rw [card_blockFiberEquiv] at h
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa using h

end TiltedIsing.Impl.RG
