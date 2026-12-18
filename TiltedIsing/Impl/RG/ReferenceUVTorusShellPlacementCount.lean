-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementSupport
import Mathlib.Data.Finite.Perm
public import Mathlib.Data.ENNReal.Basic
import Mathlib.Tactic

/-! # Exact multiplicity of the outgoing labels of a shell placement -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- A retained occurrence set and a bijection from the outgoing slots
specify exactly one placement. This accounts for the outgoing
exterior factorial in the finite shell coefficient. -/
noncomputable def referenceUV_fixedPlacementEquiv {r t : ℕ} {f : Fin r → ℕ}
    (s : ∀ i, Finset (Fin (f i))) :
    {k : (∀ i, Fin (f i) → Option (Fin t)) //
      referenceUV_hasUniquePlacementLabels k ∧ referenceUV_placedSlots k = s} ≃
      (Fin t ≃ Σ i, ↥(s i)) := by
  classical
  let A := {k : (∀ i, Fin (f i) → Option (Fin t)) //
      referenceUV_hasUniquePlacementLabels k ∧ referenceUV_placedSlots k = s}
  let E := Fin t ≃ Σ i, ↥(s i)
  let makePlacement (e : E) (i : Fin r) (j : Fin (f i)) : Option (Fin t) :=
    if h : j ∈ s i then some (e.symm ⟨i,⟨j,h⟩⟩) else none
  have hs (e : E) : referenceUV_placedSlots (makePlacement e) = s := by
    funext i
    ext j
    by_cases hj : j ∈ s i <;> simp [referenceUV_placedSlots, makePlacement, hj]
  have hu (e : E) : referenceUV_hasUniquePlacementLabels (makePlacement e) := by
    intro a
    have he : Finset.univ.filter (fun p : Σ i, Fin (f i) => makePlacement e p.1 p.2 = some a) =
        {⟨(e a).1,(e a).2.val⟩} := by
      ext p
      rcases p with ⟨i,j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hj : j ∈ s i
      · simp only [makePlacement, dif_pos hj, Option.some.injEq]
        rw [Equiv.symm_apply_eq]
        let forget (x : Σ i, ↥(s i)) : Σ i, Fin (f i) := ⟨x.1,x.2.val⟩
        have hi : Function.Injective forget := by
          rintro ⟨i,x⟩ ⟨j,y⟩ h
          have hij : i = j := congrArg Sigma.fst h
          subst j
          exact congrArg (Sigma.mk i) (Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
        exact hi.eq_iff.symm
      · simp only [makePlacement, dif_neg hj, reduceCtorEq, false_iff]
        intro h
        generalize hEa : e a = z at h
        rcases z with ⟨v,k⟩
        have hi : i = v := congrArg Sigma.fst h
        subst v
        have hk : j = k.val := eq_of_heq (Sigma.mk.inj_iff.mp h).2
        exact hj (hk ▸ k.property)
    rw [he, Finset.card_singleton]
  let F (e : E) : A := ⟨makePlacement e,hu e,hs e⟩
  refine (Equiv.ofBijective F ⟨?_,?_⟩).symm
  · intro e e' h
    have hfrom : makePlacement e = makePlacement e' := congrArg Subtype.val h
    suffices hEq : e.symm = e'.symm by
      simpa only [Equiv.symm_symm] using congrArg Equiv.symm hEq
    apply Equiv.ext
    intro z
    exact Option.some.inj (by
      have heq := congrFun (congrFun hfrom z.1) z.2.val
      simpa only [makePlacement, dif_pos z.2.property] using heq)
  · intro k
    let e := referenceUV_placedSlotEquiv k.val k.property.1
    let j : (Σ i, ↥(referenceUV_placedSlots k.val i)) ≃ Σ i, ↥(s i) :=
      Equiv.sigmaCongrRight (fun i => (Equiv.refl (Fin (f i))).subtypeEquiv (fun l => by
        change l ∈ referenceUV_placedSlots k.val i ↔ l ∈ s i
        rw [k.property.2]))
    refine ⟨e.trans j, Subtype.ext ?_⟩
    funext i l
    have he : ∀ z, k.val z.1 z.2.val = some (e.symm z) := by
      intro z
      have hz := referenceUV_placedSlotEquiv_apply k.val k.property.1 (e.symm z)
      change k.val (e (e.symm z)).1 (e (e.symm z)).2.val = some (e.symm z) at hz
      rwa [e.apply_symm_apply] at hz
    change makePlacement (e.trans j) i l = k.val i l
    unfold makePlacement
    split_ifs with h
    · have hv : l ∈ referenceUV_placedSlots k.val i := by rw [k.property.2]; exact h
      have hj : j.symm ⟨i,⟨l,h⟩⟩ = ⟨i,⟨l,hv⟩⟩ := by
        rfl
      change some (e.symm (j.symm ⟨i,⟨l,h⟩⟩)) = k.val i l
      rw [hj]
      exact (he ⟨i,⟨l,hv⟩⟩).symm
    · cases hl : k.val i l with
      | none => rfl
      | some a =>
        exact (h (by
          rw [← k.property.2]
          simp [referenceUV_placedSlots, hl])).elim

/-- At the prescribed retained degree there are exactly t factorial
assignments of the outgoing slot labels. -/
theorem referenceUV_fixedPlacement_card {r t : ℕ} {f : Fin r → ℕ}
    (s : ∀ i, Finset (Fin (f i))) (ht : ∑ i, (s i).card = t) :
    Nat.card {k : (∀ i, Fin (f i) → Option (Fin t)) //
      referenceUV_hasUniquePlacementLabels k ∧ referenceUV_placedSlots k = s} = t.factorial := by
  classical
  have hs : Fintype.card (Σ i, ↥(s i)) = Fintype.card (Fin t) := by
    simpa [Fintype.card_sigma] using ht
  let e : (Σ i, ↥(s i)) ≃ Fin t := Fintype.equivOfCardEq hs
  rw [Nat.card_congr (referenceUV_fixedPlacementEquiv s),
    Nat.card_congr (Equiv.equivCongr (Equiv.refl (Fin t)) e), Nat.card_perm]
  simp

/-- A valid placement retains exactly as many slots as there are
outgoing labels, counted across its independent incoming blocks. -/
theorem referenceUV_placedSlots_sum_card {r t : ℕ} {f : Fin r → ℕ}
    (κ : ∀ i, Fin (f i) → Option (Fin t)) (hκ : referenceUV_hasUniquePlacementLabels κ) :
    (∑ i, (referenceUV_placedSlots κ i).card) = t := by
  have h := Fintype.card_congr (referenceUV_placedSlotEquiv κ hκ)
  simpa [Fintype.card_sigma] using h.symm

/-- After summing over the outgoing labels, a majorant depending only
on the retained sets pays the exact exterior factorial. -/
theorem referenceUV_sum_placements_eq_factorial {r t : ℕ} {f : Fin r → ℕ}
    (F : (∀ i, Finset (Fin (f i))) → ℝ≥0∞) :
    letI : DecidablePred (fun κ : ∀ i, Fin (f i) → Option (Fin t) =>
      referenceUV_hasUniquePlacementLabels κ) := Classical.decPred _
    (∑ κ : {κ : (∀ i, Fin (f i) → Option (Fin t)) // referenceUV_hasUniquePlacementLabels κ},
      F (referenceUV_placedSlots κ.val)) =
      (t.factorial : ℝ≥0∞) *
        ∑ s ∈ (Finset.univ : Finset (∀ i, Finset (Fin (f i)))).filter
          (fun s => (∑ i, (s i).card) = t), F s := by
  classical
  let A := {κ : (∀ i, Fin (f i) → Option (Fin t)) // referenceUV_hasUniquePlacementLabels κ}
  let B := (Finset.univ : Finset (∀ i, Finset (Fin (f i)))).filter (fun s => (∑ i, (s i).card) = t)
  let P (κ : A) := referenceUV_placedSlots κ.val
  have hmem (κ : A) (_ : κ ∈ (Finset.univ : Finset A)) : P κ ∈ B :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, referenceUV_placedSlots_sum_card κ.val κ.property⟩
  change (∑ κ : A, (F ∘ P) κ) = (t.factorial : ℝ≥0∞) * ∑ s ∈ B, F s
  rw [← Finset.sum_fiberwise_of_maps_to hmem (F ∘ P), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have ht : (∑ i, (s i).card) = t := (Finset.mem_filter.mp hs).2
  let e : {κ : A // P κ = s} ≃
      {κ : (∀ i, Fin (f i) → Option (Fin t)) //
        referenceUV_hasUniquePlacementLabels κ ∧ referenceUV_placedSlots κ = s} :=
    ⟨fun κ => ⟨κ.val.val,κ.val.property,κ.property⟩, fun κ => ⟨⟨κ.val,κ.property.1⟩,κ.property.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have hc : ((Finset.univ : Finset A).filter (fun κ => P κ = s)).card = t.factorial := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e]
    exact referenceUV_fixedPlacement_card s ht
  have he : ∀ κ ∈ (Finset.univ : Finset A).filter (fun κ => P κ = s),
      (F ∘ P) κ = F s := fun κ hk => congrArg F (Finset.mem_filter.mp hk).2
  rw [Finset.sum_congr rfl he, Finset.sum_const, hc, nsmul_eq_mul]

end TiltedIsing.Impl.RG
