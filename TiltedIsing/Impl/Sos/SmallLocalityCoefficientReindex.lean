-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.MixedEnvelopesGasSum

/-! # Reindexing the full enlarged coefficient on its actual atoms

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Embedded relabellings preserve independence, the enlarged
overlap graph and the exact union test. Restriction to a candidate predicate
loses no summands when that predicate follows from the union test.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
variable {α κ δ : Type*} [DecidableEq α] [DecidableEq κ] [DecidableEq δ]

/-- The union of selected patterns commutes with an embedded atom relabelling. -/
theorem mixedFamilyPattern_map (f : α ↪ κ) (Q : α → Finset δ) (R : κ → Finset δ)
    (hQ : ∀ a, R (f a) = Q a) (B : Finset α) :
    mixedFamilyPattern R (B.map f) = mixedFamilyPattern Q B := by
  ext x
  simp only [mixedFamilyPattern, Finset.mem_biUnion, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩
    exact ⟨a, ha, (hQ a) ▸ hx⟩
  · rintro ⟨a, ha, hx⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, (hQ a).symm ▸ hx⟩

/-- The actual selected-pattern overlap graphs are isomorphic under an embedding. -/
def summandMapGraphIso (f : α ↪ κ) (Q : α → Finset δ) (R : κ → Finset δ)
    (hQ : ∀ a, R (f a) = Q a) (B : Finset α) :
    ((overlapGraph Q).induce (B : Set α)) ≃g
      ((overlapGraph R).induce (B.map f : Set κ)) where
  toEquiv := Finset.equivMap f B
  map_rel_iff' := by
    intro a b
    change (f a.1 ≠ f b.1 ∧ ¬ Disjoint (R (f a.1)) (R (f b.1))) ↔
      (a.1 ≠ b.1 ∧ ¬ Disjoint (Q a.1) (Q b.1))
    rw [f.injective.ne_iff, hQ, hQ]

/-- Base independence and connected nonemptiness are preserved, in both directions. -/
theorem isSummand_map_iff (f : α ↪ κ) (base Q : α → Finset δ)
    (base' R : κ → Finset δ) (hb : ∀ a, base' (f a) = base a)
    (hQ : ∀ a, R (f a) = Q a) (B : Finset α) :
    IsSummand base' R (B.map f) ↔ IsSummand base Q B := by
  have hcomp : Compatible base' (B.map f) ↔ Compatible base B := by
    constructor
    · intro h a ha b hb' hne
      have hd := h (Finset.mem_map.mpr ⟨a, ha, rfl⟩)
        (Finset.mem_map.mpr ⟨b, hb', rfl⟩) (f.injective.ne hne)
      simpa only [hb] using hd
    · intro h _ ha _ hb' hne
      obtain ⟨a, haB, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨b, hbB, rfl⟩ := Finset.mem_map.mp hb'
      simpa only [hb] using h haB hbB (fun he => hne (congrArg f he))
  unfold IsSummand
  rw [Finset.map_nonempty, hcomp, ← (summandMapGraphIso f Q R hQ B).connected_iff]

/-- Relabel an actual enlarged summand, preserving every source test. -/
def summandFiberMap (f : α ↪ κ) (base Q : α → Finset δ)
    (base' R : κ → Finset δ) (hb : ∀ a, base' (f a) = base a)
    (hQ : ∀ a, R (f a) = Q a) (P : Finset δ) :
    SummandFiber base Q P → SummandFiber base' R P :=
  fun B => ⟨B.1.map f,
    (isSummand_map_iff f base Q base' R hb hQ B.1).mpr B.2.1,
    (mixedFamilyPattern_map f Q R hQ B.1).trans B.2.2⟩

/-- An embedding introduces no multiplicity into the summand carrier. -/
theorem summandFiberMap_injective (f : α ↪ κ) (base Q : α → Finset δ)
    (base' R : κ → Finset δ) (hb : ∀ a, base' (f a) = base a)
    (hQ : ∀ a, R (f a) = Q a) (P : Finset δ) :
    Function.Injective (summandFiberMap f base Q base' R hb hQ P) := by
  intro B C he
  apply Subtype.ext
  exact Finset.map_injective f (congrArg Subtype.val he)

/-- Exact equivalence after any bijective atom relabelling. -/
def summandFiberEquiv (e : α ≃ κ) (base Q : α → Finset δ)
    (base' R : κ → Finset δ) (hb : ∀ a, base' (e a) = base a)
    (hQ : ∀ a, R (e a) = Q a) (P : Finset δ) :
    SummandFiber base Q P ≃ SummandFiber base' R P where
  toFun := summandFiberMap e.toEmbedding base Q base' R hb hQ P
  invFun := summandFiberMap e.symm.toEmbedding base' R base Q
    (fun b => by simpa only [Equiv.toEmbedding_apply, e.apply_symm_apply] using (hb (e.symm b)).symm)
    (fun b => by simpa only [Equiv.toEmbedding_apply, e.apply_symm_apply] using (hQ (e.symm b)).symm) P
  left_inv B := by
    apply Subtype.ext
    simp [summandFiberMap, Finset.map_map]
  right_inv B := by
    apply Subtype.ext
    simp [summandFiberMap, Finset.map_map]

/-- Restrict to candidates forced by the exact union test, without changing the coefficient
carrier. In particular this applies to the source footprint and selected-pattern windows. -/
def summandFiberRestrictEquiv (base Q : α → Finset δ) (P : Finset δ)
    (p : α → Prop) (hp : ∀ B : SummandFiber base Q P, ∀ a ∈ B.1, p a) :
    SummandFiber (fun a : Subtype p => base a.1) (fun a : Subtype p => Q a.1) P ≃
      SummandFiber base Q P := by
  let f : Subtype p ↪ α := Function.Embedding.subtype p
  let g := summandFiberMap f (fun a => base a.1) (fun a => Q a.1) base Q
    (fun _ => rfl) (fun _ => rfl) P
  apply Equiv.ofBijective g
  refine ⟨summandFiberMap_injective f _ _ _ _ _ _ _, ?_⟩
  intro B
  let A := B.1.subtype p
  have hmap : A.map f = B.1 := Finset.subtype_map_of_mem (hp B)
  have hA : IsSummand (fun a : Subtype p => base a.1) (fun a : Subtype p => Q a.1) A := by
    apply (isSummand_map_iff f _ _ base Q (fun _ => rfl) (fun _ => rfl) A).mp
    rw [hmap]
    exact B.2.1
  have hu : mixedFamilyPattern (fun a : Subtype p => Q a.1) A = P := by
    exact (mixedFamilyPattern_map f _ Q (fun _ => rfl) A).symm.trans
      ((congrArg (mixedFamilyPattern Q) hmap).trans B.2.2)
  exact ⟨⟨A, hA, hu⟩, Subtype.ext hmap⟩

/-- Reindex the nonnegative coefficient with its actual product weights. No
summability or cutoff premise is required. -/
theorem coefficient_eq_of_atomEquiv (e : α ≃ κ) (base Q : α → Finset δ)
    (base' R : κ → Finset δ) (hb : ∀ a, base' (e a) = base a)
    (hQ : ∀ a, R (e a) = Q a) (w : α → ENNReal) (v : κ → ENNReal)
    (hw : ∀ a, v (e a) = w a) (P : Finset δ) :
    coefficient base Q w P = coefficient base' R v P := by
  let E := summandFiberEquiv e base Q base' R hb hQ P
  unfold coefficient
  rw [← E.tsum_eq]
  apply tsum_congr
  intro B
  change (∏ a ∈ B.1, w a) = ∏ b ∈ B.1.map e.toEmbedding, v b
  rw [Finset.prod_map]
  exact Finset.prod_congr rfl (fun a _ => (hw a).symm)

/-- Window restriction is an exact equality of coefficient sums. -/
theorem coefficient_eq_restrict (base Q : α → Finset δ) (w : α → ENNReal)
    (P : Finset δ) (p : α → Prop)
    (hp : ∀ B : SummandFiber base Q P, ∀ a ∈ B.1, p a) :
    coefficient base Q w P =
      coefficient (fun a : Subtype p => base a.1) (fun a : Subtype p => Q a.1)
        (fun a => w a.1) P := by
  let E := summandFiberRestrictEquiv base Q P p hp
  unfold coefficient
  rw [← E.tsum_eq]
  apply tsum_congr
  intro B
  change (∏ a ∈ B.1.map (Function.Embedding.subtype p), w a) = _
  rw [Finset.prod_map]
  rfl

end
end TiltedIsing.Impl.Sos.EnlargedGas
end
