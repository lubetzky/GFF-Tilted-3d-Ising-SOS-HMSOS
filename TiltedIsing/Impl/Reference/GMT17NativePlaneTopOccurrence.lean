-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneConnected
public import TiltedIsing.Impl.Reference.GMT17NativeWickExterior
import all TiltedIsing.Impl.Reference.GMT17NativeWickExterior
public import TiltedIsing.Impl.RG.TruncatedExpectationOccurrence
import Mathlib.Tactic

/-! # Finite occurrence and replica masks for the bare plane sum

The finite partition in the connected Majorana Pfaffian and the
setoid used in the determinant tree formula index the same masks.
The ordered Majorana polynomial can also be evaluated by the
exterior-algebra Wick map, which permits a charged Gram bound.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical TiltedIsing.Impl.RG

/-- The multiplicity of the ordered partition coefficient is the
number of blocks of the corresponding finite partition. -/
theorem topOccurrence_card_parts {V : Type*} [Fintype V] [DecidableEq V]
    (P : Setoid V) [DecidableRel P.r] :
    (Finpartition.ofSetoid P).parts.card = Fintype.card (Quotient P) := by
  classical
  let F := Finpartition.ofSetoid P
  let f (i : V) : F.parts := ⟨F.part i, F.part_mem.mpr (Finset.mem_univ _)⟩
  have hpart (i j : V) : f i = f j ↔ P i j := by
    rw [Subtype.ext_iff]
    change F.part i = F.part j ↔ P i j
    rw [eq_comm (a := F.part i),
      ← F.mem_part_iff_part_eq_part (a := j) (b := i) (Finset.mem_univ _) (Finset.mem_univ _)]
    exact Finpartition.mem_part_ofSetoid_iff_rel
  let g : Quotient P → F.parts := Quotient.lift f (fun _ _ h => (hpart _ _).mpr h)
  have hg : Function.Bijective g := by
    constructor
    · intro i j hij
      induction i using Quotient.ind
      induction j using Quotient.ind
      exact Quotient.sound ((hpart _ _).mp hij)
    · intro S
      obtain ⟨i, _, hi⟩ := F.part_surjOn S.2
      exact ⟨Quotient.mk P i, Subtype.ext hi⟩
  simpa only [Fintype.card_coe] using (Fintype.card_of_bijective hg).symm

private theorem topOccurrence_part_eq_iff {V : Type*} [Fintype V] [DecidableEq V]
    (P : Setoid V) [DecidableRel P.r] (i j : V) :
    (Finpartition.ofSetoid P).part i = (Finpartition.ofSetoid P).part j ↔ P i j := by
  rw [eq_comm (a := (Finpartition.ofSetoid P).part i),
    ← (Finpartition.ofSetoid P).mem_part_iff_part_eq_part (a := j) (b := i)
    (Finset.mem_univ _) (Finset.mem_univ _),
    Finpartition.mem_part_ofSetoid_iff_rel]

private noncomputable def topOccurrence_partitionEquiv (V : Type*) [Fintype V] [DecidableEq V] :
    Setoid V ≃ Finpartition (Finset.univ : Finset V) := by
  classical
  refine Equiv.ofBijective (fun P => Finpartition.ofSetoid P) ⟨?_, ?_⟩
  · intro P Q h
    change Finpartition.ofSetoid P = Finpartition.ofSetoid Q at h
    ext i j
    rw [← topOccurrence_part_eq_iff P, ← topOccurrence_part_eq_iff Q, h]
  · intro F
    let P := Setoid.ker F.part
    have he (i : V) : (Finpartition.ofSetoid P).part i = F.part i := by
      ext j
      rw [Finpartition.mem_part_ofSetoid_iff_rel,
        F.mem_part_iff_part_eq_part (a := j) (b := i) (Finset.mem_univ _) (Finset.mem_univ _)]
      exact eq_comm
    refine ⟨P, Finpartition.ext (Finset.Subset.antisymm ?_ ?_)⟩
    · intro A hA
      obtain ⟨i, _, rfl⟩ := (Finpartition.ofSetoid P).part_surjOn hA
      rw [he]
      exact F.part_mem.mpr (Finset.mem_univ _)
    · intro A hA
      obtain ⟨i, _, rfl⟩ := F.part_surjOn hA
      rw [← he]
      exact (Finpartition.ofSetoid P).part_mem.mpr (Finset.mem_univ _)

/-- The partition sum in a top-shell datum is the same signed sum
over replica masks used by the connected determinant formula. -/
theorem planeConnectedPfaffian_eq_replica_sum {s m : ℕ} (C : Leg → Leg → ℂ)
    (D : PlaneWickDatum (s + 1) m) (w : Fin (2 * (m + 1)) → Leg) :
    planeConnectedPfaffian C D w =
      ∑ P : Setoid (Fin (s + 1)), (wickPartitionCoefficient P : ℂ) *
        planePfaffian (fun b c : PlaneSlot D.degree =>
          if P b.1 c.1 then C (planeDatumLeg D w b) (planeDatumLeg D w c) else 0)
          (planeInternalSlots D).length (planeInternalSlots D) := by
  classical
  unfold planeConnectedPfaffian
  symm
  apply Fintype.sum_equiv (topOccurrence_partitionEquiv _)
  intro P
  change _ = (-1 : ℂ) ^ ((Finpartition.ofSetoid P).parts.card - 1) *
    (((Finpartition.ofSetoid P).parts.card - 1).factorial : ℂ) *
      planePfaffian (fun b c : PlaneSlot D.degree =>
        if (Finpartition.ofSetoid P).part b.1 = (Finpartition.ofSetoid P).part c.1 then
          C (planeDatumLeg D w b) (planeDatumLeg D w c) else 0)
        (planeInternalSlots D).length (planeInternalSlots D)
  rw [← gaussianOrderedPartitionCoefficient_eq_mobius,
    gaussianOrderedPartitionCoefficient_eq, topOccurrence_card_parts]
  simp only [topOccurrence_part_eq_iff]

/-- The ordered Pfaffian with occurrence labels agrees with the
ordered Wick recursion after decoding the legs. -/
theorem planePfaffian_eq_wickMoment_map {α : Type*} (C : Leg → Leg → ℂ)
    (decode : α → Leg) (fuel : ℕ) (slots : List α) :
    planePfaffian (fun i j => C (decode i) (decode j)) fuel slots =
      wickMoment C fuel (slots.map decode) := by
  induction fuel generalizing slots with
  | zero => cases slots <;> rfl
  | succ fuel ih =>
    cases slots with
    | nil => rfl
    | cons a slots =>
      simp only [planePfaffian, List.map_cons, wickMoment]
      refine Fintype.sum_equiv (finCongr (show slots.length = (slots.map decode).length by simp)) _ _ ?_
      intro i
      simp only [finCongr_apply, Fin.val_cast, List.get_eq_getElem,
        List.getElem_map, List.eraseIdx_map, ih]

/-- The fully contracted part of an ordered exterior word is the
Pfaffian of its ordered occurrences. Entries may depend on the
occurrence even when the underlying lattice labels agree. -/
theorem planePfaffian_exteriorWick_project {M A α : Type*}
    [AddCommGroup M] [Module ℂ M] [Ring A] [Algebra ℂ A]
    (F : ExteriorAlgebra ℂ M →ₐ[ℂ] A) (B : LinearMap.BilinForm ℂ M)
    (hB : ∀ x, B x x = 0) (e : α → M) (C : α → α → ℂ)
    (l : List α) (hF : ∀ a ∈ l, F (ExteriorAlgebra.ι ℂ (e a)) = 0)
    (hpair : ∀ a ∈ l, ∀ b ∈ l, B (e a) (e b) = C a b) :
    F (exteriorWick B hB (exteriorWord (l.map e))) =
      algebraMap ℂ A (planePfaffian C l.length l) := by
  suffices ∀ k (w : List α), w.length ≤ k →
      (∀ a ∈ w, F (ExteriorAlgebra.ι ℂ (e a)) = 0) →
      (∀ a ∈ w, ∀ b ∈ w, B (e a) (e b) = C a b) →
      F (exteriorWick B hB (exteriorWord (w.map e))) =
        algebraMap ℂ A (planePfaffian C k w) from this _ l le_rfl hF hpair
  intro k
  induction k with
  | zero =>
    intro w hw
    have h : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    subst w
    simp [planePfaffian, exteriorWord, exteriorWick_one]
  | succ k ih =>
    intro w hw hwF hp
    cases w with
    | nil => simp [planePfaffian, exteriorWord, exteriorWick_one]
    | cons a w =>
      simp only [List.map_cons, exteriorWick_ι_mul_word, map_add, map_mul,
        hwF a (List.mem_cons_self ..), zero_mul, zero_add, map_sum, map_smul, planePfaffian]
      refine Fintype.sum_equiv (finCongr (show (w.map e).length = w.length by simp)) _ _ ?_
      intro i
      let j : Fin w.length := ⟨i.val, by simpa using i.isLt⟩
      have hget : (w.map e).get i = e (w.get j) := by
        simp only [List.get_eq_getElem, List.getElem_map, j]
      have hj : finCongr (show (w.map e).length = w.length by simp) i = j := rfl
      have hm {x : α} (hx : x ∈ w.eraseIdx i.val) : x ∈ a :: w :=
        List.mem_cons_of_mem _ (List.mem_of_mem_eraseIdx hx)
      have hlen : (w.eraseIdx i.val).length ≤ k :=
        (List.length_eraseIdx_le _ _).trans (by simpa using hw)
      rw [hget, hj, List.eraseIdx_map, hp a (List.mem_cons_self ..) (w.get j)
        (List.mem_cons_of_mem _ (List.get_mem _ _)),
        ih _ hlen (fun _ hx => hwF _ (hm hx)) (fun _ hx _ hy => hp _ (hm hx) _ (hm hy))]
      simp only [Algebra.smul_def, map_mul, j]

end TiltedIsing.Impl.Reference.GMT17Native
