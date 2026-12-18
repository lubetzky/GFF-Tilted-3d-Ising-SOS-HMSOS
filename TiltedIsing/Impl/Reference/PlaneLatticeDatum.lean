-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneFamilyMatch
public import TiltedIsing.Impl.Reference.PlaneSubsetWords
public import TiltedIsing.Impl.RG.JetKernelOneStepColorOperators
import Mathlib.Tactic

/-! # The lattice datum of a plane datum

Step (b4-datum). A plane datum consists of a retained subset `K` of the slots of the
incoming words (words of the degrees `d v + 2`, with plane labels `β`) and, for each incoming
word, a permutation `π'` of its positions. The lattice datum has the retained slots
`π'⁻¹ (K.slots v)` and the Grassmann colour opposite to the plane colour of the slot read in the
order `π'` (the project label dictionary exchanges the black and the white block). We prove the
role identity of the datum, that it is balanced and nonconstant, and its numbers of pairs and
retained slots. -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

section Roles

/-- The block (as in `blockKind`) of a role. -/
@[expose] def roleKind : FirstTreeFieldRole → Fin 3
  | .fastBlack => 0
  | .fastWhite => 1
  | .external => 2

/-- The exchange of the black and the white role. -/
@[expose] def roleSwap : FirstTreeFieldRole → FirstTreeFieldRole
  | .fastBlack => .fastWhite
  | .fastWhite => .fastBlack
  | .external => .external

/-- The block of the slot of the balanced role enumeration that enumerates `i` is the block of
the role of `i`. -/
theorem blockKind_balancedRoleEnum_symm {N : ℕ} (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack) (i : Fin N) :
    blockKind ((slotEnum (firstTreeRoleCount role .fastBlack)
      (firstTreeRoleCount role .external)).symm ((firstTreeBalancedRoleEnum role h).symm i)) =
      roleKind (role i) := by
  obtain ⟨x, hx⟩ := (slotEnum (firstTreeRoleCount role .fastBlack)
    (firstTreeRoleCount role .external)).surjective ((firstTreeBalancedRoleEnum role h).symm i)
  rw [← hx, Equiv.symm_apply_apply]
  have hi : i = firstTreeBalancedRoleEnum role h
      (slotEnum (firstTreeRoleCount role .fastBlack) (firstTreeRoleCount role .external) x) := by
    rw [hx, Equiv.apply_symm_apply]
  rw [hi]
  rcases x with a | a | a
  · simp only [slotEnum_inl]
    rw [firstTreeBalancedRoleEnum_black role h a]
    rfl
  · simp only [slotEnum_inr_inl]
    rw [firstTreeBalancedRoleEnum_white role h a]
    rfl
  · simp only [slotEnum_inr_inr]
    rw [firstTreeBalancedRoleEnum_external role h a]
    rfl

/-- Role counts of two role assignments related by a bijection and the exchange of the black and
the white role. -/
theorem roleCount_swap {N : ℕ} (role₁ role₂ : Fin N → FirstTreeFieldRole) (e : Fin N ≃ Fin N)
    (h : ∀ i, role₂ i = roleSwap (role₁ (e i))) :
    firstTreeRoleCount role₂ .fastBlack = firstTreeRoleCount role₁ .fastWhite ∧
      firstTreeRoleCount role₂ .fastWhite = firstTreeRoleCount role₁ .fastBlack ∧
      firstTreeRoleCount role₂ .external = firstTreeRoleCount role₁ .external := by
  have key : ∀ r r', (∀ x, roleSwap x = r ↔ x = r') →
      firstTreeRoleCount role₂ r = firstTreeRoleCount role₁ r' := by
    intro r r' hr
    unfold firstTreeRoleCount
    exact Fintype.card_congr (e.subtypeEquiv fun i => by rw [h i]; exact hr _)
  exact ⟨key _ _ (by intro x; cases x <;> simp [roleSwap]),
    key _ _ (by intro x; cases x <;> simp [roleSwap]),
    key _ _ (by intro x; cases x <;> simp [roleSwap])⟩

end Roles

section Datum

variable {r : ℕ} {d : Fin (r + 1) → ℕ} {β : ∀ v, Fin (d v + 2) → Bool × Bool}

/-- The retained slots are exactly the placed slots. -/
theorem NativePositionRetainedSubset.mem_slots_iff_placed
    (K : NativePositionRetainedSubset (fun v => d v + 2) β) (v : Fin (r + 1))
    (x : Fin (d v + 2)) : x ∈ K.slots v ↔ (K.placement v x).isSome = true := by
  have h := congrFun (Classical.choice (centeredProjected_placement_exists K.slots)).property.2 v
  rw [← h]
  simp [referenceUV_placedSlots, NativePositionRetainedSubset.placement]

/-- The role of the slot `(v, x)` of a retained subset. -/
theorem NativePositionRetainedSubset.role_enum
    (K : NativePositionRetainedSubset (fun v => d v + 2) β) (v : Fin (r + 1))
    (x : Fin (d v + 2)) :
    K.role (jetKernelOneStepInputEnum (fun v => d v + 2) ⟨v, x⟩) =
      if x ∈ K.slots v then .external else if (β v x).2 then .fastBlack else .fastWhite := by
  have hs : (jetKernelOneStepInputEnum (fun v => d v + 2)).symm
      (jetKernelOneStepInputEnum (fun v => d v + 2) ⟨v, x⟩) = ⟨v, x⟩ :=
    Equiv.symm_apply_apply _ _
  unfold NativePositionRetainedSubset.role referenceUV_torusPlacedRole
  dsimp only
  rw [hs]
  have h := K.mem_slots_iff_placed v x
  generalize K.placement v x = o at h ⊢
  rcases o with _ | a
  · have h' : x ∉ K.slots v := fun hh => by simpa using h.mp hh
    simp [h']
  · have h' : x ∈ K.slots v := h.mpr rfl
    simp [h']

/-- The retained slots of the lattice datum of a plane datum. -/
@[expose] noncomputable def planeLatticeSelection
    (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) :
    JetKernelOneStepSelections (fun v => d v + 2) (fun v => (K.slots v).card) :=
  fun v => ⟨(K.slots v).map (π' v).symm.toEmbedding, by simp⟩

/-- The Grassmann colour of the lattice datum of a plane datum: opposite to the plane colour. -/
@[expose] def planeLatticeColor (β : ∀ v, Fin (d v + 2) → Bool × Bool)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (v : Fin (r + 1)) (y : Fin (d v + 2)) : Bool :=
  !(β v (π' v y)).2

/-- The bijection of the slots induced by the position permutations. -/
@[expose] noncomputable def planeSlotEquiv (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) :
    Fin (Fintype.card (JetKernelOneStepInputSlots (fun v => d v + 2))) ≃
      Fin (Fintype.card (JetKernelOneStepInputSlots (fun v => d v + 2))) :=
  (jetKernelOneStepInputEnum (fun v => d v + 2)).symm.trans
    ((Equiv.sigmaCongrRight π').trans (jetKernelOneStepInputEnum (fun v => d v + 2)))

theorem planeSlotEquiv_enum (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (v : Fin (r + 1))
    (y : Fin (d v + 2)) :
    planeSlotEquiv π' (jetKernelOneStepInputEnum (fun v => d v + 2) ⟨v, y⟩) =
      jetKernelOneStepInputEnum (fun v => d v + 2) ⟨v, π' v y⟩ := by
  simp [planeSlotEquiv]

/-- The role of a slot of the lattice datum is the exchange of the role of the permuted slot of
the plane datum. -/
theorem planeLattice_role (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2)))
    (j : Fin (Fintype.card (JetKernelOneStepInputSlots (fun v => d v + 2)))) :
    jetKernelOneStepInputRole (planeLatticeSelection K π')
        (fun i j => jetKernelOneStepColorRepresentative (planeLatticeColor β π' i j)) j =
      roleSwap (K.role (planeSlotEquiv π' j)) := by
  obtain ⟨⟨v, y⟩, rfl⟩ := (jetKernelOneStepInputEnum (fun v => d v + 2)).surjective j
  rw [planeSlotEquiv_enum, K.role_enum]
  have hs : (jetKernelOneStepInputEnum (fun v => d v + 2)).symm
      (jetKernelOneStepInputEnum (fun v => d v + 2) ⟨v, y⟩) = ⟨v, y⟩ :=
    Equiv.symm_apply_apply _ _
  unfold jetKernelOneStepInputRole
  dsimp only
  rw [hs]
  have hmem : y ∈ (planeLatticeSelection K π' v).val ↔ π' v y ∈ K.slots v := by
    simp [planeLatticeSelection]
  by_cases h : π' v y ∈ K.slots v
  · have h1 : y ∈ (planeLatticeSelection K π' v).val := hmem.mpr h
    simp [h1, h, roleSwap]
  · have h' : y ∉ (planeLatticeSelection K π' v).val := fun hh => h (hmem.mp hh)
    simp only [h', h, ite_false]
    cases hc : (β v (π' v y)).2 <;>
      simp [roleSwap, planeLatticeColor, hc, jetKernelOneStepColorRepresentative]

/-- The role counts of the lattice datum of a plane datum. -/
theorem planeLattice_counts (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) :
    let R := jetKernelOneStepInputRole (planeLatticeSelection K π')
      (fun i j => jetKernelOneStepColorRepresentative (planeLatticeColor β π' i j))
    firstTreeRoleCount R .fastBlack = K.pairs ∧ firstTreeRoleCount R .fastWhite = K.pairs ∧
      firstTreeRoleCount R .external = K.degree := by
  intro R
  obtain ⟨hb, hw, he⟩ := roleCount_swap K.role R (planeSlotEquiv π') (planeLattice_role K π')
  have hK : firstTreeRoleCount K.role .fastWhite = firstTreeRoleCount K.role .fastBlack :=
    K.balanced
  exact ⟨hb.trans hK, hw, he⟩

/-- The lattice datum of a plane datum `(K, π')`. -/
@[expose] noncomputable def planeLatticeDatum (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (hfe : ∀ v, Even (d v + 2)) :
    JetKernelOneStepColorDatum (r + 1) where
  arity_pos := Nat.succ_pos r
  degree := d
  retained v := (K.slots v).card
  selection := planeLatticeSelection K π'
  color := planeLatticeColor β π'
  balanced := by
    obtain ⟨hb, hw, -⟩ := planeLattice_counts K π'
    rw [hb, hw]
  nonconstant := by
    obtain ⟨-, -, he⟩ := planeLattice_counts K π'
    have h1 := K.degree_pos
    obtain ⟨m, hm⟩ := K.degree_even
    change 2 ≤ firstTreeRoleCount (jetKernelOneStepInputRole (planeLatticeSelection K π')
      (fun i j => jetKernelOneStepColorRepresentative (planeLatticeColor β π' i j))) .external
    rw [he]
    omega
  even := hfe

theorem planeLatticeDatum_pairs (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (hfe : ∀ v, Even (d v + 2)) :
    (planeLatticeDatum K π' hfe).pairs = K.pairs :=
  (planeLattice_counts K π').1

theorem planeLatticeDatum_external (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (hfe : ∀ v, Even (d v + 2)) :
    (planeLatticeDatum K π' hfe).external = K.degree :=
  (planeLattice_counts K π').2.2

/-- The words of the occurrence family of the lattice datum of a plane datum. -/
theorem planeLatticeDatum_family_words (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (hfe : ∀ v, Even (d v + 2)) (v : Fin (r + 1)) :
    (planeLatticeDatum K π' hfe).family.words v =
      List.ofFn (fun x : Fin (d v + 2) =>
        (firstTreeBalancedRoleEnum
          (jetKernelOneStepInputRole (planeLatticeSelection K π')
            (fun i j => jetKernelOneStepColorRepresentative (planeLatticeColor β π' i j)))
          (planeLatticeDatum K π' hfe).balanced).symm
          (jetKernelOneStepInputEnum (fun v => d v + 2) ⟨v, x⟩)) := by
  unfold JetKernelOneStepColorDatum.family jetKernelOneStepColorFamily firstTreeOccurrenceRelabel
  change (jetKernelOneStepInputWords (fun v => d v + 2) v).map _ = _
  unfold jetKernelOneStepInputWords
  exact List.map_ofFn

end Datum

end TiltedIsing.Impl.Reference.Packet7R1
