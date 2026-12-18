-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionOwnerBall
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalChart
import TiltedIsing.Impl.RG.TorusFirstStepImagePatchBudget
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeSlots

/-! # Emitting sites of kept principal histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem uvSectionEndpoint_ownerSite_mem
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (T : RGTorusShape) (root : HexCoord)
    (patch : Finset HexVertex) (p : UVNativeFieldEndpoint T)
    (hp : p ∈ uvSectionEndpoints D T root patch)
    (v : QuotientHexVertex (rgPeriodLattice T.basis))
    (hv : v ∈ torusFirstTreesInputSupport p) :
    (uvSectionOwners T root v.1, v.2) ∈ patch := by
  obtain ⟨P, hP, hkeep, hi, hproject⟩ := (Finset.mem_filter.mp hp).2
  have hsub := (mem_vacuumPlanarWindowInputs patch P).mp hP
  cases p with
  | inr e => exact (Finset.notMem_empty e.val e.property).elim
  | inl q =>
    cases P with
    | inr e => simp [TorusFirstTreesPlanarInput.project] at hproject
    | inl Q =>
      have hj : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
          (rgPlanarPatternSupportFinset Q : Set HexVertex) := hi
      have he : q = torusFirstTrees_projectPlanarPattern T Q hj := Sum.inl.inj hproject
      change v ∈ rgTorusPatternSupport q at hv
      rw [he, torusFirstStep_projectedPattern_support_eq T Q hj] at hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      exact (show (uvSectionOwners T root (↑u.1 : X[T]), u.2) ∈ patch by
        rw [hkeep.owners_eq u hu]
        exact hsub hu)

/-- Every ordered emitting label of a kept history has its actual owner
site in the section patch. -/
theorem uvLongPrincipal_emitter_mem_of_sectionHistories
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (T : RGTorusShape)
    (root : HexCoord) (patch : Finset HexVertex)
    {k : ℕ} (h : UVNativeFieldHistory T k)
    (hh : h ∈ uvFieldLongPrincipalHistories k (uvSectionEndpoints D T root patch))
    (i : Fin (physicalT3OuterEmittedDegree h.val)) :
    let p := physicalT3OuterEmittingLabel h.val i
    (if p.2 = 0 then blackVertex else whiteVertex)
      (uvSectionOwners T root (rgBerezinCoordinateIndex T p.1)) ∈ patch := by
  intro p
  have hmask : ∀ j, h.val.1 j ∈ uvSectionEndpoints D T root patch :=
    (Finset.mem_filter.mp hh).2
  let word := physicalTorusOuterWords h.val.1
  let label := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.val.2.1.val
  let slot := firstTreeRoleExternalSlot role h.val.2.1.property i
  let owner := (firstTreeInputWordFamily word).owner slot
  let v : QuotientHexVertex (rgPeriodLattice T.basis) :=
    (rgBerezinCoordinateIndex T p.1, decide (p.2 = 0))
  have hv : v ∈ torusFirstTreesInputSupport (h.val.1 owner) :=
    (vacuumTorus_nativeSlot_injective_and_mem h.val.1).2 slot
  have hsite := uvSectionEndpoint_ownerSite_mem D T root patch _ (hmask owner) v hv
  by_cases hp : p.2 = 0 <;> simpa only [v, hp, ite_true, ite_false, decide_true,
    decide_false, blackVertex, whiteVertex] using hsite

/-- The zero extension of a receiver leaves each original kept history
coefficient unchanged, with its ordered jet labels and BBF sign. -/
theorem uvLongPrincipal_historyRow_eq_of_sectionEmitterMask
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (root : HexCoord) (patch : Finset HexVertex)
    {k d : ℕ} (h : UVNativeFieldHistory T k)
    (hh : h ∈ uvFieldLongPrincipalHistories k (uvSectionEndpoints D T root patch))
    {A : Type*} (receive : (Fin (Fintype.card X[T]) × Fin 2) → A → ℂ)
    (word : Fin d → A) :
    let masked (p : Fin (Fintype.card X[T]) × Fin 2) u :=
      if (if p.2 = 0 then blackVertex else whiteVertex)
          (uvSectionOwners T root (rgBerezinCoordinateIndex T p.1)) ∈ patch
      then receive p u else 0
    uvFieldPrincipalHistoryRow D β ξ hT cut y C masked h word =
      uvFieldPrincipalHistoryRow D β ξ hT cut y C receive h word := by
  intro masked
  by_cases he : d = physicalT3OuterEmittedDegree h.val
  · simp only [uvFieldPrincipalHistoryRow, dite_eq_left he]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have hp := uvLongPrincipal_emitter_mem_of_sectionHistories D T root patch h hh i
    exact ite_eq_left hp
  · simp only [uvFieldPrincipalHistoryRow, dite_eq_right he]

/-- The complete image mass may use the patch-supported receiving array
while the signed comparison keeps the receiver in the slotted identity. -/
theorem uvFieldLongPrincipalImageMass_eq_of_sectionEmitterMask
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (root : HexCoord) (patch : Finset HexVertex) {k : ℕ}
    (j : FiniteVolumeJetIndex Γ[T]) (S : Finset Pt) (hRoot : 0 ∈ S)
    (receive : (Fin (Fintype.card X[T]) × Fin 2) → JetLeg × S → ℂ)
    (len : Equiv.Perm (Fin (j.1+2)) → UVNativeFieldHistory T k → Option ℝ) :
    let masked (p : Fin (Fintype.card X[T]) × Fin 2) u :=
      if (if p.2 = 0 then blackVertex else whiteVertex)
          (uvSectionOwners T root (rgBerezinCoordinateIndex T p.1)) ∈ patch
      then receive p u else 0
    uvFieldLongPrincipalImageMass D β ξ hT cut y C (uvSectionEndpoints D T root patch)
      j S hRoot masked len =
    uvFieldLongPrincipalImageMass D β ξ hT cut y C (uvSectionEndpoints D T root patch)
      j S hRoot receive len := by
  intro masked
  unfold uvFieldLongPrincipalImageMass
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun h hh =>
    Finset.sum_congr rfl fun u _ => ?_
  split
  · congr 1
    exact uvLongPrincipal_historyRow_eq_of_sectionEmitterMask D β ξ hT cut y C root patch
      h hh receive _
  · rfl

end TiltedIsing.Impl.RG.Packet3
