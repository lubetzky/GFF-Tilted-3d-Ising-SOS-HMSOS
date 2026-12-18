-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedScalarAllocationFinite
public import TiltedIsing.Impl.RG.RouteBSelectedScalarShapePermutation

/-! # Field and matching reindexing on a scalar allocation -/

public section

open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

variable {m : ℕ}

local notation "Shape" => SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)

/-- Local field permutations reorder the full shape fibre at fixed source allocation. -/
@[expose] noncomputable def routeBScalarAllocationFieldPermEquiv
    (key : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin m → Fin (r+1)))
    (π : ∀ v, Equiv.Perm (Fin (key.2.1 v))) :
    {s : Shape // (⟨s.r, s.fields, fun i => (s.sourceSlots i).1⟩ :
        Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin m → Fin (r+1))) = key} ≃
    {s : Shape // (⟨s.r, s.fields, fun i => (s.sourceSlots i).1⟩ :
        Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin m → Fin (r+1))) = key} := by
  let S := {s : Shape // (⟨s.r, s.fields, fun i => (s.sourceSlots i).1⟩ :
    Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin m → Fin (r+1))) = key}
  let P (k : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin m → Fin (r+1))) :=
    ∀ v, Equiv.Perm (Fin (k.2.1 v))
  let order (s : S) (p : P key) : ∀ v, Equiv.Perm (Fin (s.val.fields v)) :=
    cast (congrArg P s.property.symm) p
  let move (p : P key) (s : S) : S :=
    ⟨s.val.permuteScalarFields (order s p), s.property⟩
  let rev (p : P key) : P key := fun v => (p v).symm
  have hOrder (s : S) (p : P key) (v : Fin (s.val.r+1)) :
      order s (rev p) v = (order s p v).symm := by
    have hcast (a b : _) (h : a = b) (q : P b) :
        cast (congrArg P h.symm) (fun v => (q v).symm) =
          (fun v => (cast (congrArg P h.symm) q v).symm) := by
      cases h
      rfl
    exact congrFun (hcast _ _ s.property p) v
  have hinv (p : P key) (s : S) : move (rev p) (move p s) = s := by
    apply Subtype.ext
    refine packet9RouteBScalarShape_eq_of_words _ _ rfl HEq.rfl ?_ (fun _ => rfl)
    change HEq (fun (v : Fin (s.val.r+1)) (l : Fin (s.val.fields v)) =>
      s.val.legs v ((order s p v).symm ((order s (rev p) v).symm l))) s.val.legs
    apply heq_of_eq
    funext v l
    rw [hOrder s p v, Equiv.symm_symm, Equiv.symm_apply_apply]
  refine ⟨move π, move (rev π), hinv π, ?_⟩
  intro s
  exact hinv (rev π) s

/-- The matching reindexing compensates the two new orders of the fast slots. -/
@[expose] noncomputable def routeBScalarAllocationMatchingPermEquiv
    (s : Shape) (π : ∀ v, Equiv.Perm (Fin (s.fields v))) :
    Equiv.Perm (Fin s.q) ≃ Equiv.Perm (Fin (s.permuteScalarFields π).q) :=
  wickRelabel (s.scalarFieldCutSorts π).1.symm (s.scalarFieldCutSorts π).2.symm

/-- After transporting the matching, each of its two slots is the image of
the original slot under the same local field permutation. -/
theorem routeB_scalarAllocationMatchingPermEquiv_slots
    (s : Shape) (π : ∀ v, Equiv.Perm (Fin (s.fields v)))
    (σ : Equiv.Perm (Fin s.q)) (i : Fin s.q) :
    let t := s.permuteScalarFields π
    let e := (s.scalarFieldCutSorts π).2.symm
    let τ := routeBScalarAllocationMatchingPermEquiv s π σ
    t.pick (.inr (.inl (e i))) = Equiv.sigmaCongrRight π (s.pick (.inr (.inl i))) ∧
    t.pick (.inl (τ (e i))) = Equiv.sigmaCongrRight π (s.pick (.inl (σ i))) := by
  intro t e τ
  constructor
  · change Equiv.sigmaCongrRight π
        (s.pick (.inr (.inl ((s.scalarFieldCutSorts π).2 (e i))))) = _
    rw [show (s.scalarFieldCutSorts π).2 (e i) = i from Equiv.apply_symm_apply _ _]
  · rw [show τ (e i) = (s.scalarFieldCutSorts π).1.symm (σ i) from wickRelabel_apply _ _ _ _]
    change Equiv.sigmaCongrRight π
        (s.pick (.inl ((s.scalarFieldCutSorts π).1 ((s.scalarFieldCutSorts π).1.symm (σ i))))) = _
    rw [Equiv.apply_symm_apply]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
