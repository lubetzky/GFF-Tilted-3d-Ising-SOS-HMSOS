-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCanonicalShape

/-! # Finite shape fibres of the tested scalar allocations -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Fixing the field degrees and the owner of every ordered source slot leaves only
finitely many scalar shapes. The sorted field and source slots are determined by the
complete words, including when a vertex owns no sources. -/
theorem routeB_markedScalarAllocation_finite {m : ℕ}
    (key : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin m → Fin (r+1))) :
    Finite {s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) //
      (⟨s.r, s.fields, fun i => (s.sourceSlots i).1⟩ :
        Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin m → Fin (r+1))) = key} := by
  let Key := Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin m → Fin (r+1))
  let Words (k : Key) := ∀ v, Fin (k.2.1 v) → SelectedPlaneLeg
  let castWords {a b : Key} (h : a = b) (w : Words a) : Words b := h ▸ w
  have castWords_heq {a b : Key} (h : a = b) (w : Words a) : HEq (castWords h w) w := by
    cases h
    rfl
  let allocation (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) : Key :=
    ⟨s.r, s.fields, fun i => (s.sourceSlots i).1⟩
  let S := {s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) //
    allocation s = key}
  let encode (s : S) : Words key := castWords s.property s.val.legs
  refine Finite.of_injective encode ?_
  intro s t h
  have hKey := s.property.trans t.property.symm
  have hArity := congrArg Sigma.fst hKey
  have hFields : HEq s.val.fields t.val.fields := by
    exact (Sigma.mk.inj_iff.mp (congrArg (fun k : Key =>
      (⟨k.1,k.2.1⟩ : Σ r : ℕ, Fin (r+1) → ℕ)) hKey)).2
  have hOwner (l : Fin m) : (s.val.sourceSlots l).1.val = (t.val.sourceSlots l).1.val :=
    congrArg (fun k : Key => (k.2.2 l).val) hKey
  have hLegs : HEq s.val.legs t.val.legs :=
    (castWords_heq s.property s.val.legs).symm.trans
      ((heq_of_eq h).trans (castWords_heq t.property t.val.legs))
  exact Subtype.ext (packet9RouteBScalarShape_eq_of_words s.val t.val hArity hFields hLegs hOwner)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
