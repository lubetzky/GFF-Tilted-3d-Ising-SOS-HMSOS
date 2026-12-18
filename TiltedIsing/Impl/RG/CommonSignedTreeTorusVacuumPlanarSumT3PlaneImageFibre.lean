-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldLiftedPlanarRow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBarePlanar
import Mathlib.Logic.Equiv.Basic

/-! # Original plane histories at a fixed relative image -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer

/-- The principal relative image is the original ordered source word. -/
@[simp] theorem vacuumLiftedSourceEdge_zero (T : RGTorusShape) {m : ℕ}
    (w : Fin (m + 1) → CoefficientRgEdge) :
    vacuumLiftedSourceEdge T w (0 : Fin m → rgPeriodLattice T.basis) = w := by
  funext j
  induction j using Fin.cases with
  | zero => simp [vacuumLiftedSourceEdge]
  | succ j => simp [vacuumLiftedSourceEdge]

/-- At a finite primitive cutoff and fixed relative image, the allocated
tuples have the original plane history. Passing to the pinned carrier
keeps the absolute plane positions of every endpoint and all BBF slots.
The cutoff includes regular and omitted primitive inputs. -/
@[expose] noncomputable def physicalT3PlaneWindowFieldHistoryEquiv
    (T : RGTorusShape) {k m n : ℕ} (w : Fin (m + 1) → CoefficientRgEdge)
    (owner : Fin (m + 1) → Fin k) (γ : Fin m → rgPeriodLattice T.basis)
    (A : Finset TorusFirstTreesPlanarInput) :
    (Σ P : Fin k → ↥A,
      {_h : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) n //
        (∀ j, torusFirstStepSourceEdge (vacuumLiftedSourceEdge T w γ j) ∈ (P (owner j)).val.edges) ∧
          ∀ v, (P v).val.isRight → ∃ j, owner j = v}) ≃
    {h : (Σ u : VacuumPlanarTuple T w owner, PhysicalFieldBarePlanarHistory u.val.1 n) //
      h.1.val.2 = γ ∧ ∀ v, h.1.val.1 v ∈ A} where
  toFun h := ⟨⟨⟨(Subtype.val ∘ h.1, γ), h.2.property⟩, h.2.val⟩, rfl, fun v => (h.1 v).property⟩
  invFun h := by
    rcases h with ⟨⟨⟨⟨P, δ⟩, hP⟩, h⟩, hδ, hA⟩
    change δ = γ at hδ
    subst δ
    exact ⟨fun v => ⟨P v, hA v⟩, h, hP⟩
  left_inv := by rintro ⟨P, h⟩; rfl
  right_inv := by
    rintro ⟨⟨⟨⟨P, δ⟩, hP⟩, h⟩, hδ, hA⟩
    change δ = γ at hδ
    subst δ
    rfl

/-- The two regular lift maps restrict to a fixed source image and
primitive cutoff. The complete planar tuple and the native lifted
history retain their own internal translations within this fibre. -/
@[expose] noncomputable def PhysicalFieldRegularAllocatedHistory.planarLiftWindowEquiv
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) {E : Finset CoefficientRgEdge}
    {k m n : ℕ} {w : Fin (m + 1) → E}
    (a : PhysicalFieldRegularAllocatedHistory D T w k n)
    (γ : Fin m → rgPeriodLattice T.basis) (A : Finset TorusFirstTreesPlanarInput) :
    let B := {u : {t : VacuumPlanarTuple T (Subtype.val ∘ w) a.1 // VacuumPlanarTupleRegular D t} //
      vacuumRegularPlanarTupleProject D T hT w a.1 u = a.2.1}
    let kept (u : B) := u.val.val.val.2 = γ ∧ ∀ v, u.val.val.val.1 v ∈ A
    {l : a.Lifts hT // kept (a.planarLiftEquiv hT l)} ≃ {u : B // kept u} := by
  intro B kept
  exact (a.planarLiftEquiv hT).subtypeEquivOfSubtype (p := kept)

/-- At the same image and primitive cutoff, forgetting the first large
endpoint mark covers exactly the omitted original plane tuples and
keeps their emitted assignment. -/
@[expose] noncomputable def physicalT3PlaneOmittedWindowFieldHistoryEquiv
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} {k m n : ℕ} (w : Fin (m + 1) → CoefficientRgEdge)
    (owner : Fin (m + 1) → Fin k) (γ : Fin m → rgPeriodLattice T.basis)
    (A : Finset TorusFirstTreesPlanarInput) :
    {h : PhysicalFieldOmittedPlanarHistory D (T := T) w owner n //
      h.1.val.2 = γ ∧ ∀ v, h.1.val.1 v ∈ A} ≃
    {h : (Σ u : {u : VacuumPlanarTuple T w owner // ¬ VacuumPlanarTupleRegular D u},
      PhysicalFieldBarePlanarHistory u.val.val.1 n) //
        h.1.val.val.2 = γ ∧ ∀ v, h.1.val.val.1 v ∈ A} := by
  let forget :
      {h : PhysicalFieldOmittedPlanarHistory D (T := T) w owner n //
        h.1.val.2 = γ ∧ ∀ v, h.1.val.1 v ∈ A} →
      {h : (Σ u : {u : VacuumPlanarTuple T w owner // ¬ VacuumPlanarTupleRegular D u},
        PhysicalFieldBarePlanarHistory u.val.val.1 n) //
          h.1.val.val.2 = γ ∧ ∀ v, h.1.val.val.1 v ∈ A} :=
    fun h => ⟨⟨⟨h.val.1, fun hreg => by
      obtain ⟨Q, hQ, hlarge⟩ := h.val.2.2.property.1
      exact (not_lt_of_ge hlarge) (hreg h.val.2.2.val Q hQ)⟩, h.val.2.1⟩, h.property⟩
  refine Equiv.ofBijective forget ⟨?_, ?_⟩
  · rintro ⟨⟨u, h, v⟩, hu⟩ ⟨⟨u', h', v'⟩, hu'⟩ he
    have huu : u = u' := congrArg (fun z => z.val.1.val) he
    subst u'
    have hh : h = h' := eq_of_heq (Sigma.mk.inj (Subtype.mk.inj he)).2
    subst h'
    have hFirst := vacuumPlanarTuple_existsUnique_firstLarge D u
      (forget ⟨⟨u, h, v⟩, hu⟩).val.1.property
    have hv : v = v' := Subtype.ext (hFirst.unique v.property v'.property)
    subst v'
    rfl
  · rintro ⟨⟨u, h⟩, hu⟩
    obtain ⟨v, hv, _⟩ := vacuumPlanarTuple_existsUnique_firstLarge D u.val u.property
    exact ⟨⟨⟨u.val, h, ⟨v, hv⟩⟩, hu⟩, rfl⟩

end TiltedIsing.Impl.RG.Packet3

