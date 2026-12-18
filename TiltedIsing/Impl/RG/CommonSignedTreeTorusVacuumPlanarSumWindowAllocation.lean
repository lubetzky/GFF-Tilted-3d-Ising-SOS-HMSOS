-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRegularWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRooting
import Mathlib.Tactic

/-! # Original source-image fibres of the finite planar window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer

private theorem vacuumPlanar_allocatedDirections_mem_of_owner
    {X V : Type*} {m : ℕ} [DecidableEq V]
    (owner : Fin m → V) (e : Fin m → X) (i : Fin m) :
    e i ∈ sourceAllocatedDirections owner e (owner i) := by
  unfold sourceAllocatedDirections
  exact List.mem_filterMap.mpr ⟨(owner i, e i), List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩

private theorem vacuumPlanar_allocatedDirections_nil_of_no_owner
    {X V : Type*} {m : ℕ} [DecidableEq V]
    (owner : Fin m → V) (e : Fin m → X) (v : V) (h : ∀ i, owner i ≠ v) :
    sourceAllocatedDirections owner e v = [] := by
  unfold sourceAllocatedDirections
  apply List.filterMap_eq_nil_iff.mpr
  intro b hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
  simp [h i]

/-- Filtering out non-incident allocations and unmarked free endpoints
from the complete finite-window tuples removes only zero coefficients. -/
theorem vacuumPlanarWindow_allocatedProduct_eq_zero_of_incompatible
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {k : ℕ} (P : Fin k → TorusFirstTreesPlanarInput)
    (owner : Fin 2 → Fin k) (e : Fin 2 → CoefficientRgEdge)
    (h : ¬ ((∀ i, torusFirstStepSourceEdge (e i) ∈ (P (owner i)).edges) ∧
      ∀ v, (P v).isRight → ∃ i, owner i = v)) :
    (∏ v, vacuumPlanarAllocatedAmplitude D β ξ w (P v) (sourceAllocatedDirections owner e v)) = 0 := by
  classical
  by_cases hInc : ∀ i, torusFirstStepSourceEdge (e i) ∈ (P (owner i)).edges
  · have hFree : ¬ (∀ v, (P v).isRight → ∃ i, owner i = v) := fun hb => h ⟨hInc, hb⟩
    push_neg at hFree
    obtain ⟨v, hv, hNone⟩ := hFree
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    rw [vacuumPlanar_allocatedDirections_nil_of_no_owner owner e v hNone]
    simp [vacuumPlanarAllocatedAmplitude, hv]
  · push_neg at hInc
    obtain ⟨i, hi⟩ := hInc
    apply Finset.prod_eq_zero (Finset.mem_univ (owner i))
    unfold vacuumPlanarAllocatedAmplitude
    split
    · rfl
    · have hmem := vacuumPlanar_allocatedDirections_mem_of_owner owner e i
      have hzero : (0 : ℂ) ∈ (sourceAllocatedDirections owner e (owner i)).map
          (fun j => if torusFirstStepSourceEdge j ∈ (P (owner i)).edges then 1 else 0) :=
        List.mem_map.mpr ⟨e i, hmem, if_neg hi⟩
      rw [List.prod_eq_zero hzero, mul_zero]

/-- Finite tuples with the prescribed incident source image correspond
to the original planar rows whose whole endpoint support fits the window. -/
@[expose] noncomputable def vacuumPlanarWindowHistoryEquiv
    (T : RGTorusShape) (e : Fin 2 → CoefficientRgEdge) (k : ℕ) (W : Finset HexVertex)
    (γ : Fin 1 → rgPeriodLattice T.basis) :
    (Σ owner : Fin 2 → Fin (k+1),
      Σ P : Fin (k+1) → vacuumPlanarWindowInputs W,
        {h : VacuumBarePlanarHistory (Subtype.val ∘ P) //
          (∀ i, torusFirstStepSourceEdge (vacuumLiftedSourceEdge T e γ i) ∈ (P (owner i)).val.edges) ∧
            ∀ v, (P v).val.isRight → ∃ i, owner i = v}) ≃
    {i : VacuumFullPlanarCutoffHistory T e k //
      i.2.1.val.2 = γ ∧ Finset.univ.biUnion (fun v => (i.2.1.val.1 v).support) ⊆ W} := by
  classical
  let mk : (Σ owner : Fin 2 → Fin (k+1),
      Σ P : Fin (k+1) → vacuumPlanarWindowInputs W,
        {h : VacuumBarePlanarHistory (Subtype.val ∘ P) //
          (∀ i, torusFirstStepSourceEdge (vacuumLiftedSourceEdge T e γ i) ∈ (P (owner i)).val.edges) ∧
            ∀ v, (P v).val.isRight → ∃ i, owner i = v}) →
      {i : VacuumFullPlanarCutoffHistory T e k //
        i.2.1.val.2 = γ ∧ Finset.univ.biUnion (fun v => (i.2.1.val.1 v).support) ⊆ W} :=
    fun ⟨owner, P, h⟩ => ⟨⟨owner, ⟨(Subtype.val ∘ P, γ), h.property⟩, h.val⟩, rfl, by
      intro x hx
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hx
      exact ((mem_vacuumPlanarWindowInputs W (P v).val).mp (P v).property) hv⟩
  refine Equiv.ofBijective mk ⟨?_, ?_⟩
  · rintro ⟨owner,P,h⟩ ⟨owner',P',h'⟩ he
    have ho : owner = owner' := congrArg (fun i => i.val.1) he
    subst owner'
    have hp : P = P' := by
      funext v
      apply Subtype.ext
      exact congrArg (fun i => i.val.2.1.val.1 v) he
    subst P'
    have he' := Subtype.mk.inj he
    have he'' := eq_of_heq (Sigma.mk.inj he').2
    have hh := eq_of_heq (Sigma.mk.inj he'').2
    have hh' : h = h' := Subtype.ext hh
    subst h'
    rfl
  · rintro ⟨⟨owner, ⟨⟨P, γ'⟩, hP⟩, h⟩, hγ, hW⟩
    change γ' = γ at hγ
    subst γ'
    let P' (v : Fin (k+1)) : vacuumPlanarWindowInputs W :=
      ⟨P v, (mem_vacuumPlanarWindowInputs W _).mpr (fun x hx =>
        hW (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hx⟩))⟩
    exact ⟨⟨owner, P', h, hP⟩, rfl⟩

end TiltedIsing.Impl.RG.Packet3

