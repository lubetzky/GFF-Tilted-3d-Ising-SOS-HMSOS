-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedScalarAllocationFieldPermute
public import TiltedIsing.Impl.RG.DiracParityIncidenceBridge
import all TiltedIsing.Impl.RG.RouteBReferenceOccurrenceFourier

/-! # Line transport on a scalar allocation -/

public section

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Each transported line has the same ordered endpoints and endpoint
chiralities. This also covers lines whose two endpoints are at one vertex. -/
theorem routeB_scalarAllocation_permutedLine
    {m : ℕ} (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (π : ∀ v, Equiv.Perm (Fin (s.fields v))) (σ : Equiv.Perm (Fin s.q)) (i : Fin s.q) :
    let t := s.permuteScalarFields π
    let e := (s.scalarFieldCutSorts π).2.symm
    let τ := routeBScalarAllocationMatchingPermEquiv s π σ
    let A := selectedPlaneOccurrenceFamily s
    let B := selectedPlaneOccurrenceFamily t
    B.blackVertex (τ (e i)) = A.blackVertex (σ i) ∧
      B.whiteVertex (e i) = A.whiteVertex i ∧
      selectedPlaneBlackColour t (τ (e i)) = selectedPlaneBlackColour s (σ i) ∧
      selectedPlaneWhiteColour t (e i) = selectedPlaneWhiteColour s i := by
  intro t e τ A B
  obtain ⟨hw, hb⟩ := routeB_scalarAllocationMatchingPermEquiv_slots s π σ i
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((packet9_occurrence_vertices t).1 _).trans
      ((congrArg Sigma.fst hb).trans ((packet9_occurrence_vertices s).1 _).symm)
  · exact ((packet9_occurrence_vertices t).2 _).trans
      ((congrArg Sigma.fst hw).trans ((packet9_occurrence_vertices s).2 _).symm)
  · change (t.legs (t.pick (.inl (τ (e i)))).1 (t.pick (.inl (τ (e i)))).2).1.1 = _
    rw [hb]
    change (s.legs (s.pick (.inl (σ i))).1
      ((π _).symm (π _ (s.pick (.inl (σ i))).2))).1.1 = _
    rw [Equiv.symm_apply_apply]
    rfl
  · change (t.legs (t.pick (.inr (.inl (e i)))).1 (t.pick (.inr (.inl (e i)))).2).1.1 = _
    rw [hw]
    change (s.legs (s.pick (.inr (.inl i))).1
      ((π _).symm (π _ (s.pick (.inr (.inl i))).2))).1.1 = _
    rw [Equiv.symm_apply_apply]
    rfl

/-- Relabelling local fields preserves the connected Wick graph, even if the
canonical routing chooses a different spanning tree of that graph. -/
theorem routeB_scalarAllocation_permutedGraph
    {m : ℕ} (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (π : ∀ v, Equiv.Perm (Fin (s.fields v))) (σ : Equiv.Perm (Fin s.q)) :
    let t := s.permuteScalarFields π
    let τ := routeBScalarAllocationMatchingPermEquiv s π σ
    let A := selectedPlaneOccurrenceFamily s
    let B := selectedPlaneOccurrenceFamily t
    diracWickContractionGraph B.blackVertex B.whiteVertex τ =
      diracWickContractionGraph A.blackVertex A.whiteVertex σ := by
  classical
  intro t τ A B
  let e := (s.scalarFieldCutSorts π).2.symm
  have h (i : Fin s.q) : B.blackVertex (τ (e i)) = A.blackVertex (σ i) ∧
      B.whiteVertex (e i) = A.whiteVertex i :=
    ⟨(routeB_scalarAllocation_permutedLine s π σ i).1,
      (routeB_scalarAllocation_permutedLine s π σ i).2.1⟩
  ext v w
  change (v ≠ w ∧ ∃ i, (B.blackVertex (τ i) = v ∧ B.whiteVertex i = w) ∨
      (B.blackVertex (τ i) = w ∧ B.whiteVertex i = v)) ↔
    (v ≠ w ∧ ∃ i, (A.blackVertex (σ i) = v ∧ A.whiteVertex i = w) ∨
      (A.blackVertex (σ i) = w ∧ A.whiteVertex i = v))
  constructor
  · rintro ⟨hne, i, hi⟩
    obtain ⟨l, rfl⟩ := e.surjective i
    exact ⟨hne, l, hi.imp
      (fun hh => ⟨(h l).1.symm.trans hh.1, (h l).2.symm.trans hh.2⟩)
      (fun hh => ⟨(h l).1.symm.trans hh.1, (h l).2.symm.trans hh.2⟩)⟩
  · rintro ⟨hne, i, hi⟩
    exact ⟨hne, e i, hi.imp
      (fun hh => ⟨(h i).1.trans hh.1, (h i).2.trans hh.2⟩)
      (fun hh => ⟨(h i).1.trans hh.1, (h i).2.trans hh.2⟩)⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
