-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedScalarAllocationFieldPermute
public import TiltedIsing.Impl.Reference.PlaneInputPhase

/-! # Momentum transport under local field permutations in a scalar allocation -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- A field permutation moves the two endpoints of each Wick line and their
momenta together. The ordered source momenta stay in their original slots. -/
theorem routeB_scalarAllocation_permutedMomentum
    {m : ℕ} (s : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))
    (π : ∀ v, Equiv.Perm (Fin (s.fields v))) (σ : Equiv.Perm (Fin s.q))
    (p : Fin s.q → ReferenceSamplingPlane) (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane)
    (v : Fin (s.r+1)) :
    let t := s.permuteScalarFields π
    let e := (s.scalarFieldCutSorts π).2.symm
    let τ := routeBScalarAllocationMatchingPermEquiv s π σ
    planeLegMomentum t.pick t.sourceSlots τ (p ∘ e.symm) κ v ∘ Sum.map (π v) id =
      planeLegMomentum s.pick s.sourceSlots σ p κ v := by
  intro t e τ
  funext x
  rcases x with l | l
  · let i := s.pick.symm ⟨v, l⟩
    have hOld : s.pick i = ⟨v, l⟩ := s.pick.apply_symm_apply _
    cases hi : i with
    | inl b =>
      let k := σ.symm b
      have hBlack := (routeB_scalarAllocationMatchingPermEquiv_slots s π σ k).2
      change t.pick (.inl (τ (e k))) =
        Equiv.sigmaCongrRight π (s.pick (.inl (σ k))) at hBlack
      rw [show σ k = b from σ.apply_symm_apply _, ← hi, hOld] at hBlack
      have hNew : t.pick.symm ⟨v, π v l⟩ = .inl (τ (e k)) :=
        (t.pick.symm_apply_eq).mpr hBlack.symm
      change Sum.elim _ _ (t.pick.symm ⟨v, π v l⟩) = Sum.elim _ _ i
      rw [hNew, hi]
      change p (e.symm (τ.symm (τ (e k)))) = p k
      exact (congrArg (fun i : Fin t.q => p (e.symm i)) (τ.symm_apply_apply (e k))).trans
        (congrArg p (e.symm_apply_apply k))
    | inr w =>
      rcases w with k | k
      · have hWhite := (routeB_scalarAllocationMatchingPermEquiv_slots s π σ k).1
        change t.pick (.inr (.inl (e k))) =
          Equiv.sigmaCongrRight π (s.pick (.inr (.inl k))) at hWhite
        rw [← hi, hOld] at hWhite
        have hNew : t.pick.symm ⟨v, π v l⟩ = .inr (.inl (e k)) :=
          (t.pick.symm_apply_eq).mpr hWhite.symm
        change Sum.elim _ _ (t.pick.symm ⟨v, π v l⟩) = Sum.elim _ _ i
        rw [hNew, hi]
        change -p (e.symm (e k)) = -p k
        rw [e.symm_apply_apply]
      · exact k.elim0
  · rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
