-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarInverse
import TiltedIsing.Impl.Interface.InterfacePerturbedCylSectorGlue

/-! # Periodized planar stages are cylindrical surfaces -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
  TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The active cylindrical reference has vertical ends. Applying a
finite planar change to all period sheets preserves those ends. -/
private theorem periodizedStage_surface (S : InterfaceMatchingSector)
    (h₃ : AuxiliarySectorVerticalActive S) {ψ : Cube → Bool} (σ : SosFinitePlanarState ψ) :
    let G := auxiliaryPeriodMap S
    let ρ := auxiliaryReference S
    CylSurface G (auxiliaryLiftFirstPeriodizeStage G ρ ψ σ) := by
  intro G ρ
  let A := auxiliaryLiftFirstPeriodizeStage G ρ ψ σ
  let q : Cube → Cube ⧸ G.range := QuotientAddGroup.mk
  let D := q '' {c | σ.val c ≠ ψ c}
  have hD : D.Finite := σ.property.image q
  refine ⟨auxiliaryLiftFirst_periodizeStage_periodic_of_periodic G (auxiliaryReference_periodic S) σ, ?_⟩
  intro x
  let zq (z : ℤ) := q (x.1, x.2, z)
  have inj : Function.Injective zq := by
    intro u v h
    obtain ⟨d, hd⟩ := QuotientAddGroup.eq_iff_sub_mem.mp h
    have hproj : axisProjection 2 (G d) = 0 := by
      rw [hd]
      simp [axisProjection, axisPlanePoint]
    have hz := congrArg (fun c : Cube => c.2.2)
      (hd.symm.trans (cylNoVerticalPeriod_auxiliary S h₃ d hproj))
    exact sub_eq_zero.mp (by simpa using hz)
  let E := zq ⁻¹' D
  have hE : E.Finite := hD.preimage inj.injOn
  have outside {z : ℤ} (hz : z ∉ E) : A (x.1, x.2, z) = ρ (x.1, x.2, z) := ite_eq_right hz
  obtain ⟨⟨lo, hlo⟩, ⟨hi, hhi⟩⟩ := auxiliaryReference_hasVerticalEnds S h₃ x
  obtain ⟨l, hl⟩ := hE.bddBelow
  obtain ⟨r, hr⟩ := hE.bddAbove
  refine ⟨⟨min l lo, ?_⟩, ⟨max (r + 1) hi, ?_⟩⟩
  · intro z hz
    exact (outside (fun he => (not_le.mpr (hz.trans_le (min_le_left _ _))) (hl he))).trans
      (hlo z (hz.trans_le (min_le_right _ _)))
  · intro z hz
    have hze : z ∉ E := by
      intro he
      have hmin := (le_max_left (r + 1) hi).trans hz
      have hmax := hr he
      omega
    exact (outside hze).trans (hhi z ((le_max_right _ _).trans hz))

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- Reverse periodization of an actual finite planar history has periodic
-- spins and the correct vertical ends in each of its three stages of any
-- vertically active destination matching.
theorem auxiliaryLiftFirst_planarHistory_periodized_surfaces
    (S : InterfaceMatchingSector) (h₃ : AuxiliarySectorVerticalActive S)
    {φ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ) :
    let G := auxiliaryPeriodMap S
    let ρ := auxiliaryReference S
    CylSurface G (auxiliaryLiftFirstPeriodizeStage G ρ φ.spin H.lower.intermediate) ∧
      CylSurface G (auxiliaryLiftFirstPeriodizeStage G ρ φ.spin H.lower.finalState) ∧
      CylSurface G (auxiliaryLiftFirstPeriodizeStage G ρ φ.spin ⟨H.interface.val, H.interface_relative_finite⟩) :=
  ⟨periodizedStage_surface S h₃ H.lower.intermediate,
    periodizedStage_surface S h₃ H.lower.finalState,
    periodizedStage_surface S h₃ ⟨H.interface.val, H.interface_relative_finite⟩⟩

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- For an actual planar history supported over the embedded lift, each
-- periodized stage reads back the planar spins on all incident cubes.
theorem auxiliaryLiftFirst_planarHistory_periodized_trace {S : InterfaceMatchingSector}
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    {φ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory φ)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c)
    (hH : ∀ c, H.lower.intermediate.val c ≠ φ.spin c ∨
      H.lower.finalState.val c ≠ φ.spin c ∨ H.interface.val c ≠ φ.spin c →
      IsWCube (P.liftComponent root) c) :
    let G := auxiliaryPeriodMap S
    let ρ := auxiliaryReference S
    ∀ c, MeetsW (P.liftComponent root) c →
      auxiliaryLiftFirstPeriodizeStage G ρ φ.spin H.lower.intermediate c = H.lower.intermediate.val c ∧
      auxiliaryLiftFirstPeriodizeStage G ρ φ.spin H.lower.finalState c = H.lower.finalState.val c ∧
      auxiliaryLiftFirstPeriodizeStage G ρ φ.spin ⟨H.interface.val, H.interface_relative_finite⟩ c =
        H.interface.val c := by
  intro G ρ c hc
  exact ⟨auxiliaryLiftFirst_periodizeStage_trace_of_sheet P root ht _ hφ
      (fun d hd => hH d (Or.inl hd)) c hc,
    auxiliaryLiftFirst_periodizeStage_trace_of_sheet P root ht _ hφ
      (fun d hd => hH d (Or.inr (Or.inl hd))) c hc,
    auxiliaryLiftFirst_periodizeStage_trace_of_sheet P root ht ⟨H.interface.val, H.interface_relative_finite⟩ hφ
      (fun d hd => hH d (Or.inr (Or.inr hd))) c hc⟩

end
end TiltedIsing.Impl.RG
