-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistorySector
public import TiltedIsing.Impl.Interface.ProjectionFiniteFlux
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryRestrictedFaces
import TiltedIsing.Impl.Interface.InterfacePerturbedCylReplacementPatch

/-! # Signed relative area on the matching cylinder -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector}

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "Cₛ" => (Cube ⧸ (AddMonoidHom.range (auxiliaryPeriodMap S)))
local notation "R" => auxiliaryReference S

/-- The spin of an auxiliary surface on its own cube quotient. -/
def auxiliaryStageQuotientSpin (σ : Cube → Bool) (q : Cₛ) : Bool := σ q.out

/-- Periodicity makes the descended spin equal to the spin on every lift. -/
theorem auxiliaryStageQuotientSpin_mk {σ : Cube → Bool} (hσ : CylPeriodic Pₛ σ) (c : Cube) :
    auxiliaryStageQuotientSpin (S := S) σ (QuotientAddGroup.mk c) = σ c := by
  let d := (QuotientAddGroup.mk c : Cₛ).out
  obtain ⟨t, ht⟩ := QuotientAddGroup.eq_iff_sub_mem.mp
    (QuotientAddGroup.out_eq' (QuotientAddGroup.mk c : Cₛ))
  have hd : c + Pₛ t = d := by
    change Pₛ t = d - c at ht
    rw [ht]
    abel
  have hp := hσ t c
  rw [hd] at hp
  exact hp

/-- Direction-labelled steps on the cube quotient of the matching. -/
def auxiliaryQuotientStep (j : Fin 3) : Cₛ :=
  QuotientAddGroup.mk (TiltedIsing.unitVec j)

private theorem auxiliaryQuotientDisagreement_finite
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    {σ : Cube → Bool} (hσ : CylPeriodic Pₛ σ) (he : HasVerticalEnds σ) :
    {q : Cₛ | auxiliaryStageQuotientSpin (S := S) σ q ≠ auxiliaryStageQuotientSpin (S := S) R q}.Finite := by
  let Q := cylQuotient Pₛ (cylNoVerticalPeriod_auxiliary S hS) (cylFiniteIndex_auxiliary S hS)
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  let r := quotientSiteRepresentative Q
  let line (v : TransverseQuotientSites Q) (z : ℤ) : Cube := ((r v).1, (r v).2, z)
  have hf (v : TransverseQuotientSites Q) :
      {z : ℤ | σ (line v z) ≠ R (line v z)}.Finite := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := he (r v)
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := auxiliaryReference_hasVerticalEnds S hS (r v)
    apply (Set.finite_Ico (min a a') (max b b')).subset
    intro z hz
    have h : σ (line v z) ≠ R (line v z) := hz
    constructor
    · by_contra hn
      exact h ((ha z (by omega)).trans (ha' z (by omega)).symm)
    · by_contra hn
      exact h ((hb z (by omega)).trans (hb' z (by omega)).symm)
  apply (Set.finite_iUnion (fun v : TransverseQuotientSites Q =>
    (hf v).image (fun z => (QuotientAddGroup.mk (line v z) : Cₛ)))).subset
  intro q hq
  have hq' : auxiliaryStageQuotientSpin (S := S) σ q ≠ auxiliaryStageQuotientSpin (S := S) R q := hq
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
  let x := axisPlanePoint 2 c
  let v : TransverseQuotientSites Q := QuotientAddGroup.mk x
  obtain ⟨p, hp⟩ := quotientRepresentative_period Q x
  obtain ⟨t, ht⟩ := p.property
  have hproj : axisProjection 2 (Pₛ t) = p.val := ht
  let d := c - Pₛ t
  have hd : line v d.2.2 = d := by
    have hx := congrArg Prod.fst hp
    have hy := congrArg Prod.snd hp
    have htx := congrArg Prod.fst hproj
    have hty := congrArg Prod.snd hproj
    change c.1 = (r v).1 + p.val.1 at hx
    change c.2.1 = (r v).2 + p.val.2 at hy
    change (Pₛ t).1 = p.val.1 at htx
    change (Pₛ t).2.1 = p.val.2 at hty
    ext
    · simp [line, d, hx, htx]
    · simp [line, d, hy, hty]
    · rfl
  have horbit : (QuotientAddGroup.mk d : Cₛ) = QuotientAddGroup.mk c := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change c - Pₛ t - c ∈ (auxiliaryPeriodMap S).range
    rw [show c - Pₛ t - c = Pₛ (-t) by rw [map_neg]; abel]
    exact ⟨-t, rfl⟩
  apply Set.mem_iUnion.mpr
  refine ⟨v, d.2.2, ?_, ?_⟩
  · change σ (line v d.2.2) ≠ R (line v d.2.2)
    rw [hd, ← auxiliaryStageQuotientSpin_mk hσ,
      ← auxiliaryStageQuotientSpin_mk (auxiliaryReference_periodic S), horbit]
    exact hq'
  · change (QuotientAddGroup.mk (line v d.2.2) : Cₛ) = QuotientAddGroup.mk c
    rw [hd, horbit]

private theorem auxiliaryQuotientFlux
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    {σ : Cube → Bool} (hσ : CylPeriodic Pₛ σ) (he : HasVerticalEnds σ) :
    (cylEnergy Pₛ σ : ℤ) - cylEnergy Pₛ R =
      2 * (directedNegativeFaces (auxiliaryQuotientStep (S := S))
        (auxiliaryStageQuotientSpin (S := S) σ)).ncard := by
  let step := auxiliaryQuotientStep (S := S)
  let occ := auxiliaryStageQuotientSpin (S := S)
  let faces (τ : Cube → Bool) := {b : Cₛ × Fin 3 | occ τ b.1 ≠ occ τ (b.1 + step b.2)}
  have hfaces {τ : Cube → Bool} (hτ : CylPeriodic Pₛ τ) :
      faces τ = (fun b : Bond => ((QuotientAddGroup.mk b.1 : Cₛ), b.2)) ''
        {b : Bond | τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2)} := by
    ext ⟨q, i⟩
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hmk (d : Cube) (j : Fin 3) :
        (QuotientAddGroup.mk d, j) ∈ faces τ ↔ τ d ≠ τ (d + TiltedIsing.unitVec j) := by
      change occ τ (QuotientAddGroup.mk d) ≠ occ τ (QuotientAddGroup.mk d + step j) ↔ _
      simp only [occ, step, auxiliaryQuotientStep, ← QuotientAddGroup.mk_add,
        auxiliaryStageQuotientSpin_mk hτ]
    constructor
    · intro h
      exact ⟨(c, i), (hmk c i).mp h, rfl⟩
    · rintro ⟨⟨d, j⟩, h, heq⟩
      rw [← heq]
      exact (hmk d j).mpr h
  let f (τ : Cube → Bool) (b : Cₛ × Fin 3) := if b ∈ faces τ then (1 : ℤ) else 0
  have hsupp {τ : Cube → Bool} : Function.support (f τ) = faces τ := by
    ext b
    by_cases h : b ∈ faces τ <;> simp [f, h, Function.mem_support]
  have hfin {τ : Cube → Bool} (hp : CylPeriodic Pₛ τ) (hend : HasVerticalEnds τ) :
      Function.HasFiniteSupport (f τ) := by
    rw [Function.HasFiniteSupport, hsupp, hfaces hp,
      cylBondOrbits_eq (cylNoVerticalPeriod_auxiliary S hS) (cylFiniteIndex_auxiliary S hS) hp]
    exact (cylParamBonds_finite hend).image _
  have hsum {τ : Cube → Bool} (hp : CylPeriodic Pₛ τ)
      (hend : HasVerticalEnds τ) : (∑ᶠ b, f τ b) = cylEnergy Pₛ τ := by
    have hf : (faces τ).Finite := hsupp ▸ hfin hp hend
    rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset)]
    · change (∑ b ∈ hf.toFinset, if b ∈ faces τ then (1 : ℤ) else 0) = _
      have h1 : (∑ b ∈ hf.toFinset, if b ∈ faces τ then (1 : ℤ) else 0) =
          ∑ _b ∈ hf.toFinset, (1 : ℤ) :=
        Finset.sum_congr rfl (fun b hb => ite_eq_left (hf.mem_toFinset.mp hb))
      rw [h1]
      calc
        _ = (hf.toFinset.card : ℤ) := by simp
        _ = _ := by
          rw [← Set.ncard_eq_toFinset_card _ hf, hfaces hp]
          rfl
    · rw [hsupp, hf.coe_toFinset]
  have hmono (q : Cₛ) (i : Fin 3) : occ R (q + step i) = true → occ R q = true := by
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
    simp only [occ, step, auxiliaryQuotientStep, ← QuotientAddGroup.mk_add,
      auxiliaryStageQuotientSpin_mk (auxiliaryReference_periodic S)]
    intro hc
    simpa only [add_sub_cancel_right] using
      matchingSurface_monotone S.planeMatching (c + TiltedIsing.unitVec i) i hc
  have hp := auxiliaryReference_periodic S
  have hr := auxiliaryReference_hasVerticalEnds S hS
  have hf := finiteRelativeFlux_eq_twice_negative step (occ σ) (occ R)
    (auxiliaryQuotientDisagreement_finite hS hσ he) hmono
  change (∑ᶠ b, (f σ b - f R b)) = _ at hf
  rwa [finsum_sub_distrib (hfin hσ he) (hfin hp hr), hsum hσ he, hsum hp hr] at hf

/-- In each stage of an actual active auxiliary history, excess is twice
the number of negative plaquette orbits on the matching's cylinder
(the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
theorem auxiliaryHistory_stageExcess_eq_twice_negative
    (X : AuxiliaryInterfaceHistory S)
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) :
    ∀ σ ∈ ({X.history.lower.intermediate, X.history.lower.finalSurface, X.history.interface} :
        Set (Cube → Bool)),
      (cylEnergy Pₛ σ : ℤ) - cylEnergy Pₛ R =
        2 * (directedNegativeFaces (auxiliaryQuotientStep (S := S))
          (auxiliaryStageQuotientSpin (S := S) σ)).ncard := by
  intro σ hσ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl | rfl
  · exact auxiliaryQuotientFlux hS X.history.lower.intermediatePeriodic.1
      X.history.lower.intermediatePeriodic.2
  · exact auxiliaryQuotientFlux hS X.history.lower.finalPeriodic.1
      X.history.lower.finalPeriodic.2
  · exact auxiliaryQuotientFlux hS X.history.interfaceAdmissible.1
      X.history.interfaceAdmissible.2.1

end
end TiltedIsing.Impl.Interface
