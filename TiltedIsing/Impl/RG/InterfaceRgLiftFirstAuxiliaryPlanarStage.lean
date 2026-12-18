-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryLowerSorting
public import TiltedIsing.Impl.Sos.PlanarHistoryCarrier
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion
import TiltedIsing.Impl.Sos.AxisQuotientBridge

/-! # Finite planar representatives of the actual lift-first stage changes -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem finite_column_differences {σ τ : Cube → Bool}
    (hσ : HasVerticalEnds σ) (hτ : HasVerticalEnds τ) (x : Square) :
    {z : ℤ | σ (x.1, x.2, z) ≠ τ (x.1, x.2, z)}.Finite := by
  obtain ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ := hσ x
  obtain ⟨⟨l', hl'⟩, ⟨r', hr'⟩⟩ := hτ x
  refine (Set.finite_Icc (min l l') (max r r')).subset ?_
  intro z hz
  change σ (x.1, x.2, z) ≠ τ (x.1, x.2, z) at hz
  constructor
  · by_contra! h
    exact hz ((hl z (lt_of_lt_of_le h (min_le_left _ _))).trans
      (hl' z (lt_of_lt_of_le h (min_le_right _ _))).symm)
  · by_contra! h
    exact hz ((hr z (le_of_lt (lt_of_le_of_lt (le_max_left _ _) h))).trans
      (hr' z (le_of_lt (lt_of_le_of_lt (le_max_right _ _) h))).symm)

private theorem finite_changedCubeOrbits {L : Type} [AddCommGroup L] {G : L →+ Cube}
    (hno : CylNoVerticalPeriod G) (hfin : CylFiniteIndex G)
    {σ τ : Cube → Bool} (hσ : CylSurface G σ) (hτ : CylSurface G τ) :
    ((QuotientAddGroup.mk : Cube → Cube ⧸ G.range) '' {c | σ c ≠ τ c}).Finite := by
  let Q := cylQuotient G hno hfin
  let rep := quotientSiteRepresentative Q
  haveI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite _
  let V (v : TransverseQuotientSites Q) :=
    (fun z => (QuotientAddGroup.mk ((rep v).1, (rep v).2, z) : Cube ⧸ G.range)) ''
      {z : ℤ | σ ((rep v).1, (rep v).2, z) ≠ τ ((rep v).1, (rep v).2, z)}
  have hV : (⋃ v, V v).Finite := Set.finite_iUnion
    (fun v => (finite_column_differences hσ.2 hτ.2 (rep v)).image _)
  refine hV.subset ?_
  rintro _ ⟨c, hc, rfl⟩
  let x := axisPlanePoint 2 c
  let v : TransverseQuotientSites Q := QuotientAddGroup.mk x
  obtain ⟨p, hp⟩ := quotientRepresentative_period Q x
  obtain ⟨d, hd⟩ := p.property
  have h₁ : c.1 = (rep v).1 + (G d).1 := by
    have e := congrArg Prod.fst hp
    simpa [x, v, rep, ← hd, axisProjection, axisPlanePoint] using e
  have h₂ : c.2.1 = (rep v).2 + (G d).2.1 := by
    have e := congrArg Prod.snd hp
    simpa [x, v, rep, ← hd, axisProjection, axisPlanePoint] using e
  let c₀ := ((rep v).1, (rep v).2, (c - G d).2.2)
  have hc₀ : c₀ + G d = c := by ext <;> simp [c₀, h₁, h₂]
  refine Set.mem_iUnion.mpr ⟨v, (c - G d).2.2, ?_, ?_⟩
  · change σ c₀ ≠ τ c₀
    change σ c ≠ τ c at hc
    rwa [← hc₀, hσ.1, hτ.1] at hc
  · change (QuotientAddGroup.mk c₀ : Cube ⧸ G.range) = QuotientAddGroup.mk c
    exact QuotientAddGroup.eq_iff_sub_mem.mpr ⟨-d, by rw [map_neg, ← hc₀]; abel⟩

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "Λ" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). The lifted component has
-- trivial stabilizer. The support lies inside the pattern and the stage
-- is one of the actual three. Restriction to this component gives
-- precisely one representative of every changed cube orbit.
theorem auxiliaryLiftFirst_planarStage_changeBijOn
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (root : P.liftSupport) (htrivial : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (σ : Cube → Bool)
    (hσ : σ = X.history.lower.intermediate ∨ σ = X.history.lower.finalSurface ∨ σ = X.history.interface) :
    let q : Cube → Cube ⧸ (auxiliaryPeriodMap S).range := QuotientAddGroup.mk
    Set.BijOn q {c | IsWCube (P.liftComponent root) c ∧ σ c ≠ auxiliaryReference S c}
      (q '' {c | σ c ≠ auxiliaryReference S c}) := by
  intro q
  have per : CylPeriodic G σ := by
    rcases hσ with rfl | rfl | rfl
    · exact X.history.lower.intermediatePeriodic.1
    · exact X.history.lower.finalPeriodic.1
    · exact X.history.interfaceAdmissible.1
  refine ⟨fun x h => ⟨x, h.2, rfl⟩, ?_, ?_⟩
  · intro x hx y hy he
    obtain ⟨d, hd⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
    have hxy : y + G d = x := by
      change G d = x - y at hd
      rw [hd]
      abel
    have hv : hexTri x 0 = translateHex d.val (hexTri y 0) := by
      rw [← hxy, hexTri_translate, diagProj_matchingPeriodHom]
    have hs : d ∈ P.componentStabilizer root :=
      mem_componentStabilizer_of_meet P root d.property (hy.1 0) (hv ▸ hx.1 0)
    rw [htrivial, AddSubgroup.mem_bot] at hs
    simpa [hs] using hxy.symm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨d, hd⟩ := liftFirst_stageChange_lifts X P hP root hW σ hσ x hx
    refine ⟨x + G d, ⟨hd, ?_⟩, ?_⟩
    · change σ (x + G d) ≠ auxiliaryReference S (x + G d)
      rwa [per d x, auxiliaryReference_periodic S d x]
    · exact QuotientAddGroup.eq_iff_sub_mem.mpr ⟨d, by abel⟩

/-- In each actual stage, the planar restriction over one trivial-stabilizer
component changes finitely many cubes. -/
theorem auxiliaryLiftFirst_planarStage_changes_finite
    (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (root : P.liftSupport) (htrivial : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (σ : Cube → Bool)
    (hσ : σ = X.history.lower.intermediate ∨ σ = X.history.lower.finalSurface ∨ σ = X.history.interface) :
    {c | IsWCube (P.liftComponent root) c ∧ σ c ≠ auxiliaryReference S c}.Finite := by
  let q : Cube → Cube ⧸ (auxiliaryPeriodMap S).range := QuotientAddGroup.mk
  have hs : CylSurface G σ := by
    rcases hσ with rfl | rfl | rfl
    · exact X.history.lower.intermediatePeriodic
    · exact X.history.lower.finalPeriodic
    · exact ⟨X.history.interfaceAdmissible.1, X.history.interfaceAdmissible.2.1⟩
  have hf := finite_changedCubeOrbits (cylNoVerticalPeriod_auxiliary S h₃)
    (cylFiniteIndex_auxiliary S h₃) hs
    ⟨auxiliaryReference_periodic S, auxiliaryReference_hasVerticalEnds S h₃⟩
  have hb := auxiliaryLiftFirst_planarStage_changeBijOn X P hP root htrivial hW σ hσ
  apply Set.Finite.of_finite_image (f := q) _ hb.injOn
  exact hf.subset (by rintro _ ⟨x, hx, rfl⟩; exact hb.mapsTo hx)

/-- Restrict the changes of an actual stage to the chosen component and
apply them to a planar spin reference. The relative support is finite. -/
def auxiliaryLiftFirstPlanarStage
    (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (root : P.liftSupport) (htrivial : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (σ : Cube → Bool)
    (hσ : σ = X.history.lower.intermediate ∨ σ = X.history.lower.finalSurface ∨ σ = X.history.interface)
    (ψ : Cube → Bool) : SosFinitePlanarState ψ :=
  let D := {c | IsWCube (P.liftComponent root) c ∧ σ c ≠ auxiliaryReference S c}
  ⟨fun c => if c ∈ D then !ψ c else ψ c,
    (auxiliaryLiftFirst_planarStage_changes_finite X h₃ P hP root htrivial hW σ hσ).subset (by
      intro c hc
      by_contra hn
      exact hc (ite_eq_right hn))⟩

/-- The restricted planar state has exactly the chosen orbit representatives
as its changed cubes, including cancellations between the actual stages. -/
theorem auxiliaryLiftFirstPlanarStage_support
    (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (root : P.liftSupport) (htrivial : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (σ : Cube → Bool)
    (hσ : σ = X.history.lower.intermediate ∨ σ = X.history.lower.finalSurface ∨ σ = X.history.interface)
    (ψ : Cube → Bool) :
    {c | (auxiliaryLiftFirstPlanarStage X h₃ P hP root htrivial hW σ hσ ψ).val c ≠ ψ c} =
      {c | IsWCube (P.liftComponent root) c ∧ σ c ≠ auxiliaryReference S c} := by
  let D := {c | IsWCube (P.liftComponent root) c ∧ σ c ≠ auxiliaryReference S c}
  ext c
  change (if c ∈ D then !ψ c else ψ c) ≠ ψ c ↔ c ∈ D
  by_cases hc : c ∈ D <;> simp [hc]

end
end TiltedIsing.Impl.RG
