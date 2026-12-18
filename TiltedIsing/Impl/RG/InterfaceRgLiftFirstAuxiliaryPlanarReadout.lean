-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarStage
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarReference
import TiltedIsing.Impl.Sos.SmallLocalityStateEquiv
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLift
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockBondCopy
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion

/-! # The actual planar spin trace of the three stages on an embedded lift -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder TiltedIsing.Impl.Ising.ContourTransferRegion
open scoped Classical
noncomputable section

private theorem stageBondChange_endpoint {φ σ : Cube → Bool} {added : Bool} {q : Bond}
    (h : auxiliaryStageBondChange φ σ added q) :
    σ q.1 ≠ φ q.1 ∨ σ (q.1 + TiltedIsing.unitVec q.2) ≠ φ (q.1 + TiltedIsing.unitVec q.2) := by
  by_contra! he
  have he' : IsReferencePlaquette σ q ↔ IsReferencePlaquette φ q := by
    unfold IsReferencePlaquette
    rw [he.1, he.2]
  cases added
  · exact Bool.noConfusion (h.2.mp (he'.mpr (h.1.mpr rfl)))
  · exact Bool.noConfusion (h.1.mp (he'.mp (h.2.mpr rfl)))

private theorem stageBondChange_period {L : Type} [AddCommGroup L] {G : L →+ Cube}
    {φ σ : Cube → Bool} (hφ : CylPeriodic G φ) (hσ : CylPeriodic G σ)
    (added : Bool) (q : Bond) (d : L) :
    auxiliaryStageBondChange φ σ added (interfaceTranslateBond (G d) q) ↔
      auxiliaryStageBondChange φ σ added q := by
  unfold auxiliaryStageBondChange IsReferencePlaquette interfaceTranslateBond
  dsimp only
  rw [add_right_comm q.1 (G d), hφ, hφ, hσ, hσ]

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "Λ" => diagonalLattice S.n S.Θ₁ S.Θ₂

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). The actual three stages
-- are restricted to the same proper reference over one connected lift
-- with trivial stabilizer. Every spin on the lifted window is preserved,
-- and each restricted stage has finite differences and proper end fibers.
/-- All three actual stages have finite planar spin representatives on
one proper continuation, with exact spin agreement at the lifted pattern. -/
theorem auxiliaryLiftFirst_planarStageTrace
    (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (root : P.liftSupport) (htrivial : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport) :
    ∃ φ : PlanarFootprintReference,
      (∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c) ∧
      ∀ (σ : Cube → Bool),
        (σ = X.history.lower.intermediate ∨ σ = X.history.lower.finalSurface ∨ σ = X.history.interface) →
        ∃ τ : SosFinitePlanarState φ.spin,
          (∀ c, MeetsW (P.liftComponent root) c → τ.val c = σ c) ∧
          (∀ i : Fin 3, HasFiberEnds i τ.val) ∧
          {c | τ.val c ≠ φ.spin c} =
            {c | IsWCube (P.liftComponent root) c ∧ σ c ≠ auxiliaryReference S c} := by
  obtain ⟨φ, hφ⟩ := auxiliaryLiftFirst_exists_planarReference_on_component S P root htrivial
  refine ⟨φ, hφ, fun σ hσ => ?_⟩
  let W := P.liftComponent root
  let τ := auxiliaryLiftFirstPlanarStage X h₃ P hP root htrivial hW σ hσ φ.spin
  have hτ := auxiliaryLiftFirstPlanarStage_support X h₃ P hP root htrivial hW σ hσ φ.spin
  refine ⟨τ, ?_, ?_, hτ⟩
  · intro c hmeet
    have hφc := hφ c hmeet
    by_cases hc : σ c = auxiliaryReference S c
    · have hn : ¬ (IsWCube W c ∧ σ c ≠ auxiliaryReference S c) := fun h => h.2 hc
      change (if IsWCube W c ∧ σ c ≠ auxiliaryReference S c then !φ.spin c else φ.spin c) = σ c
      rw [ite_eq_right hn, hφc, hc]
    · obtain ⟨j, hj⟩ := hmeet
      have hcW : IsWCube W c :=
        hexTri_all_mem_of_one (fun _ _ hv hu ha => liftComponent_closed P root hv hu ha) c
          (fun k => hW (auxiliaryLiftFirst_stageChange_in_window X σ hσ c hc
            (hexTri_mem_projection c k))) hj
      change (if IsWCube W c ∧ σ c ≠ auxiliaryReference S c then !φ.spin c else φ.spin c) = σ c
      rw [ite_eq_left (And.intro hcW hc), hφc]
      cases ha : auxiliaryReference S c <;> cases hs : σ c <;> simp_all
  · intro i
    exact sosSmallLocality_finiteChange_hasFiberEnds φ.spin τ.val
      {c | τ.val c ≠ φ.spin c} τ.property (fun c hc => not_ne_iff.mp hc) i (φ.ends i)

/-- Restriction of the three actual states to an already chosen proper
planar continuation of the lifted reference patch. -/
theorem auxiliaryLiftFirst_planarStageTrace_of_reference_agreement
    (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (root : P.liftSupport) (htrivial : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (φ : PlanarFootprintReference)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c) :
    ∀ (σ : Cube → Bool),
        (σ = X.history.lower.intermediate ∨ σ = X.history.lower.finalSurface ∨ σ = X.history.interface) →
        ∃ τ : SosFinitePlanarState φ.spin,
          (∀ c, MeetsW (P.liftComponent root) c → τ.val c = σ c) ∧
          (∀ i : Fin 3, HasFiberEnds i τ.val) ∧
          {c | τ.val c ≠ φ.spin c} =
            {c | IsWCube (P.liftComponent root) c ∧ σ c ≠ auxiliaryReference S c} := by
  intro σ hσ
  let W := P.liftComponent root
  let τ := auxiliaryLiftFirstPlanarStage X h₃ P hP root htrivial hW σ hσ φ.spin
  have hτ := auxiliaryLiftFirstPlanarStage_support X h₃ P hP root htrivial hW σ hσ φ.spin
  refine ⟨τ, ?_, ?_, hτ⟩
  · intro c hmeet
    have hφc := hφ c hmeet
    by_cases hc : σ c = auxiliaryReference S c
    · have hn : ¬ (IsWCube W c ∧ σ c ≠ auxiliaryReference S c) := fun h => h.2 hc
      change (if IsWCube W c ∧ σ c ≠ auxiliaryReference S c then !φ.spin c else φ.spin c) = σ c
      rw [ite_eq_right hn, hφc, hc]
    · obtain ⟨j, hj⟩ := hmeet
      have hcW : IsWCube W c :=
        hexTri_all_mem_of_one (fun _ _ hv hu ha => liftComponent_closed P root hv hu ha) c
          (fun k => hW (auxiliaryLiftFirst_stageChange_in_window X σ hσ c hc
            (hexTri_mem_projection c k))) hj
      change (if IsWCube W c ∧ σ c ≠ auxiliaryReference S c then !φ.spin c else φ.spin c) = σ c
      rw [ite_eq_left (And.intro hcW hc), hφc]
      cases ha : auxiliaryReference S c <;> cases hs : σ c <;> simp_all
  · intro i
    exact sosSmallLocality_finiteChange_hasFiberEnds φ.spin τ.val
      {c | τ.val c ≠ φ.spin c} τ.property (fun c hc => not_ne_iff.mp hc) i (φ.ends i)

private theorem planarStage_bonds_bijOn
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (root : P.liftSupport) (htrivial : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (σ : Cube → Bool)
    (hσ : σ = X.history.lower.intermediate ∨ σ = X.history.lower.finalSurface ∨ σ = X.history.interface)
    (φ τ : Cube → Bool)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ c = auxiliaryReference S c)
    (hτ : ∀ c, MeetsW (P.liftComponent root) c → τ c = σ c)
    (hchange : {c | τ c ≠ φ c} =
      {c | IsWCube (P.liftComponent root) c ∧ σ c ≠ auxiliaryReference S c})
    (added : Bool) :
    let q := project (auxiliaryPeriodMap S).range
    Set.BijOn q {b | auxiliaryStageBondChange φ τ added b}
      (q '' {b | auxiliaryStageBondChange (auxiliaryReference S) σ added b}) := by
  intro q
  let W := P.liftComponent root
  let G := auxiliaryPeriodMap S
  have per : CylPeriodic G σ := by
    rcases hσ with rfl | rfl | rfl
    · exact X.history.lower.intermediatePeriodic.1
    · exact X.history.lower.finalPeriodic.1
    · exact X.history.interfaceAdmissible.1
  have agrees (b : Bond) (hb : IsWBond W b) :
      auxiliaryStageBondChange φ τ added b ↔
        auxiliaryStageBondChange (auxiliaryReference S) σ added b := by
    obtain ⟨hl, hr⟩ := meetsW_of_face hb
    unfold auxiliaryStageBondChange IsReferencePlaquette
    rw [hφ _ hl, hτ _ hl, hφ _ hr, hτ _ hr]
  have supported (c : Cube) (hc : τ c ≠ φ c) : IsWCube W c := by
    have hm : c ∈ {c | τ c ≠ φ c} := hc
    rw [hchange] at hm
    exact hm.1
  have carried (b : Bond) (hb : auxiliaryStageBondChange φ τ added b) : IsWBond W b := by
    rcases stageBondChange_endpoint hb with h | h
    · exact isWBond_of_isWCube (supported _ h) b.2
    · exact isWBond_of_isWCube_succ b.2 (supported _ h)
  refine ⟨fun b hb => ⟨b, (agrees b (carried b hb)).mp hb, rfl⟩, ?_, ?_⟩
  · intro b hb c hc he
    obtain ⟨_, ⟨d, rfl⟩, hbc⟩ := project_eq_iff_translate.mp he
    obtain ⟨v, hv⟩ := projectedPlaquetteTriangles_nonempty c
    have hvt : translateHex d.val v ∈ (projectedPlaquetteTriangles b : Set HexVertex) := by
      rw [hbc, projectedPlaquetteTriangles_translateBond, diagProj_matchingPeriodHom]
      exact ⟨v, hv, rfl⟩
    have hd : d ∈ P.componentStabilizer root :=
      mem_componentStabilizer_of_meet P root d.property (carried c hc v hv) (carried b hb _ hvt)
    rw [htrivial, AddSubgroup.mem_bot] at hd
    simpa [hd, interfaceTranslateBond] using hbc
  · rintro _ ⟨b, hb, rfl⟩
    have placed : ∃ d : Λ, IsWBond W (interfaceTranslateBond (G d) b) := by
      rcases stageBondChange_endpoint hb with h | h
      · obtain ⟨d, hd⟩ := liftFirst_stageChange_lifts X P hP root hW σ hσ b.1 h
        exact ⟨d, isWBond_of_isWCube hd b.2⟩
      · obtain ⟨d, hd⟩ := liftFirst_stageChange_lifts X P hP root hW σ hσ
          (b.1 + TiltedIsing.unitVec b.2) h
        refine ⟨d, isWBond_of_isWCube_succ b.2 ?_⟩
        change IsWCube W (b.1 + G d + TiltedIsing.unitVec b.2)
        rwa [add_right_comm]
    obtain ⟨d, hd⟩ := placed
    exact ⟨_, (agrees _ hd).mpr ((stageBondChange_period (auxiliaryReference_periodic S)
      per added b d).mpr hb), project_interfaceTranslateBond_of_mem (L := G.range) ⟨d, rfl⟩ b⟩

/-- The exact changed-cube certificate on a chosen planar continuation
gives the added and removed bond orbits of that very stage. -/
theorem auxiliaryLiftFirst_planarStage_bonds_bijOn_of_trace
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (root : P.liftSupport) (htrivial : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (σ : Cube → Bool)
    (hσ : σ = X.history.lower.intermediate ∨ σ = X.history.lower.finalSurface ∨ σ = X.history.interface)
    (φ τ : Cube → Bool)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ c = auxiliaryReference S c)
    (hτ : ∀ c, MeetsW (P.liftComponent root) c → τ c = σ c)
    (hchange : {c | τ c ≠ φ c} =
      {c | IsWCube (P.liftComponent root) c ∧ σ c ≠ auxiliaryReference S c})
    (added : Bool) :
    let q := project (auxiliaryPeriodMap S).range
    Set.BijOn q {b | auxiliaryStageBondChange φ τ added b}
      (q '' {b | auxiliaryStageBondChange (auxiliaryReference S) σ added b}) :=
  planarStage_bonds_bijOn X P hP root htrivial hW σ hσ φ τ hφ hτ hchange added

/-- Restricting an actual stage preserves each of its retained directional orders. -/
theorem auxiliaryLiftFirstPlanarStage_antitone {W : Set HexVertex} (φ : PlanarFootprintReference)
    (σ τ : Cube → Bool) (hagrees : ∀ c, MeetsW W c → τ c = σ c)
    (hsupp : ∀ c, τ c ≠ φ.spin c → IsWCube W c)
    (i : Fin 3) (hσ : AntitoneIn i σ) :
    AntitoneIn i τ := by
  intro c
  have he : stepCube c i = c + TiltedIsing.unitVec i := by
    fin_cases i <;> rcases c with ⟨x, y, z⟩ <;>
      simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec, Prod.add_def]
  have useSource (h : IsWBond W (c, i)) : τ (stepCube c i) ≤ τ c := by
    obtain ⟨hl, hr⟩ := meetsW_of_face h
    rw [hagrees _ hl, he, hagrees _ hr, ← he]
    exact hσ c
  by_cases hl : τ c = φ.spin c
  · by_cases hr : τ (stepCube c i) = φ.spin (stepCube c i)
    · rw [hl, hr]
      exact antitoneIn_of_isMonotoneSurface (isMonotoneSurface_of_monotone3 φ.monotone) i c
    · exact useSource (isWBond_of_isWCube_succ i (he ▸ hsupp _ hr))
  · exact useSource (isWBond_of_isWCube (hsupp _ hl) i)

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). One common proper
-- planar continuation serves the three stage traces. For each actual
-- stage, the projection of added bonds and of removed bonds is bijective
-- onto the corresponding cylinder orbits.
theorem auxiliaryLiftFirst_planarStageTrace_with_bonds
    (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (root : P.liftSupport) (htrivial : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport) :
    ∃ φ : PlanarFootprintReference,
      (∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c) ∧
      ∀ (σ : Cube → Bool),
        (σ = X.history.lower.intermediate ∨ σ = X.history.lower.finalSurface ∨ σ = X.history.interface) →
        ∃ τ : SosFinitePlanarState φ.spin,
          (∀ c, MeetsW (P.liftComponent root) c → τ.val c = σ c) ∧
          (∀ i : Fin 3, HasFiberEnds i τ.val) ∧
          (∀ i : Fin 3, AntitoneIn i σ → AntitoneIn i τ.val) ∧
          (∀ added : Bool, let q := project (auxiliaryPeriodMap S).range
            Set.BijOn q {b | auxiliaryStageBondChange φ.spin τ.val added b}
              (q '' {b | auxiliaryStageBondChange (auxiliaryReference S) σ added b})) := by
  obtain ⟨φ, hφ, lift⟩ := auxiliaryLiftFirst_planarStageTrace X h₃ P hP root htrivial hW
  refine ⟨φ, hφ, fun σ hσ => ?_⟩
  obtain ⟨τ, hτ, ends, hchange⟩ := lift σ hσ
  have hsupp (c : Cube) (hc : τ.val c ≠ φ.spin c) : IsWCube (P.liftComponent root) c := by
    have hm : c ∈ {c | τ.val c ≠ φ.spin c} := hc
    rw [hchange] at hm
    exact hm.1
  exact ⟨τ, hτ, ends, auxiliaryLiftFirstPlanarStage_antitone φ σ τ.val hτ hsupp,
    planarStage_bonds_bijOn X P hP root htrivial hW σ hσ φ.spin τ.val hφ hτ hchange⟩

end
end TiltedIsing.Impl.RG
