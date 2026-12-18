-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusReferenceTranslation
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstCylHistoryFootprintTranslation
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstCylOrbitRegroupTranslation
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryProjection
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryHistoryReadback
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty
import TiltedIsing.Impl.Interface.InterfaceTranslateProjection

/-! # Translation of actual matching-sector histories -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

private def transportHistory {Λ : Type} [AddCommGroup Λ]
    {P Q : Λ →+ Cube} {φ ψ : Cube → Bool}
    {hφ : IsMonotoneSurface φ} {hψ : IsMonotoneSurface ψ}
    (hp : P = Q) (h : φ = ψ) (X : CylCompleteHistory P φ hφ) :
    CylCompleteHistory Q ψ hψ := by
  subst Q
  subst ψ
  exact X

private theorem transportHistory_configurations {Λ : Type} [AddCommGroup Λ]
    {P Q : Λ →+ Cube} {φ ψ : Cube → Bool}
    {hφ : IsMonotoneSurface φ} {hψ : IsMonotoneSurface ψ}
    (hp : P = Q) (h : φ = ψ) (X : CylCompleteHistory P φ hφ) :
    let Y : CylCompleteHistory Q ψ hψ := transportHistory hp h X
    Y.lower.intermediate = X.lower.intermediate ∧ Y.lower.finalSurface = X.lower.finalSurface ∧
      Y.interface = X.interface := by
  subst Q
  subst ψ
  exact ⟨rfl, rfl, rfl⟩

private theorem transportHistory_stageTests {Λ : Type} [AddCommGroup Λ]
    {P Q : Λ →+ Cube} {φ ψ : Cube → Bool}
    {hφ : IsMonotoneSurface φ} {hψ : IsMonotoneSurface ψ}
    (hp : P = Q) (h : φ = ψ) (X : CylCompleteHistory P φ hφ) :
    let Y : CylCompleteHistory Q ψ hψ := transportHistory hp h X
    ((∀ d ∈ X.lower.outerDefects, PlaneNoBubble (axisRotatedConfig 0 d.configuration)) →
      ∀ d ∈ Y.lower.outerDefects, PlaneNoBubble (axisRotatedConfig 0 d.configuration)) ∧
    ((∀ d ∈ X.lower.innerDefects, PlaneNoBubble (axisRotatedConfig 1 d.configuration)) →
      ∀ d ∈ Y.lower.innerDefects, PlaneNoBubble (axisRotatedConfig 1 d.configuration)) ∧
    (X.verticalDefects = ∅ → Y.verticalDefects = ∅) := by
  subst Q
  subst ψ
  exact ⟨id, id, id⟩

variable {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
variable {M N : HoneycombTorusMatching (diagonalLattice n a b)}
local notation "S" => interfaceMatchingSectorOf n a b hn M
local notation "S'" => interfaceMatchingSectorOf n a b hn N

private theorem actualLowerEnds (X : AuxiliaryInterfaceHistory S) :
    (lozengeCount n a b M 0 ≠ 0 → HasFiberEnds 0 X.history.lower.intermediate) ∧
    (lozengeCount n a b M 1 ≠ 0 → HasFiberEnds 1 X.history.lower.finalSurface) := by
  constructor
  · intro h
    rw [X.history.lower.intermediateIsPatch]
    exact auxiliaryLiftFirst_patch_fiberEnds _ 0 X.history.lower.outerSeparated
      (auxiliaryReference_hasFiberEnds S 0 h) (X.outerStep.2 h).2
  · intro h
    rw [X.history.lower.finalIsPatch]
    exact auxiliaryLiftFirst_patch_fiberEnds _ 1 X.history.lower.innerSeparated
      (X.innerStep.2 h).2.1 (X.innerStep.2 h).2.2

private theorem actualOuterDefects (X : AuxiliaryInterfaceHistory S) :
    ∀ d ∈ X.history.lower.outerDefects, PlaneNoBubble (axisRotatedConfig 0 d.configuration) := by
  by_cases h : lozengeCount n a b M 0 = 0
  · rw [(auxiliaryHistory_inactiveDefects X).1 h]
    simp
  · exact (X.outerStep.2 h).2

private theorem actualInnerDefects (X : AuxiliaryInterfaceHistory S) :
    ∀ d ∈ X.history.lower.innerDefects, PlaneNoBubble (axisRotatedConfig 1 d.configuration) := by
  by_cases h : lozengeCount n a b M 1 = 0
  · rw [(auxiliaryHistory_inactiveDefects X).2 h]
    simp
  · exact (X.innerStep.2 h).2.2

-- Statement (Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Definition 4.3 [`def:rg-admissible`]).
-- For the actual sectors, equal period maps and orientation counts and
-- spatially translated references give an actual translated history.
-- The three spin configurations are transported at the same cube shift.
theorem auxiliaryLiftFirst_actualHistory_translate_of_reference (u : Cube)
    (hp : auxiliaryPeriodMap S = auxiliaryPeriodMap S')
    (href : physicalInterfaceCubeTranslate u (auxiliaryReference S) = auxiliaryReference S')
    (hcount : ∀ i, lozengeCount n a b M i = lozengeCount n a b N i)
    (X : AuxiliaryInterfaceHistory S) :
    ∃ Y : AuxiliaryInterfaceHistory S',
      Y.history.lower.intermediate = physicalInterfaceCubeTranslate u X.history.lower.intermediate ∧
      Y.history.lower.finalSurface = physicalInterfaceCubeTranslate u X.history.lower.finalSurface ∧
      Y.history.interface = physicalInterfaceCubeTranslate u X.history.interface := by
  have hout := actualOuterDefects hn X
  have hin := actualInnerDefects hn X
  have hends := actualLowerEnds hn X
  have eo : X.history.lower.intermediate = auxiliaryReference S ∨
      HasFiberEnds 0 X.history.lower.intermediate := by
    by_cases h : lozengeCount n a b M 0 = 0
    · exact Or.inl (X.outerStep.1 h)
    · exact Or.inr (hends.1 h)
  have ei : X.history.lower.finalSurface = X.history.lower.intermediate ∨
      HasFiberEnds 1 X.history.lower.finalSurface := by
    by_cases h : lozengeCount n a b M 1 = 0
    · exact Or.inl (X.innerStep.1 h)
    · exact Or.inr (hends.2 h)
  let Z := auxiliaryLiftFirst_translateCompleteHistory u X.history hout hin eo ei
  let Y : CylCompleteHistory (auxiliaryPeriodMap S') (auxiliaryReference S')
      (auxiliaryReference_isMonotone S') := transportHistory hp href Z
  have hy := transportHistory_configurations
    (hψ := auxiliaryReference_isMonotone S') hp href Z
  have ht := transportHistory_stageTests
    (hψ := auxiliaryReference_isMonotone S') hp href Z
  change Y.lower.intermediate = physicalInterfaceCubeTranslate u X.history.lower.intermediate ∧
    Y.lower.finalSurface = physicalInterfaceCubeTranslate u X.history.lower.finalSurface ∧
    Y.interface = physicalInterfaceCubeTranslate u X.history.interface at hy
  refine ⟨⟨Y, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, hy⟩
  · intro h
    change lozengeCount n a b N 0 = 0 at h
    rw [← hcount 0] at h
    rw [hy.1, X.outerStep.1 h, href]
  · intro h
    change lozengeCount n a b N 0 ≠ 0 at h
    rw [← hcount 0] at h
    refine ⟨?_, ht.1 ?_⟩
    · rw [hy.1, auxiliaryLiftFirst_tetris_interfaceTranslate u (hends.1 h), (X.outerStep.2 h).1, href]
    · exact fun d hd => ((auxiliaryLiftFirst_translateDefectFamily_valid _ 0 u hout
        X.history.lower.outerSupportsNonempty X.history.lower.outerSeparated).1 d hd).2
  · intro h
    change lozengeCount n a b N 1 = 0 at h
    rw [← hcount 1] at h
    rw [hy.2.1, hy.1, X.innerStep.1 h]
  · intro h
    change lozengeCount n a b N 1 ≠ 0 at h
    rw [← hcount 1] at h
    refine ⟨?_, ?_, ht.2.1 ?_⟩
    · rw [hy.2.1, hy.1, auxiliaryLiftFirst_tetris_interfaceTranslate u (hends.2 h), (X.innerStep.2 h).1]
    · rw [hy.1]
      exact auxiliaryLiftFirst_fiberEnds_translate u (X.innerStep.2 h).2.1
    · exact fun d hd => ((auxiliaryLiftFirst_translateDefectFamily_valid _ 1 u hin
        X.history.lower.innerSupportsNonempty X.history.lower.innerSeparated).1 d hd).2
  · intro h
    change lozengeCount n a b N 2 = 0 at h
    rw [← hcount 2] at h
    apply ht.2.2
    let hv (d : CylAxisDefect (auxiliaryPeriodMap S) 2 X.history.lower.finalSurface)
        (_ : d ∈ X.history.verticalDefects) : PlaneNoBubble (axisRotatedConfig 2 d.configuration) :=
      d.periodicBubbleFree.2
    change auxiliaryLiftFirst_translateDefectFamily _ 2 u hv = ∅
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨d₀, hd₀, _, _⟩ := (auxiliaryLiftFirst_mem_translateDefectFamily _ 2 u hv d).mp hd
    rw [X.verticalIdentityOfInactive h] at hd₀
    exact Finset.notMem_empty _ hd₀

private theorem cubeTranslate_neg_cancel (u : Cube) (σ : Cube → Bool) :
    physicalInterfaceCubeTranslate (-u) (physicalInterfaceCubeTranslate u σ) = σ := by
  funext c
  change σ (c - -u - u) = σ c
  rw [sub_neg_eq_add, add_sub_cancel_right]

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Definition 4.3 [`def:rg-admissible`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- On translating a torus matching, there is one anchored cube shift and
-- an equivalence of the actual auxiliary histories over the two matchings.
-- The direction of the shift is the direction of the translated tiles.
theorem auxiliaryLiftFirst_torusHistory_translate (t : HexCoord)
    (M : HoneycombTorusMatching (diagonalLattice n a b)) :
    let N := auxiliaryLiftFirstTranslateTorusMatching t M
    let source := interfaceMatchingSectorOf n a b hn M
    let target := interfaceMatchingSectorOf n a b hn N
    ∃ u : Cube, diagProj u = sortingTranslation t ∧
      ∃ hp : auxiliaryPeriodMap source = auxiliaryPeriodMap target,
      physicalInterfaceCubeTranslate u (auxiliaryReference source) = auxiliaryReference target ∧
      ∃ E : AuxiliaryInterfaceHistory source ≃ AuxiliaryInterfaceHistory target,
        ∀ X,
          (E X).history.lower.intermediate =
            physicalInterfaceCubeTranslate u X.history.lower.intermediate ∧
          (E X).history.lower.finalSurface =
            physicalInterfaceCubeTranslate u X.history.lower.finalSurface ∧
          (E X).history.interface = physicalInterfaceCubeTranslate u X.history.interface ∧
          (E X).history.excess = X.history.excess ∧
          auxiliaryLiftFirstTriangleWindow (E X) =
            interfaceTranslateHexSet (sortingTranslation t) (auxiliaryLiftFirstTriangleWindow X) ∧
          ∃ G : cylLiftFirstInterfaceBaseOverlapGraph X.history.lower X.history.verticalDefects ≃g
              cylLiftFirstInterfaceBaseOverlapGraph (E X).history.lower (E X).history.verticalDefects,
            (∀ (keep : AuxiliaryLiftFirstBaseComponent X → Prop),
              let keep' := fun C => keep (G.connectedComponentEquiv.symm C)
              cylLiftFirstInterfaceRestrictedInterface (E X).history keep' =
                physicalInterfaceCubeTranslate u (cylLiftFirstInterfaceRestrictedInterface X.history keep)) ∧
            (∀ C, auxiliaryLiftFirstExpandedFootprint (E X) (G.connectedComponentEquiv C) =
              (auxiliaryLiftFirstExpandedFootprint X C).map
                (auxiliaryLiftFirst_cylFaceTranslation hp u).toEmbedding) ∧
            auxiliaryLiftFirstExpandedComponents (E X) =
              (auxiliaryLiftFirstExpandedComponents X).map
                (Finset.mapEmbedding G.connectedComponentEquiv.toEmbedding).toEmbedding := by
  dsimp only
  let N := auxiliaryLiftFirstTranslateTorusMatching t M
  let source := interfaceMatchingSectorOf n a b hn M
  let target := interfaceMatchingSectorOf n a b hn N
  obtain ⟨v, hv, hr, hp⟩ := auxiliaryLiftFirst_torusReference_translate hn t M
  let u := -v
  have hu : diagProj u = sortingTranslation t := by
    have h := congrArg Neg.neg hv
    simpa [u, diagProj, sub_eq_add_neg, add_comm] using h
  have href : physicalInterfaceCubeTranslate u (auxiliaryReference source) = auxiliaryReference target := by
    funext c
    simpa [u, physicalInterfaceCubeTranslate] using (hr c).symm
  have hrinv : physicalInterfaceCubeTranslate (-u) (auxiliaryReference target) = auxiliaryReference source := by
    rw [← href, cubeTranslate_neg_cancel]
  have hct (i : Fin 3) : lozengeCount n a b M i = lozengeCount n a b N i :=
    (auxiliaryLiftFirst_lozengeCount_translate hn t M i).symm
  let forward := auxiliaryLiftFirst_actualHistory_translate_of_reference hn u hp.symm href hct
  let backward := auxiliaryLiftFirst_actualHistory_translate_of_reference hn (-u) hp hrinv
    (fun i => (hct i).symm)
  let f : AuxiliaryInterfaceHistory source → AuxiliaryInterfaceHistory target :=
    fun X => Classical.choose (forward X)
  let g : AuxiliaryInterfaceHistory target → AuxiliaryInterfaceHistory source :=
    fun Y => Classical.choose (backward Y)
  have hf (X) := Classical.choose_spec (forward X)
  have hg (Y) := Classical.choose_spec (backward Y)
  refine ⟨u, hu, hp.symm, href, ⟨f, g, ?_, ?_⟩, ?_⟩
  · intro X
    apply auxiliaryHistory_interface_injective source
    change (g (f X)).history.interface = X.history.interface
    rw [(hg (f X)).2.2, (hf X).2.2, cubeTranslate_neg_cancel]
  · intro Y
    apply auxiliaryHistory_interface_injective target
    change (f (g Y)).history.interface = Y.history.interface
    rw [(hf (g Y)).2.2, (hg Y).2.2]
    simpa only [neg_neg] using cubeTranslate_neg_cancel (-u) Y.history.interface
  · intro X
    have ht := hf X
    refine ⟨ht.1, ht.2.1, ht.2.2, ?_, ?_⟩
    · have hI : (f X).history.interface = physicalInterfaceCubeTranslate u X.history.interface := ht.2.2
      change (cylEnergy (auxiliaryPeriodMap target) (f X).history.interface : ℝ) -
          cylEnergy (auxiliaryPeriodMap target) (auxiliaryReference target) =
        (cylEnergy (auxiliaryPeriodMap source) X.history.interface : ℝ) -
          cylEnergy (auxiliaryPeriodMap source) (auxiliaryReference source)
      have energy (σ : Cube → Bool) : cylEnergy (auxiliaryPeriodMap target)
          (physicalInterfaceCubeTranslate u σ) = cylEnergy (auxiliaryPeriodMap source) σ :=
        (auxiliaryLiftFirst_cylEnergy_translate (auxiliaryPeriodMap target) u σ).trans
          (congrArg (fun Q => cylEnergy Q σ) hp)
      rw [hI, ← href, energy, energy]
    · obtain ⟨G, _, hsubset, hexp⟩ := auxiliaryLiftFirst_baseGraphIso_of_translation u
        hp.symm href X.history (f X).history ht.1 ht.2.1 ht.2.2
        (actualOuterDefects hn X) (actualInnerDefects hn X)
      refine ⟨?_, G, fun keep => (hsubset keep).2.2, ?_⟩
      · change auxiliaryLiftFirstTriangleWindow (f X) =
          interfaceTranslateHexSet (sortingTranslation t) (auxiliaryLiftFirstTriangleWindow X)
        rw [← hu]
        have projected (C : AuxiliaryLiftFirstBaseComponent X) :=
          (congrArg projectedFootprintTriangleSupport (hexp C)).trans
            (projectedFootprintTriangleSupport_translate _ u)
        unfold auxiliaryLiftFirstTriangleWindow
        ext q
        constructor
        · intro hq
          obtain ⟨C', hC'⟩ := Set.mem_iUnion.mp hq
          obtain ⟨C, rfl⟩ := G.connectedComponentEquiv.surjective C'
          obtain ⟨v, hv, rfl⟩ := (Set.ext_iff.mp (projected C) q).mp hC'
          exact ⟨v, Set.mem_iUnion.mpr ⟨C, hv⟩, rfl⟩
        · rintro ⟨v, hv, rfl⟩
          obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hv
          apply Set.mem_iUnion.mpr
          exact ⟨G.connectedComponentEquiv C,
            (Set.ext_iff.mp (projected C) (translateHex (diagProj u) v)).mpr ⟨v, hC, rfl⟩⟩
      · exact auxiliaryLiftFirstExpandedComponents_translate_of_footprints hn X (f X)
          G.connectedComponentEquiv hp.symm u hexp

-- Statement (Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Definition 4.3 [`def:rg-admissible`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
-- An actual normalized block is a history whose expanded components
-- form one group. Translation preserves that test, all orbit faces,
-- the spin configuration and the energy excess of the block.
theorem auxiliaryLiftFirst_torusNormalizedBlock_translate (t : HexCoord)
    (M : HoneycombTorusMatching (diagonalLattice n a b)) :
    let target := interfaceMatchingSectorOf n a b hn (auxiliaryLiftFirstTranslateTorusMatching t M)
    let source := interfaceMatchingSectorOf n a b hn M
    ∃ u : Cube, diagProj u = sortingTranslation t ∧
      ∃ hp : auxiliaryPeriodMap source = auxiliaryPeriodMap target,
      physicalInterfaceCubeTranslate u (auxiliaryReference source) = auxiliaryReference target ∧
      ∃ E : AuxiliaryLiftFirstNormalizedBlock source ≃ AuxiliaryLiftFirstNormalizedBlock target,
        ∀ B, (E B).val.history.interface = physicalInterfaceCubeTranslate u B.val.history.interface ∧
          (E B).val.history.excess = B.val.history.excess ∧
          auxiliaryLiftFirstTriangleWindow (E B).val =
            interfaceTranslateHexSet (sortingTranslation t) (auxiliaryLiftFirstTriangleWindow B.val) ∧
          auxiliaryLiftFirstExpandedFaces (E B).val =
            (auxiliaryLiftFirstExpandedFaces B.val).map
              (auxiliaryLiftFirst_cylFaceTranslation hp u).toEmbedding := by
  dsimp only
  obtain ⟨u, hu, hp, href, E, hE⟩ := auxiliaryLiftFirst_torusHistory_translate hn t M
  have normalized (X) :
      auxiliaryLiftFirstExpandedComponents X = {Finset.univ} ↔
        auxiliaryLiftFirstExpandedComponents (E X) = {Finset.univ} := by
    obtain ⟨G, _, _, h⟩ := (hE X).2.2.2.2.2
    let e := G.connectedComponentEquiv.toEmbedding
    rw [h]
    have hu : ({Finset.univ} : Finset (Finset (AuxiliaryLiftFirstBaseComponent X))).map
        (Finset.mapEmbedding e).toEmbedding = {Finset.univ} := by
      rw [Finset.map_singleton]
      change {(Finset.univ : Finset (AuxiliaryLiftFirstBaseComponent X)).map e} = {Finset.univ}
      rw [Finset.map_univ_equiv]
    rw [← hu]
    exact ⟨fun h => congrArg _ h, fun h => Finset.map_injective _ h⟩
  refine ⟨u, hu, hp, href, E.subtypeEquiv normalized, ?_⟩
  intro B
  obtain ⟨G, _, mapFoot, _⟩ := (hE B.val).2.2.2.2.2
  let e := G.connectedComponentEquiv
  let face := auxiliaryLiftFirst_cylFaceTranslation hp u
  refine ⟨(hE B.val).2.2.1, (hE B.val).2.2.2.1, (hE B.val).2.2.2.2.1, ?_⟩
  change auxiliaryLiftFirstExpandedFaces (E B.val) =
    (auxiliaryLiftFirstExpandedFaces B.val).map face.toEmbedding
  apply Finset.ext
  intro q'
  unfold auxiliaryLiftFirstExpandedFaces
  constructor
  · intro hq''
    obtain ⟨C', _, hq'⟩ := Finset.mem_biUnion.mp hq''
    obtain ⟨C, rfl⟩ := e.surjective C'
    change q' ∈ auxiliaryLiftFirstExpandedFootprint (E B.val) (G.connectedComponentEquiv C) at hq'
    rw [mapFoot C] at hq'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hq'
    exact Finset.mem_map.mpr ⟨q, Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ _, hq⟩, rfl⟩
  · intro hq'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hq'
    obtain ⟨C, _, hC⟩ := Finset.mem_biUnion.mp hq
    refine Finset.mem_biUnion.mpr ⟨e C, Finset.mem_univ _, ?_⟩
    change face q ∈ auxiliaryLiftFirstExpandedFootprint (E B.val) (G.connectedComponentEquiv C)
    rw [mapFoot C]
    exact Finset.mem_map_of_mem _ hC

end
end TiltedIsing.Impl.RG
