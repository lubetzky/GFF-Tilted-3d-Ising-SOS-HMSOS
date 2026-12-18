-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryProjectionNegative
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryProjectionFlux
public import TiltedIsing.Impl.Interface.QuotientCrossingCarrier
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliarySelectedHistory
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPrimitiveBounds
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryLowerCover
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryBudget

/-! # Counting the new triangle and tile orbits of revised base components -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector}

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "Cₛ" => (Cube ⧸ (AddMonoidHom.range (auxiliaryPeriodMap S)))
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "ref" => auxiliaryReference S

private theorem auxiliaryQuotientPlaquetteTriangles_eq (c d : Cube) (j : Fin 3)
    (h : (QuotientAddGroup.mk c : Cₛ) = QuotientAddGroup.mk d) :
    quotientPlaquetteTriangles (n := S.n) (Θ₁ := S.Θ₁) (Θ₂ := S.Θ₂) (c, j) =
      quotientPlaquetteTriangles (d, j) := by
  obtain ⟨u, hu⟩ := QuotientAddGroup.eq_iff_sub_mem.mp h
  have hproj : diagProj c - diagProj d ∈ L := by
    have he : diagonalProjection (Pₛ u) = diagonalProjection c - diagonalProjection d := by
      rw [hu, map_sub]
    rw [matchingPeriodHom_projection] at he
    exact he ▸ u.property
  have hb : quotientHex L (plaquetteEdge c j).1 = quotientHex L (plaquetteEdge d j).1 := by
    apply (quotientHex_eq_iff _ _ _).mpr
    constructor
    · convert hproj using 1
      fin_cases j <;> simp [plaquetteEdge, blackVertex] <;> abel
    · fin_cases j <;> rfl
  have hw : quotientHex L (plaquetteEdge c j).2 = quotientHex L (plaquetteEdge d j).2 := by
    apply (quotientHex_eq_iff _ _ _).mpr
    constructor
    · convert hproj using 1
      fin_cases j <;> simp [plaquetteEdge, whiteVertex] <;> abel
    · fin_cases j <;> rfl
  simp only [quotientPlaquetteTriangles, hb, hw]

private def auxiliaryQuotientPlaquetteTriangles (b : Cₛ × Fin 3) :
    Finset (QuotientHexVertex L) :=
  quotientPlaquetteTriangles (b.1.out, b.2)

private theorem auxiliaryQuotientPlaquetteTriangles_mk (b : Bond) :
    auxiliaryQuotientPlaquetteTriangles (S := S) (QuotientAddGroup.mk b.1, b.2) =
      quotientPlaquetteTriangles b :=
  auxiliaryQuotientPlaquetteTriangles_eq _ _ _ (QuotientAddGroup.out_eq' _)

private theorem auxiliaryStageNegativeFaces_finite
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    {σ : Cube → Bool} (hper : CylPeriodic Pₛ σ) (he : HasVerticalEnds σ) :
    (directedNegativeFaces (auxiliaryQuotientStep (S := S))
      (auxiliaryStageQuotientSpin (S := S) σ)).Finite := by
  apply ((auxiliaryInterfacePlaquettes_finite S hS hper he).preimage
    (auxiliaryBondOrbitEquiv S).injective.injOn).subset
  intro b hb
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective b.1
  rcases b with ⟨q, j⟩
  dsimp only at hc
  subst q
  change auxiliaryStageQuotientSpin (S := S) σ (QuotientAddGroup.mk c) = false ∧
    auxiliaryStageQuotientSpin (S := S) σ (QuotientAddGroup.mk c +
      auxiliaryQuotientStep (S := S) j) = true at hb
  simp only [auxiliaryQuotientStep, ← QuotientAddGroup.mk_add, auxiliaryStageQuotientSpin_mk hper] at hb
  exact ⟨(c, j), by simp [hb.1, hb.2], rfl⟩

/-- The newly projected triangle orbits of one isolated auxiliary stage are
bounded by its actual relative excess. The old pattern is read on the same
matching cylinder as the isolated history (Lemma 3.29 [`lem:interface-perturbed-projection-excess`]; the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem auxiliaryLiftFirst_isolatedStageProjectionBound
    (X : AuxiliaryInterfaceHistory S)
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (B : (cylLiftFirstInterfaceBaseOverlapGraph X.history.lower X.history.verticalDefects).ConnectedComponent) :
    let H := X.history.lower
    let F := X.history.verticalDefects
    let keep := fun D => D = B
    ∀ σ ∈ ({cylLiftFirstInterfaceRestrictedIntermediate H F keep,
      cylLiftFirstInterfaceRestrictedOutput H F keep, cylLiftFirstInterfaceRestrictedInterface X.history keep} :
      Set (Cube → Bool)),
      (((quotientHex L '' projectCubeSet {c | σ c ≠ ref c}) \
        (quotientHex L '' projectedFootprintTriangleSupport
          (cylLiftFirstInterfaceBaseFootprintComponents H F B).1)).ncard : ℤ) ≤
        (cylEnergy Pₛ σ : ℤ) - cylEnergy Pₛ ref := by
  intro H F keep σ hσ
  let Y := auxiliaryLiftFirstRestrictedHistory X keep hS
  have hy : σ ∈ ({Y.history.lower.intermediate, Y.history.lower.finalSurface, Y.history.interface} :
      Set (Cube → Bool)) := hσ
  have hperEnds : CylPeriodic Pₛ σ ∧ HasVerticalEnds σ := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact Y.history.lower.intermediatePeriodic
    · exact Y.history.lower.finalPeriodic
    · exact ⟨Y.history.interfaceAdmissible.1, Y.history.interfaceAdmissible.2.1⟩
  let N := directedNegativeFaces (auxiliaryQuotientStep (S := S))
    (auxiliaryStageQuotientSpin (S := S) σ)
  have hN : N.Finite := auxiliaryStageNegativeFaces_finite hS hperEnds.1 hperEnds.2
  let T := hN.toFinset.biUnion (auxiliaryQuotientPlaquetteTriangles (S := S))
  have hsub : (quotientHex L '' projectCubeSet {c | σ c ≠ ref c}) \
      (quotientHex L '' projectedFootprintTriangleSupport
        (cylLiftFirstInterfaceBaseFootprintComponents H F B).1) ⊆ (T : Set _) := by
    rintro _ ⟨⟨v, hv, rfl⟩, hn⟩
    have hn' : v ∉ projectedFootprintTriangleSupport (cylLiftFirstInterfaceBaseFootprintComponents H F B).1 :=
      fun h => hn (Set.mem_image_of_mem _ h)
    obtain ⟨b, hb, htri⟩ := auxiliaryLiftFirst_isolatedProjectedChanges_subset_negativeFaces X hS B
      σ hσ ⟨hv, hn'⟩
    change σ b.1 = false ∧ σ (b.1 + TiltedIsing.unitVec b.2) = true at hb
    have hneg : (QuotientAddGroup.mk b.1, b.2) ∈ N := by
      change auxiliaryStageQuotientSpin (S := S) σ (QuotientAddGroup.mk b.1) = false ∧
        auxiliaryStageQuotientSpin (S := S) σ (QuotientAddGroup.mk b.1 +
          auxiliaryQuotientStep (S := S) b.2) = true
      simpa only [auxiliaryQuotientStep, ← QuotientAddGroup.mk_add,
        auxiliaryStageQuotientSpin_mk hperEnds.1] using hb
    apply Finset.mem_biUnion.mpr
    refine ⟨_, hN.mem_toFinset.mpr hneg, ?_⟩
    rw [auxiliaryQuotientPlaquetteTriangles_mk]
    have hv' : v = (plaquetteEdge b.1 b.2).1 ∨ v = (plaquetteEdge b.1 b.2).2 := by
      simpa [projectedPlaquetteTriangles] using htri
    rcases hv' with rfl | rfl <;> simp [quotientPlaquetteTriangles]
  have hcount : T.card ≤ 2 * N.ncard := by
    calc
      _ ≤ ∑ b ∈ hN.toFinset, (auxiliaryQuotientPlaquetteTriangles (S := S) b).card :=
        Finset.card_biUnion_le
      _ = _ := by
        simp [auxiliaryQuotientPlaquetteTriangles, quotientPlaquetteTriangles_card,
          Set.ncard_eq_toFinset_card _ hN, Nat.mul_comm]
  have hc := (Set.ncard_le_ncard hsub T.finite_toSet).trans
    (by simpa only [Set.ncard_coe_finset] using hcount)
  rw [auxiliaryHistory_stageExcess_eq_twice_negative Y hS σ hy]
  exact_mod_cast hc

private theorem auxiliaryHistory_stageEnergy_mono (X : AuxiliaryInterfaceHistory S)
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2) :
    cylEnergy Pₛ X.history.lower.intermediate ≤ cylEnergy Pₛ X.history.lower.finalSurface ∧
      cylEnergy Pₛ X.history.lower.finalSurface ≤ cylEnergy Pₛ X.history.interface := by
  let H := X.history.lower
  let F := X.history.verticalDefects
  have hi := cylFamilyEnergyAdd_or_empty
    (lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 1 ≠ 0)
    (P := Pₛ) (i := 1) (R := H.intermediate) (fun ha =>
      cylFamilyEnergyAdd_of (cylRotNoVerticalPeriod_auxiliary S 1 (Nat.pos_of_ne_zero ha))
        (cylRotFiniteIndex_auxiliary S 1 (Nat.pos_of_ne_zero ha))
        H.intermediatePeriodic.1 (X.innerStep.2 ha).2.1
        (antitoneIn1_of_hmsosSurface H.intermediateHmsos))
    H.innerDefects H.innerSeparated H.innerSupportsNonempty
    (fun ha => (X.innerStep.2 ha).2.2)
    (fun ha => (auxiliaryHistory_inactiveDefects X).2 (not_ne_iff.mp ha))
  rw [← H.finalIsPatch] at hi
  have hv := cylVerticalFamily_energy (cylNoVerticalPeriod_auxiliary S hS)
    (cylFiniteIndex_auxiliary S hS) H.finalPeriodic.1 H.finalPeriodic.2 H.finalSos F
    X.history.verticalNonempty X.history.verticalSeparated
  rw [← X.history.interfaceIsPatch] at hv
  constructor
  · have hn : 0 ≤ (cylEnergy Pₛ H.finalSurface : ℝ) - cylEnergy Pₛ H.intermediate := by
      rw [hi]
      apply Finset.sum_nonneg
      intro d hd
      obtain ⟨I, hI, _⟩ := auxiliaryHistory_innerFootprint_indices_energy X ⟨d, hd⟩
      change (I.card : ℝ) ≤ 38 * ((cylEnergy Pₛ d.configuration : ℝ) -
        cylEnergy Pₛ H.intermediate) at hI
      linarith [Nat.cast_nonneg (α := ℝ) I.card]
    exact_mod_cast sub_nonneg.mp hn
  · have hn : 0 ≤ (cylEnergy Pₛ X.history.interface : ℝ) - cylEnergy Pₛ H.finalSurface := by
      rw [hv]
      apply Finset.sum_nonneg
      intro d hd
      obtain ⟨I, hI, _⟩ := auxiliaryHistory_verticalFootprint_indices_energy X ⟨d, hd⟩
      change (I.card : ℝ) ≤ 38 * ((cylEnergy Pₛ d.configuration : ℝ) -
        cylEnergy Pₛ H.finalSurface) at hI
      linarith [Nat.cast_nonneg (α := ℝ) I.card]
    exact_mod_cast sub_nonneg.mp hn

/-- The union of all three isolated-stage projections contains at most three
times the actual isolated history excess in new triangle orbits
(the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/
theorem auxiliaryLiftFirst_isolatedProjectedUnionBound
    (X : AuxiliaryInterfaceHistory S)
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (B : (cylLiftFirstInterfaceBaseOverlapGraph X.history.lower X.history.verticalDefects).ConnectedComponent) :
    let H := X.history.lower
    let F := X.history.verticalDefects
    let keep := fun D => D = B
    let old := quotientHex L '' projectedFootprintTriangleSupport
      (cylLiftFirstInterfaceBaseFootprintComponents H F B).1
    let triangles := fun σ => quotientHex L '' projectCubeSet {c | σ c ≠ ref c}
    ((((triangles (cylLiftFirstInterfaceRestrictedIntermediate H F keep) ∪
        triangles (cylLiftFirstInterfaceRestrictedOutput H F keep) ∪
        triangles (cylLiftFirstInterfaceRestrictedInterface X.history keep)) \ old).ncard : ℝ)) ≤
      3 * (auxiliaryLiftFirstRestrictedHistory X keep hS).history.excess := by
  intro H F keep old triangles
  let A := cylLiftFirstInterfaceRestrictedIntermediate H F keep
  let D := cylLiftFirstInterfaceRestrictedOutput H F keep
  let I := cylLiftFirstInterfaceRestrictedInterface X.history keep
  let Y := auxiliaryLiftFirstRestrictedHistory X keep hS
  change ((((triangles A ∪ triangles D ∪ triangles I) \ old).ncard : ℕ) : ℝ) ≤ 3 * Y.history.excess
  rw [Set.union_sdiff_distrib, Set.union_sdiff_distrib]
  have hstage := auxiliaryLiftFirst_isolatedStageProjectionBound X hS B
  have ha : ((triangles A \ old).ncard : ℤ) ≤ (cylEnergy Pₛ A : ℤ) - cylEnergy Pₛ ref :=
    hstage A (Set.mem_insert _ _)
  have hd : ((triangles D \ old).ncard : ℤ) ≤ (cylEnergy Pₛ D : ℤ) - cylEnergy Pₛ ref :=
    hstage D (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hi : ((triangles I \ old).ncard : ℤ) ≤ (cylEnergy Pₛ I : ℤ) - cylEnergy Pₛ ref :=
    hstage I (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hm : cylEnergy Pₛ A ≤ cylEnergy Pₛ D ∧ cylEnergy Pₛ D ≤ cylEnergy Pₛ I :=
    auxiliaryHistory_stageEnergy_mono Y hS
  have hcard := (Set.ncard_union_le
    ((triangles A \ old) ∪ (triangles D \ old)) (triangles I \ old)).trans
      (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
  have hcardR := (show (_ : ℝ) ≤ _ from Nat.cast_le.mpr hcard)
  push_cast at hcardR
  have haR := (show (_ : ℝ) ≤ _ from Int.cast_le.mpr ha)
  have hdR := (show (_ : ℝ) ≤ _ from Int.cast_le.mpr hd)
  have hiR := (show (_ : ℝ) ≤ _ from Int.cast_le.mpr hi)
  push_cast at haR hdR hiR
  change _ ≤ 3 * ((cylEnergy Pₛ I : ℝ) - cylEnergy Pₛ ref)
  linarith [(Nat.cast_le.mpr hm.1 : (cylEnergy Pₛ A : ℝ) ≤ cylEnergy Pₛ D),
    (Nat.cast_le.mpr hm.2 : (cylEnergy Pₛ D : ℝ) ≤ cylEnergy Pₛ I)]

private theorem auxiliaryMate_triangleOrbit_eq {v w : HexVertex}
    (h : quotientHex L v = quotientHex L w) :
    quotientHex L (S.planeMatching.mate v) = quotientHex L (S.planeMatching.mate w) := by
  obtain ⟨hp, hc⟩ := (quotientHex_eq_iff _ _ _).mp h
  let t := v.1 - w.1
  have he : v = translateHex t w := by
    apply Prod.ext
    · change v.1 = w.1 + (v.1 - w.1)
      abel
    · exact hc
  rw [he, S.planeMatching.mate_translate t hp]
  apply (quotientHex_eq_iff _ _ _).mpr
  constructor
  · change (S.planeMatching.mate w).1 + t - (S.planeMatching.mate w).1 ∈ L
    rwa [add_sub_cancel_left]
  · rfl

private theorem auxiliaryReferenceFaceOrbit_eq_of_triangleOrbit
    {q r : OrientedReferenceFace}
    (hq : q ∈ orientedReferenceFaces ref) (hr : r ∈ orientedReferenceFaces ref)
    {v w : HexVertex} (hv : v ∈ projectedPlaquetteTriangles q.1)
    (hw : w ∈ projectedPlaquetteTriangles r.1) (he : quotientHex L v = quotientHex L w) :
    cylOrientedFace Pₛ q = cylOrientedFace Pₛ r := by
  let m := S.planeMatching
  obtain ⟨hqTrue, hqSurf⟩ := orientedReferenceFace_positive_of_monotone ref
    (auxiliaryReference_isMonotone S) q hq
  obtain ⟨hrTrue, hrSurf⟩ := orientedReferenceFace_positive_of_monotone ref
    (auxiliaryReference_isMonotone S) r hr
  obtain ⟨p, hpj, hpc⟩ := matchingSurface_face m q.1.1 q.1.2 hqSurf
  obtain ⟨u, huj, huc⟩ := matchingSurface_face m r.1.1 r.1.2 hrSurf
  have hpEdge : plaquetteEdge q.1.1 q.1.2 = (blackVertex p, m.mate (blackVertex p)) := by
    rw [hpc, ← hpj, matchingFaceCube_edge]
  have huEdge : plaquetteEdge r.1.1 r.1.2 = (blackVertex u, m.mate (blackVertex u)) := by
    rw [huc, ← huj, matchingFaceCube_edge]
  have hcolor (x : HexCoord) : (m.mate (blackVertex x)).2 = false := by
    obtain ⟨j, hj⟩ := (honeycomb_adj_black_iff x _).mp (m.adjacent (blackVertex x))
    exact congrArg Prod.snd hj.symm
  have hv' : v = blackVertex p ∨ v = m.mate (blackVertex p) := by
    simpa [projectedPlaquetteTriangles, hpEdge] using hv
  have hw' : w = blackVertex u ∨ w = m.mate (blackVertex u) := by
    simpa [projectedPlaquetteTriangles, huEdge] using hw
  have hb : quotientHex L (blackVertex p) = quotientHex L (blackVertex u) := by
    rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl
    · exact he
    · have hc := ((quotientHex_eq_iff _ _ _).mp he).2
      change true = (m.mate (blackVertex u)).2 at hc
      rw [hcolor u] at hc
      cases hc
    · have hc := ((quotientHex_eq_iff _ _ _).mp he).2
      change (m.mate (blackVertex p)).2 = true at hc
      rw [hcolor p] at hc
      cases hc
    · have hm := auxiliaryMate_triangleOrbit_eq (S := S) he
      rwa [S.planeMatching.involutive (blackVertex p), S.planeMatching.involutive (blackVertex u)] at hm
  have hdiff : p - u ∈ L := ((quotientHex_eq_iff _ _ _).mp hb).1
  let t : L := ⟨p - u, hdiff⟩
  have hp : u + t.val = p := by
    change u + (p - u) = p
    abel
  have hc : q.1.1 = r.1.1 + Pₛ t := by
    rw [hpc, huc, ← hp, matchingFaceCube_translate]
  have hj : q.1.2 = r.1.2 := by
    rw [← hpj, ← huj, ← hp]
    exact m.choice_translate t.val t.property (blackVertex u)
  apply Prod.ext
  · apply Prod.ext
    · apply QuotientAddGroup.eq_iff_sub_mem.mpr
      change q.1.1 - r.1.1 ∈ (auxiliaryPeriodMap S).range
      rw [hc, add_sub_cancel_left]
      exact ⟨t, rfl⟩
    · exact hj
  · exact hqTrue.trans hrTrue.symm

private theorem auxiliaryClosure_added_ncard_le (Q : Set OrientedReferenceFace)
    (hQ : Q ⊆ orientedReferenceFaces ref) (A : Set HexVertex) :
    ((cylOrientedFace Pₛ '' interfaceReferenceTilingClosure ref A) \
      (cylOrientedFace Pₛ '' Q)).ncard ≤
      ((quotientHex L '' A) \ (quotientHex L '' projectedFootprintTriangleSupport Q)).ncard := by
  let W := (cylOrientedFace Pₛ '' interfaceReferenceTilingClosure ref A) \ (cylOrientedFace Pₛ '' Q)
  let V := (quotientHex L '' A) \ (quotientHex L '' projectedFootprintTriangleSupport Q)
  have hw (q : CylOrientedFace Pₛ) (hq : q ∈ W) :
      ∃ r : OrientedReferenceFace, ∃ v : HexVertex,
        r ∈ orientedReferenceFaces ref ∧ cylOrientedFace Pₛ r = q ∧
          v ∈ projectedPlaquetteTriangles r.1 ∧ quotientHex L v ∈ V := by
    obtain ⟨⟨r, ⟨hr, v, hv, hA⟩, rfl⟩, hn⟩ := hq
    refine ⟨r, v, hr, rfl, hv, ⟨⟨v, hA, rfl⟩, ?_⟩⟩
    rintro ⟨w, ⟨d, hd, hwd⟩, he⟩
    exact hn ⟨d, hd,
      auxiliaryReferenceFaceOrbit_eq_of_triangleOrbit (hQ hd) hr
        (by simpa [projectedPlaquetteTriangles] using hwd) hv he⟩
  choose r v hv using hw
  let f (q : CylOrientedFace Pₛ) := if hq : q ∈ W then quotientHex L (v q hq)
    else quotientHex L (blackVertex 0)
  apply Set.ncard_le_ncard_of_injOn f
  · intro q hq
    change q ∈ W at hq
    change f q ∈ V
    dsimp only [f]
    rw [dite_eq_left hq]
    exact (hv q hq).2.2.2
  · intro q hq d hd he
    change q ∈ W at hq
    change d ∈ W at hd
    dsimp only [f] at he
    rw [dite_eq_left hq, dite_eq_left hd] at he
    have h := auxiliaryReferenceFaceOrbit_eq_of_triangleOrbit
      (hv q hq).1 (hv d hd).1 (hv q hq).2.2.1 (hv d hd).2.2.1 he
    exact (hv q hq).2.1.symm.trans (h.trans (hv d hd).2.1)

/-- Reclosing the three isolated stages in the matching tiling adds at most
three times the actual isolated excess in reference lozenge orbits
(the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryLiftFirst_isolatedClosureBound
    (X : AuxiliaryInterfaceHistory S)
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (B : AuxiliaryLiftFirstBaseComponent X) :
    (((auxiliaryLiftFirstExpandedFootprint X B : Set _) \
      (cylOrientedFace Pₛ ''
        (cylLiftFirstInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects B).1)).ncard : ℝ) ≤
      3 * (auxiliaryLiftFirstRestrictedHistory X (· = B) hS).history.excess := by
  let H := X.history.lower
  let F := X.history.verticalDefects
  let keep := fun D => D = B
  let Q := (cylLiftFirstInterfaceBaseFootprintComponents H F B).1
  let A := projectCubeSet {c | cylLiftFirstInterfaceRestrictedIntermediate H F keep c ≠ ref c}
  let D := projectCubeSet {c | cylLiftFirstInterfaceRestrictedOutput H F keep c ≠ ref c}
  let I := projectCubeSet {c | cylLiftFirstInterfaceRestrictedInterface X.history keep c ≠ ref c}
  have hQ : Q ⊆ orientedReferenceFaces ref := by
    intro q hq
    obtain ⟨d | a, _, hf⟩ := Set.mem_iUnion₂.mp hq
    · obtain ⟨o | o, _, hf⟩ := Set.mem_iUnion₂.mp hf
      · obtain ⟨_, _, hf⟩ := Set.mem_iUnion₂.mp hf
        exact hf.1
      · obtain ⟨r, _, hr⟩ := Set.mem_iUnion₂.mp hf
        rcases hr with ⟨rfl, _, hr⟩ | ⟨a, _, ha⟩
        · exact hr
        · obtain ⟨_, _, ha⟩ := Set.mem_iUnion₂.mp ha
          exact ha.1
    · obtain ⟨_, _, hf⟩ := Set.mem_iUnion₂.mp hf
      exact hf.1
  have h := auxiliaryClosure_added_ncard_le Q hQ
    (projectedFootprintTriangleSupport Q ∪ A ∪ D ∪ I)
  have h' := auxiliaryLiftFirst_isolatedProjectedUnionBound X hS B
  dsimp only at h'
  change ((((quotientHex L '' A ∪ quotientHex L '' D ∪ quotientHex L '' I) \
    (quotientHex L '' projectedFootprintTriangleSupport Q)).ncard : ℕ) : ℝ) ≤ _ at h'
  simp only [Set.image_union, Set.union_sdiff_distrib, Set.diff_self, Set.empty_union] at h
  simp only [Set.union_sdiff_distrib] at h'
  rw [auxiliaryLiftFirstExpandedFootprint, Set.Finite.coe_toFinset]
  change (((cylOrientedFace Pₛ '' interfaceReferenceTilingClosure ref
      (projectedFootprintTriangleSupport Q ∪ A ∪ D ∪ I)) \ (cylOrientedFace Pₛ '' Q)).ncard : ℝ) ≤ _
  exact (Nat.cast_le.mpr h).trans h'

end
end TiltedIsing.Impl.Interface
