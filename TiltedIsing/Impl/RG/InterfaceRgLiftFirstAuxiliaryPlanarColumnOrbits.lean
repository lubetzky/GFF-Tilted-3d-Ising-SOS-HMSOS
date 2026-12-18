-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarOwners
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerSorting
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInactive
import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryEmpty

/-! # Transverse quotient orbits of planar owner collars -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

private theorem anchoredDots_injOn {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L)
    (P : TorusPartialMatching L) (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (hM : P.ContainedIn M) (root : P.liftSupport) (htrivial : P.componentStabilizer root = ⊥)
    (i : Fin 3) (τ : Cube → Bool) (hτ : CylPeriodic (matchingPeriodHom M) τ)
    (h : Square → ℤ) (hg : AxisHeightGraph i τ h) (N : Set Square)
    (dots : ∀ z ∈ N, ∀ v ∈ projectedPlaquetteTriangles (axisColumnDot i z (h z)).1,
      v ∈ P.liftComponent root) :
    Set.InjOn (QuotientAddGroup.mk : Square → CylAxisSquareTorus (matchingPeriodHom M) i) N := by
  intro x hx y hy hxy
  obtain ⟨p, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hxy
  change axisProjection i (matchingPeriodHom M p) = x - y at hp
  have hshift : y + axisProjection i (matchingPeriodHom M p) = x := by rw [hp]; abel
  have hs := (lowerCollar_period M M P hP hM hM root i (t := 0) hg hτ
    (dots x hx) (dots y hy) (fun k => by rw [add_zero]) (fun k => by rw [add_zero]) p hshift).1
  rw [htrivial, AddSubgroup.mem_bot] at hs
  simpa only [hs, map_zero, add_zero] using hshift.symm

/-- Each planar owner support is a bijective sheet of the corresponding
quotient support. Even the whole two-neighborhood projects injectively. -/
def AuxiliaryLiftFirstPlanarOwnerOrbits {L : Type} [AddCommGroup L] (G : L →+ Cube)
    (i : Fin 3) {τ : Cube → Bool} (F : Finset (CylAxisDefect G i τ))
    (W : Set HexVertex) (σ' τ' : Cube → Bool) : Prop :=
  let E := axisDefectSupport i σ' τ'
  let q : Square → CylAxisSquareTorus G i := QuotientAddGroup.mk
  Set.BijOn q E (⋃ d : ↥F, d.val.support) ∧ Set.InjOn q (nbhd2 E) ∧
  ∀ r ∈ E, ∃ d : ↥F,
    let K := liftFirstSupportComponent E r
    r ∈ cylAxisSupportLift G i d.val.support ∧
    K = cylLiftedSupportComponent G i d.val.support r ∧
    Set.BijOn q K d.val.support ∧ Set.InjOn q (nbhd2 K) ∧
    ∀ f ∈ cylLiftFirstComponentFaces G i τ d.val.support r,
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W

private theorem planarOwnerOrbits_of_ownerTrace {L : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L)
    (P : TorusPartialMatching L) (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (hM : P.ContainedIn M) (root : P.liftSupport) (htrivial : P.componentStabilizer root = ⊥)
    (i : Fin 3) (τ σ' τ' : Cube → Bool)
    (F : Finset (CylAxisDefect (matchingPeriodHom M) i τ))
    (hτ : CylPeriodic (matchingPeriodHom M) τ) (hMono : AntitoneIn i τ)
    (hEnds : ∀ _ : ↥F, HasFiberEnds i τ)
    (owners : AuxiliaryLiftFirstPlanarOwnerTrace (matchingPeriodHom M) i F (P.liftComponent root) σ' τ')
    (occurs : ∀ d : ↥F, ∃ r ∈ axisDefectSupport i σ' τ',
      r ∈ cylAxisSupportLift (matchingPeriodHom M) i d.val.support)
    (separated : CylAxisDefectFamilySeparated F) :
    AuxiliaryLiftFirstPlanarOwnerOrbits (matchingPeriodHom M) i F (P.liftComponent root) σ' τ' := by
  let G := matchingPeriodHom M
  let E := axisDefectSupport i σ' τ'
  let q : Square → CylAxisSquareTorus G i := QuotientAddGroup.mk
  have sub (D : Set Square) : D ⊆ nbhd2 D := fun _ hx =>
    mem_nbhd2_of_sqStarDist_le hx (by simp [sqStarDist_eq_supDist])
  have hi : Set.InjOn q (nbhd2 E) := by
    intro x hx y hy he
    obtain ⟨r, hr, _⟩ := mem_nbhd2_exists hx
    obtain ⟨d, _, _, _⟩ := owners r hr
    let h := fun z => charge (axisDefectSupport.axisFiber i τ z)
    have hg : AxisHeightGraph i τ h := axisHeightGraph_of_antitone i τ hMono (hEnds d)
    have dots (z : Square) (hz : z ∈ nbhd2 E) :
        ∀ v ∈ projectedPlaquetteTriangles (axisColumnDot i z (h z)).1, v ∈ P.liftComponent root := by
      obtain ⟨w, hw, hd⟩ := mem_nbhd2_exists hz
      obtain ⟨e, he, _, faces⟩ := owners w hw
      let K := cylLiftedSupportComponent G i e.val.support w
      have hwK : w ∈ K := ⟨he, .refl⟩
      have hzK : z ∈ nbhd2 K := mem_nbhd2_of_sqStarDist_le hwK hd
      exact faces _ (axisColumnDot_mem i τ h hg _ z hzK)
    exact anchoredDots_injOn M P hP hM root htrivial i τ hτ h hg _ dots hx hy he
  have onto {r : Square} {d : ↥F} (hd : r ∈ cylAxisSupportLift G i d.val.support)
      (y : CylAxisSquareTorus G i) (hy : y ∈ d.val.support) :
      ∃ x ∈ cylLiftedSupportComponent G i d.val.support r, q x = y := by
    have he := cylLiftedSupportComponent_image G i d.val.connected hd
    change y ∈ q '' cylLiftedSupportComponent G i d.val.support r
    rw [he]
    exact hy
  have hall : Set.BijOn q E (⋃ d : ↥F, d.val.support) := by
    refine ⟨?_, hi.mono (sub E), ?_⟩
    · intro r hr
      obtain ⟨d, hd, _, _⟩ := owners r hr
      exact Set.mem_iUnion.mpr ⟨d, hd⟩
    · intro y hy
      obtain ⟨d, hy⟩ := Set.mem_iUnion.mp hy
      obtain ⟨r, hr, hd⟩ := occurs d
      obtain ⟨e, he, K, _⟩ := owners r hr
      have hde : d = e := by
        by_contra hn
        exact separated d.val d.property e.val e.property
          (fun eq => hn (Subtype.ext eq)) (q r) hd (q r) he (Or.inl rfl)
      obtain ⟨x, hx, hq⟩ := onto he y (hde ▸ hy)
      exact ⟨x, (show x ∈ liftFirstSupportComponent E r from K.symm ▸ hx).1, hq⟩
  refine ⟨hall, hi, ?_⟩
  intro r hr
  obtain ⟨d, hd, he, faces⟩ := owners r hr
  refine ⟨d, hd, he, ?_, ?_, faces⟩
  · have hsub : liftFirstSupportComponent E r ⊆ nbhd2 E := fun _ hx => sub E hx.1
    refine ⟨?_, hi.mono hsub, ?_⟩
    · intro x hx
      exact (show x ∈ cylLiftedSupportComponent G i d.val.support r from he ▸ hx).1
    · intro y hy
      obtain ⟨x, hx, hq⟩ := onto hd y hy
      exact ⟨x, he.symm ▸ hx, hq⟩
  · apply hi.mono
    intro x hx
    obtain ⟨r', hr', hdist⟩ := mem_nbhd2_exists hx
    exact mem_nbhd2_of_sqStarDist_le hr'.1 hdist

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). Every actual
-- planar component of each changed-column support projects bijectively
-- to its source defect's support, with no identifications in its collar.
theorem auxiliaryLiftFirst_planarHistory_ownerOrbits_of_reference_agreement {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (hP : ((quotientHoneycomb _).induce P.support).Connected) (hM : P.ContainedIn S.planeMatching)
    (root : P.liftSupport) (htrivial : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (φ : PlanarFootprintReference)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c) :
    ∃ (H : InterfaceFinitePlanarHistory φ),
      (∀ c, MeetsW (P.liftComponent root) c →
        φ.spin c = auxiliaryReference S c ∧
        H.lower.intermediate.val c = X.history.lower.intermediate c ∧
        H.lower.finalState.val c = X.history.lower.finalSurface c ∧
        H.interface.val c = X.history.interface c) ∧
      AuxiliaryLiftFirstPlanarHistorySupport X (P.liftComponent root) H ∧
      AuxiliaryLiftFirstPlanarOwnerOrbits (auxiliaryPeriodMap S) 0 X.history.lower.outerDefects
        (P.liftComponent root) H.lower.intermediate.val φ.spin ∧
      AuxiliaryLiftFirstPlanarOwnerOrbits (auxiliaryPeriodMap S) 1 X.history.lower.innerDefects
        (P.liftComponent root) H.lower.finalState.val H.lower.intermediate.val ∧
      AuxiliaryLiftFirstPlanarOwnerOrbits (auxiliaryPeriodMap S) 2 X.history.verticalDefects
        (P.liftComponent root) H.interface.val H.lower.finalState.val := by
  obtain ⟨H, trace, support, outer, inner, third, occT, occF, occI⟩ :=
    auxiliaryLiftFirst_planarHistory_ownerTrace_of_reference_agreement X h₃ P hP root htrivial hW φ hφ
  refine ⟨H, trace, support, ?_, ?_, ?_⟩
  · exact planarOwnerOrbits_of_ownerTrace S.planeMatching P hP hM root htrivial 0 _ _ _ _
      (auxiliaryReference_periodic S) (auxiliaryReference_isMonotone S).1
      (fun d => auxiliaryReference_hasFiberEnds S 0
        (fun he => (Finset.ne_empty_of_mem d.property) ((auxiliaryHistory_inactiveDefects X).1 he))) outer occT X.history.lower.outerSeparated
  · exact planarOwnerOrbits_of_ownerTrace S.planeMatching P hP hM root htrivial 1 _ _ _ _
      X.history.lower.intermediatePeriodic.1
      (antitoneIn1_of_hmsosSurface X.history.lower.intermediateHmsos)
      (fun d => (X.innerStep.2 (fun he =>
        (Finset.ne_empty_of_mem d.property) ((auxiliaryHistory_inactiveDefects X).2 he))).2.1) inner occF X.history.lower.innerSeparated
  · exact planarOwnerOrbits_of_ownerTrace S.planeMatching P hP hM root htrivial 2 _ _ _ _
      X.history.lower.finalPeriodic.1 X.history.lower.finalSos
      (fun _ => hasFiberEndsTwo_iff.mpr X.history.lower.finalPeriodic.2) third occI X.history.verticalSeparated

end TiltedIsing.Impl.RG
