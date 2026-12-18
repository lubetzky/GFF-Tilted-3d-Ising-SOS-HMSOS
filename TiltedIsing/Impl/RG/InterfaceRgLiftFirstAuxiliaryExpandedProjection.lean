-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryExpandedChanges
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryLowerSorting
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion
import TiltedIsing.Impl.Lozenge.GeometryPeriodicClosure

/-! # Quotient projections of isolated-component changes -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

/-- An isolated change has a deviation from the matching reference at some actual stage. -/
theorem liftFirst_restrictedChange_imp_anyStage {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (h₃ : AuxiliarySectorVerticalActive S)
    (C : AuxiliaryLiftFirstBaseComponent X) (c : Cube)
    (hc : auxiliaryLiftFirstRestrictedStageChange X C c) :
    X.history.lower.intermediate c ≠ auxiliaryReference S c ∨
      X.history.lower.finalSurface c ≠ auxiliaryReference S c ∨
      X.history.interface c ≠ auxiliaryReference S c := by
  let H := X.history.lower
  rcases (auxiliaryLiftFirstRestrictedStageChanges_iff_owner X h₃ C c).mp hc with
    ⟨d, _, hd⟩ | ⟨d, _, hd⟩ | ⟨d, _, hd⟩
  · apply Or.inl
    rw [H.intermediateIsPatch]
    exact cyl_patch_changed_spin_of_member _ H.outerSeparated d.val d.property c hd
  · have hn : H.finalSurface c ≠ H.intermediate c := by
      rw [H.finalIsPatch]
      exact cyl_patch_changed_spin_of_member _ H.innerSeparated d.val d.property c hd
    by_cases he : H.intermediate c = auxiliaryReference S c
    · exact Or.inr (Or.inl (he ▸ hn))
    · exact Or.inl he
  · have hn : X.history.interface c ≠ H.finalSurface c := by
      rw [X.history.interfaceIsPatch]
      exact cyl_patch_changed_spin_of_member _ X.history.verticalSeparated d.val d.property c hd
    by_cases he : H.finalSurface c = auxiliaryReference S c
    · exact Or.inr (Or.inr (he ▸ hn))
    · exact Or.inr (Or.inl he)

/-- An isolated component changes a cube on all sheets of its physical orbit. -/
theorem liftFirst_restrictedChange_shift_iff {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (h₃ : AuxiliarySectorVerticalActive S)
    (C : AuxiliaryLiftFirstBaseComponent X) (c : Cube)
    (p : diagonalLattice S.n S.Θ₁ S.Θ₂) :
    auxiliaryLiftFirstRestrictedStageChange X C (c + auxiliaryPeriodMap S p) ↔
      auxiliaryLiftFirstRestrictedStageChange X C c := by
  refine (auxiliaryLiftFirstRestrictedStageChanges_iff_owner X h₃ C _).trans
    (Iff.trans ?_ (auxiliaryLiftFirstRestrictedStageChanges_iff_owner X h₃ C c).symm)
  refine or_congr (exists_congr fun d => ?_) (or_congr (exists_congr fun d => ?_) (exists_congr fun d => ?_))
  · rw [d.val.periodicBubbleFree.1 p c, auxiliaryReference_periodic S p c]
  · rw [d.val.periodicBubbleFree.1 p c, X.history.lower.intermediatePeriodic.1 p c]
  · rw [d.val.periodicBubbleFree.1 p c, X.history.lower.finalPeriodic.1 p c]

private theorem quotientHex_tri_period {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L)
    (p : L) (c : Cube) (j : Fin 6) :
    quotientHex L (hexTri (c + matchingPeriodHom M p) j) = quotientHex L (hexTri c j) := by
  rw [hexTri_translate, diagProj_matchingPeriodHom]
  exact quotientHex_translate_period p.property _

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂

/-- Isolated-component changes have the same projected triangle orbits in
the two cylinders, with the very same bijection used for the old masks.
Periodization places every source and destination changed cube on the
chosen lift before comparing it (§3.3.6 [`sec:interface-perturbed-projected-history`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirst_historyCopy_expandedCubeProjection
    (P : TorusPartialMatching L) (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (root : P.liftSupport) (hM : P.ContainedIn S.planeMatching)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (N : HoneycombTorusMatching L)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv S.n S.Θ₁ S.Θ₂ S.localEmbedding N))
    (h₃M : AuxiliarySectorVerticalActive S)
    (h₃N : AuxiliarySectorVerticalActive
      (interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N))
    (height : ℤ) :
    let S' := interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N
    let G := auxiliaryPeriodMap S
    let G' := auxiliaryPeriodMap S'
    let a := height - matchingHeight S.planeMatching root.val.1
    let b := height - matchingHeight S'.planeMatching root.val.1
    let A : Cube := (a, a, a)
    let B : Cube := (b, b, b)
    let t := A - B
    let W := P.liftComponent root
    let H := X.history.lower
    let F := X.history.verticalDefects
    ∃ Y : AuxiliaryInterfaceHistory S',
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        H.intermediate Y.history.lower.intermediate ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        H.finalSurface Y.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.interface Y.history.interface ∧
      ∃ eBase : cylLiftFirstInterfaceBaseOverlapGraph H F ≃g
          cylLiftFirstInterfaceBaseOverlapGraph Y.history.lower Y.history.verticalDefects,
        (∀ C, AuxiliaryLiftFirstRootedFaceCopy G G' W t
          (cylOrientedFace G '' (cylLiftFirstInterfaceBaseFootprintComponents H F C).1)
          (cylOrientedFace G' '' (cylLiftFirstInterfaceBaseFootprintComponents Y.history.lower
            Y.history.verticalDefects (eBase.connectedComponentEquiv C)).1)) ∧
        (∀ C,
          quotientHex L '' projectCubeSet {c | auxiliaryLiftFirstRestrictedStageChange X C c} =
          quotientHex L '' projectCubeSet {c |
            auxiliaryLiftFirstRestrictedStageChange Y (eBase.connectedComponentEquiv C) c}) := by
  intro S' G G' a b A B t W H F
  obtain ⟨Y, hH, hJ, hI, eBase, masks, _, changes⟩ :=
    auxiliaryLiftFirst_historyCopy_expandedChanges X P hP root hM hW N hN h₃M h₃N height
  have hA : diagProj A = 0 := by simp [A, a, diagProj]
  have ht : diagProj t = 0 := by simp [t, A, B, a, b, diagProj, Prod.sub_def]
  refine ⟨Y, hH, hJ, hI, eBase, masks, ?_⟩
  intro C
  let C' := eBase.connectedComponentEquiv C
  have placeSource (c : Cube) (hc : auxiliaryLiftFirstRestrictedStageChange X C c) :
      ∃ p : L, IsWCube W (c + G p) := by
    rcases liftFirst_restrictedChange_imp_anyStage X h₃M C c hc with h | h | h
    · exact liftFirst_stageChange_lifts X P hP root hW H.intermediate (Or.inl rfl) c h
    · exact liftFirst_stageChange_lifts X P hP root hW H.finalSurface (Or.inr (Or.inl rfl)) c h
    · exact liftFirst_stageChange_lifts X P hP root hW X.history.interface (Or.inr (Or.inr rfl)) c h
  have placeTarget (c : Cube) (hc : auxiliaryLiftFirstRestrictedStageChange Y C' c) :
      ∃ p : L, IsWCube W (c - t - G' p) := by
    have shift (p : L) : c - t - G' p + A = c + B - G' p := by
      dsimp [t]
      abel
    have place (σ τ : Cube → Bool)
        (h : AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S) σ τ)
        (hn : τ c ≠ auxiliaryReference S' c) : ∃ p : L, IsWCube W (c - t - G' p) := by
      have hh : τ (c + B - B) ≠ matchingSurface S'.planeMatching (c + B - B) := by
        rw [add_sub_cancel_right]
        exact hn
      obtain ⟨p, hp, _⟩ := (h (c + B)).mp hh
      refine ⟨p, fun j => ?_⟩
      exact (hexTri_vertical (c - t - G' p) A hA j) ▸
        (show hexTri (c - t - G' p + A) j ∈ W from (shift p).symm ▸ hp j)
    rcases liftFirst_restrictedChange_imp_anyStage Y h₃N C' c hc with h | h | h
    · exact place _ _ hH h
    · exact place _ _ hJ h
    · exact place _ _ hI h
  ext q
  constructor
  · rintro ⟨v, ⟨c, hc, hv⟩, rfl⟩
    obtain ⟨j, rfl⟩ := cubeProjection_mem_hexTri hv
    obtain ⟨p, hp⟩ := placeSource c hc
    have hc' := (changes C (c + G p) hp).mp ((liftFirst_restrictedChange_shift_iff X h₃M C c p).mpr hc)
    refine ⟨hexTri (c + G p + t) j, ⟨_, hc', hexTri_mem_projection _ j⟩, ?_⟩
    rw [hexTri_vertical _ _ ht]
    exact quotientHex_tri_period S.planeMatching p c j
  · rintro ⟨v, ⟨c, hc, hv⟩, rfl⟩
    obtain ⟨j, rfl⟩ := cubeProjection_mem_hexTri hv
    obtain ⟨p, hp⟩ := placeTarget c hc
    let x := c - t - G' p
    have hx : x + t + G' p = c := by dsimp [x]; abel
    have hc' : auxiliaryLiftFirstRestrictedStageChange Y C' (x + t) :=
      (liftFirst_restrictedChange_shift_iff Y h₃N C' (x + t) p).mp (hx.symm ▸ hc)
    exact ⟨hexTri x j, ⟨x, (changes C x hp).mpr hc', hexTri_mem_projection _ j⟩, by
      calc
        _ = quotientHex L (hexTri (x + t) j) := by rw [hexTri_vertical _ _ ht]
        _ = quotientHex L (hexTri (x + t + G' p) j) :=
          (quotientHex_tri_period S'.planeMatching p (x + t) j).symm
        _ = _ := congrArg (fun u => quotientHex L (hexTri u j)) hx⟩

end TiltedIsing.Impl.RG
