-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryNormalizedCopy
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryHistoryCopy
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalStage
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryLowerSorting
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryHistoryReadback
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion
import TiltedIsing.Impl.Lozenge.GeometryPeriodicClosure

/-! # Inverse normalized-block copies over an arbitrary common pattern -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

/-- The actual normalized blocks whose revised triangle windows lie in the periodic pattern. -/
abbrev AuxiliaryLiftFirstBlockAt (S : InterfaceMatchingSector)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂)) :=
  {X : AuxiliaryLiftFirstNormalizedBlock S // auxiliaryLiftFirstTriangleWindow X.val ⊆ P.liftSupport}

variable {S : InterfaceMatchingSector}
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S

/-- The common-lift trace determines a supported normalized block, including
when its support winds around the period lattice. -/
theorem auxiliaryLiftFirst_supportedBlock_eq_of_trace (P : TorusPartialMatching L)
    (hP : ((quotientHoneycomb L).induce P.support).Connected) (root : P.liftSupport)
    (X Y : AuxiliaryLiftFirstBlockAt S P) (a : ℤ)
    (h : ∀ c, IsWCube (P.liftComponent root) c →
      X.val.val.history.interface (c - (a, a, a)) = Y.val.val.history.interface (c - (a, a, a))) :
    X = Y := by
  apply Subtype.ext
  apply Subtype.ext
  apply auxiliaryHistory_interface_injective S
  funext x
  by_contra hne
  let I := X.val.val.history.interface
  let J := Y.val.val.history.interface
  let A : Cube := (a, a, a)
  have hA : diagProj A = 0 := by simp [A, diagProj]
  have place : ∃ p : L, IsWCube (P.liftComponent root) (x + G p) := by
    by_cases hI : I x = auxiliaryReference S x
    · exact liftFirst_stageChange_lifts Y.val.val P hP root Y.property J (Or.inr (Or.inr rfl)) x
        (fun hJ => hne (hI.trans hJ.symm))
    · exact liftFirst_stageChange_lifts X.val.val P hP root X.property I (Or.inr (Or.inr rfl)) x hI
  obtain ⟨p, hp⟩ := place
  have hanch : IsWCube (P.liftComponent root) (x + G p + A) :=
    fun j => by rw [hexTri_vertical _ _ hA]; exact hp j
  have he := h _ hanch
  change I (x + G p + A - A) = J (x + G p + A - A) at he
  rw [add_sub_cancel_right] at he
  exact hne ((X.val.val.history.interfaceAdmissible.1 p x).symm.trans
    (he.trans (Y.val.val.history.interfaceAdmissible.1 p x)))

private theorem supportedBlock_copy_trace (P : TorusPartialMatching L)
    (hP : ((quotientHoneycomb L).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn S.planeMatching)
    (N : HoneycombTorusMatching L)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv S.n S.Θ₁ S.Θ₂ S.localEmbedding N))
    (h₃M : AuxiliarySectorVerticalActive S)
    (h₃N : AuxiliarySectorVerticalActive
      (interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N))
    (height : ℤ) (X : AuxiliaryLiftFirstBlockAt S P) :
    let S' := interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N
    let a := height - matchingHeight S.planeMatching root.val.1
    let b := height - matchingHeight S'.planeMatching root.val.1
    let W := P.liftComponent root
    ∃ Y : AuxiliaryLiftFirstBlockAt S' P,
      ∀ c, IsWCube W c →
        Y.val.val.history.interface (c - (b, b, b)) = X.val.val.history.interface (c - (a, a, a)) := by
  intro S' a b W
  let A : Cube := (a, a, a)
  let B : Cube := (b, b, b)
  let t := A - B
  let G' := auxiliaryPeriodMap S'
  obtain ⟨Y, _, _, hI, Q, masks⟩ :=
    auxiliaryLiftFirst_historyCopy_expandedGraph X.val.val P hP root hM X.property N hN h₃M h₃N height
  obtain ⟨Z, trace, _, _, hIZ, _, _⟩ :=
    auxiliaryLiftFirst_historyCopy X.val.val P hP root hM X.property N hN h₃M h₃N height
  have hYZ : Y = Z := auxiliaryHistory_interface_injective S'
    (auxiliaryStageCopy_eq_of_support S'.planeMatching W A B (auxiliaryReference S)
      X.val.val.history.interface Y.history.interface Z.history.interface hI hIZ)
  subst Z
  have ht : diagProj t = 0 := by simp [t, A, B, a, b, diagProj, Prod.sub_def]
  have hY : auxiliaryLiftFirstTriangleWindow Y ⊆ P.liftSupport := by
    intro v hv
    obtain ⟨D, f, hf, hv⟩ := Set.mem_iUnion.mp hv
    obtain ⟨C, rfl⟩ := Q.toEquiv.surjective D
    obtain ⟨F, anchor, _, hF⟩ := masks C
    have hfOrbit : cylOrientedFace G' f ∈
        cylOrientedFace G' '' (orientedFaceShift t '' F) :=
      hF ▸ (show cylOrientedFace G' f ∈ cylOrientedFace G' '' cylLiftFirstInterfaceExpandedFootprint
        Y.history (Q C) from ⟨f, hf, rfl⟩)
    obtain ⟨_, ⟨g, hg, rfl⟩, he⟩ := hfOrbit
    obtain ⟨p, hp⟩ := (liftFirst_cylOrientedFace_eq_iff_exists_shift G' f
      (orientedFaceShift t g)).mp he.symm
    have hv' := (mem_projectedPlaquetteTriangles_iff f.1 v).mpr hv
    rw [← hp] at hv'
    obtain ⟨w, hw, hwe⟩ :=
      (mem_projectedPlaquetteTriangles_translate (G' p) (orientedFaceShift t g).1 v).mp hv'
    have hwg : w ∈ projectedPlaquetteTriangles g.1 := by
      change w ∈ projectedPlaquetteTriangles (g.1.1 + t, g.1.2) at hw
      unfold projectedPlaquetteTriangles at hw ⊢
      rw [plaquetteEdge_translate, ht] at hw
      simpa [translateHex] using hw
    have hwp := (anchor g hg w hwg).1
    change quotientHex L v ∈ P.support
    have hvq : quotientHex L v = quotientHex L w := by
      have hwv : v = translateHex p.val w := by
        change v = translateHex (diagProj (matchingPeriodHom S'.planeMatching p)) w at hwe
        rw [diagProj_matchingPeriodHom] at hwe
        exact hwe
      rw [hwv]
      exact quotientHex_translate_period p.property w
    exact hvq.symm ▸ hwp
  let Y' : AuxiliaryLiftFirstNormalizedBlock S' :=
    ⟨Y, (auxiliaryLiftFirst_normalized_iff_expandedConnected Y).mpr
      (Q.connected_iff.mp ((auxiliaryLiftFirst_normalized_iff_expandedConnected X.val.val).mp X.val.property))⟩
  exact ⟨⟨Y', hY⟩, fun c hc => (trace c ⟨0, hc 0⟩).2.2⟩

/-- Common-window copying gives inverse actual normalized-block maps for
arbitrary period maps. The equivalence preserves the anchored interface
trace, including for a lifted component with nontrivial stabilizer
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryLiftFirst_supportedBlock_equiv (P : TorusPartialMatching L)
    (hP : ((quotientHoneycomb L).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn S.planeMatching)
    (N : HoneycombTorusMatching L)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv S.n S.Θ₁ S.Θ₂ S.localEmbedding N))
    (h₃M : AuxiliarySectorVerticalActive S)
    (h₃N : AuxiliarySectorVerticalActive
      (interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N))
    (height : ℤ) :
    let S' := interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N
    let a := height - matchingHeight S.planeMatching root.val.1
    let b := height - matchingHeight S'.planeMatching root.val.1
    let W := P.liftComponent root
    ∃ e : AuxiliaryLiftFirstBlockAt S P ≃ AuxiliaryLiftFirstBlockAt S' P,
      ∀ X c, IsWCube W c →
        (e X).val.val.history.interface (c - (b, b, b)) = X.val.val.history.interface (c - (a, a, a)) := by
  intro S' a b W
  have hleft := supportedBlock_copy_trace P hP root hM N hN h₃M h₃N height
  have hright := supportedBlock_copy_trace (S := S') P hP root hN S.matching hM h₃N h₃M height
  choose f hf using hleft
  choose g hg using hright
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · intro X
    exact auxiliaryLiftFirst_supportedBlock_eq_of_trace P hP root (g (f X)) X a
      (fun c hc => (hg (f X) c hc).trans (hf X c hc))
  · intro Y
    exact auxiliaryLiftFirst_supportedBlock_eq_of_trace (S := S') P hP root (f (g Y)) Y b
      (fun c hc => (hf (g Y) c hc).trans (hg Y c hc))

end TiltedIsing.Impl.RG
