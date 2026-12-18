-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLift
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockHistoryCopy
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLowerOwners
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalFamily
import TiltedIsing.Impl.Interface.FirstFiberIncidence
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Sos.SmallLocalitySupport
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry

/-! # Representatives of the actual owner collar masks -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

private theorem starDistance_shift (x y u : Square) :
    sqStarDist (x + u) (y + u) = sqStarDist x y := by
  rw [sqStarDist_eq_supDist, sqStarDist_eq_supDist]
  simp [Prod.add_def]

private theorem ownerCollar_of_lifts {L : Type} [AddCommGroup L] (G : L →+ Cube)
    {i : Fin 3} {τ : Cube → Bool} (hτ : CylPeriodic G τ)
    (d : CylAxisDefect G i τ) (W : Set HexVertex)
    (hlift : ∀ c, d.configuration c ≠ τ c → ∃ a : L, IsWCube W (c + G a)) :
    ∀ z, z ∈ nbhd2 (cylAxisSupportLift G i d.support) ↔
      ∃ (c : Cube) (w : Square), IsWCube W c ∧ d.configuration c ≠ τ c ∧
        w ∈ nbhd2 {axisPlanePoint i c} ∧
        (QuotientAddGroup.mk z : CylAxisSquareTorus G i) = QuotientAddGroup.mk w := by
  have column (c : Cube) (a : L) :
      axisPlanePoint i (c + G a) = axisPlanePoint i c + axisProjection i (G a) :=
    (axisProjection i).map_add _ _
  have shifted (c : Cube) (a : L) (hc : d.configuration c ≠ τ c) :
      d.configuration (c + G a) ≠ τ (c + G a) := by
    rwa [d.periodicBubbleFree.1, hτ]
  have support (c : Cube) (hc : d.configuration c ≠ τ c) :
      axisPlanePoint i c ∈ cylAxisSupportLift G i d.support := by
    rw [← d.supportLiftEq, axisDefectSupport_eq_changedCube_image]
    exact ⟨c, hc, rfl⟩
  intro z
  constructor
  · intro hz
    obtain ⟨v, hv, hzv⟩ := mem_nbhd2_exists hz
    rw [← d.supportLiftEq, axisDefectSupport_eq_changedCube_image] at hv
    obtain ⟨c, hc, rfl⟩ := hv
    obtain ⟨a, ha⟩ := hlift c hc
    let w := z + axisProjection i (G a)
    refine ⟨c + G a, w, ha, shifted c a hc, ?_, ?_⟩
    · apply mem_nbhd2_of_sqStarDist_le (a := axisPlanePoint i (c + G a)) (by simp)
      rw [column, starDistance_shift]
      exact hzv
    · symm
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      exact ⟨a, by change axisProjection i (G a) = z + axisProjection i (G a) - z; abel⟩
  · rintro ⟨c, w, _, hc, hw, he⟩
    obtain ⟨v, hv, hwv⟩ := mem_nbhd2_exists hw
    rw [Set.mem_singleton_iff.mp hv] at hwv
    obtain ⟨a, ha⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
    change axisProjection i (G a) = z - w at ha
    have hz : z = w + axisProjection i (G a) := by rw [ha]; abel
    apply mem_nbhd2_of_sqStarDist_le (support (c + G a) (shifted c a hc))
    rw [hz, column, starDistance_shift]
    exact hwv

private theorem ownerChange_is_patchChange {L : Type} [AddCommGroup L] {G : L →+ Cube}
    {i : Fin 3} {τ : Cube → Bool} (F : Finset (CylAxisDefect G i τ))
    (hF : CylAxisDefectFamilySeparated F) (d : ↥F) {c : Cube}
    (hc : d.val.configuration c ≠ τ c) :
    combineCylAxisDefectFamily G i τ F hF c ≠ τ c := by
  have hcol : axisPlanePoint i c ∈ cylAxisSupportLift G i d.val.support := by
    rw [← d.val.supportLiftEq, axisDefectSupport_eq_changedCube_image]
    exact ⟨c, hc, rfl⟩
  rwa [combineCylAxisDefectFamily_eq_on_support F hF d.val d.property c hcol]

private theorem copiedOwnerCollar_of_patch {L : Type} [AddCommGroup L] {G : L →+ Cube}
    {i : Fin 3} {σ τ : Cube → Bool} (hτ : CylPeriodic G τ)
    (F : Finset (CylAxisDefect G i τ)) (hF : CylAxisDefectFamilySeparated F)
    (hp : combineCylAxisDefectFamily G i τ F hF = σ)
    (W : Set HexVertex) (D : Cube) (hD : diagProj D = 0)
    (hlift : ∀ c, σ (c - D) ≠ τ (c - D) → ∃ d : L, IsWCube W (c - G d))
    (d : ↥F) :
    ∀ z, z ∈ nbhd2 (cylAxisSupportLift G i d.val.support) ↔
      ∃ (c : Cube) (w : Square), IsWCube W c ∧ d.val.configuration c ≠ τ c ∧
        w ∈ nbhd2 {axisPlanePoint i c} ∧
        (QuotientAddGroup.mk z : CylAxisSquareTorus G i) = QuotientAddGroup.mk w := by
  apply ownerCollar_of_lifts G hτ d.val W
  intro c hc
  have hdiff := ownerChange_is_patchChange F hF d hc
  rw [hp] at hdiff
  obtain ⟨v, hv⟩ := hlift (c + D) (by rwa [add_sub_cancel_right])
  refine ⟨-v, fun k => ?_⟩
  have he : c + D - G v = (c - G v) + D := by abel
  have hv' := hv k
  rw [he, hexTri_vertical _ _ hD] at hv'
  rwa [map_neg, ← sub_eq_add_neg]

/-- The complete transverse collars of an owner family are read from
neighborhoods of its changed cubes anchored in the selected lift. -/
def AuxiliaryOwnerCollarsOnLift {L : Type} [AddCommGroup L] {G : L →+ Cube}
    {i : Fin 3} {τ : Cube → Bool} (F : Finset (CylAxisDefect G i τ))
    (W : Set HexVertex) : Prop :=
  ∀ (d : ↥F) z, z ∈ nbhd2 (cylAxisSupportLift G i d.val.support) ↔
    ∃ (c : Cube) (w : Square), IsWCube W c ∧ d.val.configuration c ≠ τ c ∧
      w ∈ nbhd2 {axisPlanePoint i c} ∧
      (QuotientAddGroup.mk z : CylAxisSquareTorus G i) = QuotientAddGroup.mk w

private theorem copiedOwnerCollars_of_stageCopy {L : AddSubgroup HexCoord}
    (N : PeriodicHoneycombMatching L) (W : Set HexVertex) (A D : Cube)
    (hD : diagProj D = 0) (φ σ τ σ' τ' : Cube → Bool)
    (hσ : AuxiliaryStageCopySupport N W A D φ σ σ')
    (hτ : AuxiliaryStageCopySupport N W A D φ τ τ')
    (i : Fin 3) (F : Finset (CylAxisDefect (matchingPeriodHom N) i τ'))
    (hF : CylAxisDefectFamilySeparated F)
    (hp : combineCylAxisDefectFamily (matchingPeriodHom N) i τ' F hF = σ')
    (hper : CylPeriodic (matchingPeriodHom N) τ') :
    AuxiliaryOwnerCollarsOnLift F W := by
  refine fun d => copiedOwnerCollar_of_patch hper F hF hp W D hD (fun c hc => ?_) d
  by_cases he : τ' (c - D) = matchingSurface N (c - D)
  · obtain ⟨l, hl, _⟩ := (hσ c).mp (fun hs => hc (hs.trans he.symm))
    exact ⟨l, hl⟩
  · obtain ⟨l, hl, _⟩ := (hτ c).mp he
    exact ⟨l, hl⟩

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- Every square of an original owner's quotient collar has a representative
in the two-square neighborhood of an actual anchored cube of that owner.
Conversely every such representative lies in the complete collar mask.
The statement holds separately for all three stages and for winding
owners (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryNormalizedBlock_ownerCollar_representatives
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆ P.support) :
    let W := P.liftComponent root
    let G := auxiliaryPeriodMap S₀
    let H := B.val.history.lower
    let C := B.val.history
    let covers (i : Fin 3) {τ : Cube → Bool} (d : CylAxisDefect G i τ) :=
      ∀ z, z ∈ nbhd2 (cylAxisSupportLift G i d.support) ↔
        ∃ (c : Cube) (w : Square), IsWCube W c ∧ d.configuration c ≠ τ c ∧
          w ∈ nbhd2 {axisPlanePoint i c} ∧
          (QuotientAddGroup.mk z : CylAxisSquareTorus G i) = QuotientAddGroup.mk w
    (∀ d : ↥H.outerDefects, covers 0 d.val) ∧
    (∀ d : ↥H.innerDefects, covers 1 d.val) ∧
    (∀ d : ↥C.verticalDefects, covers 2 d.val) := by
  intro W G H C covers
  have lift (σ : Cube → Bool)
      (hσ : σ = H.intermediate ∨ σ = H.finalSurface ∨ σ = C.interface)
      (x : Cube) (hx : σ x ≠ auxiliaryReference S₀ x) :
      ∃ a : Λ, IsWCube W (x + G a) := by
    simpa only [show ((0, 0, 0) : Cube) = 0 by rfl, add_zero] using
      auxiliaryNormalizedBlock_stageChange_lifts U s B P hP root hW σ hσ x hx 0
  refine ⟨?_, ?_, ?_⟩
  · intro d
    apply ownerCollar_of_lifts G (auxiliaryReference_periodic S₀) d.val W
    intro c hc
    apply lift H.intermediate (Or.inl rfl) c
    rw [H.intermediateIsPatch]
    exact ownerChange_is_patchChange H.outerDefects H.outerSeparated d hc
  · intro d
    apply ownerCollar_of_lifts G H.intermediatePeriodic.1 d.val W
    intro c hc
    have hd : H.finalSurface c ≠ H.intermediate c := by
      rw [H.finalIsPatch]
      exact ownerChange_is_patchChange H.innerDefects H.innerSeparated d hc
    by_cases ht : H.intermediate c = auxiliaryReference S₀ c
    · exact lift H.finalSurface (Or.inr (Or.inl rfl)) c (fun he => hd (he.trans ht.symm))
    · exact lift H.intermediate (Or.inl rfl) c ht
  · intro d
    apply ownerCollar_of_lifts G H.finalPeriodic.1 d.val W
    intro c hc
    have hd : C.interface c ≠ H.finalSurface c := by
      rw [C.interfaceIsPatch]
      exact ownerChange_is_patchChange C.verticalDefects C.verticalSeparated d hc
    by_cases ht : H.finalSurface c = auxiliaryReference S₀ c
    · exact lift C.interface (Or.inr (Or.inr rfl)) c (fun he => hd (he.trans ht.symm))
    · exact lift H.finalSurface (Or.inr (Or.inl rfl)) c ht

/-- Each paired lower-stage owner of the actual destination family has a
complete quotient collar represented near its own anchored changed cubes
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). The same copied families also carry the anchored
source-to-destination support correspondence. -/
theorem auxiliaryNormalizedBlock_lowerStageCopy_ownerCollars
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : InterfaceMatchingSector) (hL : diagonalLattice N.n N.Θ₁ N.Θ₂ = Λ)
    (hN : P.ContainedIn (hL ▸ N.planeMatching))
    (h₃M : AuxiliarySectorVerticalActive S₀) (h₃N : AuxiliarySectorVerticalActive N)
    (height : ℤ) :
    let N' : PeriodicHoneycombMatching Λ := hL ▸ N.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let T := B.val.history.lower.intermediate
    let S := B.val.history.lower.finalSurface
    let φ := auxiliaryReference S₀
    let G := matchingPeriodHom N'
    let G₀ := auxiliaryPeriodMap S₀
    let q (i : Fin 3) (c : Cube) : CylAxisSquareTorus G₀ i := QuotientAddGroup.mk (axisProjection i c)
    let q' (i : Fin 3) (c : Cube) : CylAxisSquareTorus G i := QuotientAddGroup.mk (axisProjection i c)
    let collars (i : Fin 3) {τ : Cube → Bool} (d : CylAxisDefect G i τ) :=
      ∀ z, z ∈ nbhd2 (cylAxisSupportLift G i d.support) ↔
        ∃ (c : Cube) (w : Square), IsWCube W c ∧ d.configuration c ≠ τ c ∧
          w ∈ nbhd2 {axisPlanePoint i c} ∧
          (QuotientAddGroup.mk z : CylAxisSquareTorus G i) = QuotientAddGroup.mk w
    ∃ T' S' : Cube → Bool,
      CylInterface G T' ∧ CylInterface G S' ∧
      (∃ (F : Finset (CylAxisDefect G 0 (matchingSurface N'))) (hsep : CylAxisDefectFamilySeparated F),
        combineCylAxisDefectFamily G 0 (matchingSurface N') F hsep = T' ∧
          ∃ e : ↥B.val.history.lower.outerDefects ≃ ↥F,
            ∀ d, collars 0 (e d).val ∧
              ∀ c, IsWCube W c → T (c - A) ≠ φ (c - A) →
                (q 0 (c - A) ∈ d.val.support ↔ q' 0 (c - D) ∈ (e d).val.support)) ∧
      (∃ (F : Finset (CylAxisDefect G 1 T')) (hsep : CylAxisDefectFamilySeparated F),
        combineCylAxisDefectFamily G 1 T' F hsep = S' ∧
          ∃ e : ↥B.val.history.lower.innerDefects ≃ ↥F,
            ∀ d, collars 1 (e d).val ∧
              ∀ c, IsWCube W c → S (c - A) ≠ T (c - A) →
                (q 1 (c - A) ∈ d.val.support ↔ q' 1 (c - D) ∈ (e d).val.support)) := by
  intro N' a b A D W T S φ G G₀ q q' collars
  obtain ⟨T', S', hT, hS, _, _, _, htDiff, _, hsDiff, _, _, _, _,
    ⟨F₀, hF₀, _, hp₀, e₀, he₀⟩, ⟨F₁, hF₁, _, hp₁, e₁, he₁⟩⟩ :=
    auxiliaryNormalizedBlock_lowerStageCopy_familyEquiv U s B P hP root hM hW N hL hN h₃M h₃N height
  have hD : diagProj D = 0 := by simp [D, diagProj]
  refine ⟨T', S', hT, hS, ⟨F₀, hF₀, hp₀, e₀, ?_⟩, ⟨F₁, hF₁, hp₁, e₁, ?_⟩⟩
  · intro d
    refine ⟨copiedOwnerCollar_of_patch (matchingSurface_periodic N') F₀ hF₀ hp₀ W D hD
      (fun c hc => ?_) (e₀ d), he₀ d⟩
    obtain ⟨v, hv, _⟩ := (htDiff c).mp hc
    exact ⟨v, hv⟩
  · intro d
    refine ⟨copiedOwnerCollar_of_patch hT.1 F₁ hF₁ hp₁ W D hD
      (fun c hc => ?_) (e₁ d), he₁ d⟩
    obtain ⟨v, hv, _⟩ := (hsDiff c).mp hc
    exact ⟨v, hv⟩

/-- Each third-stage owner of the actual destination family has a complete
quotient collar represented near its own anchored changed cubes
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). The family is obtained from the copied third-stage
interface by its actual sorting decomposition. -/
theorem auxiliaryNormalizedBlock_thirdStageCopy_ownerCollars
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : InterfaceMatchingSector) (hL : diagonalLattice N.n N.Θ₁ N.Θ₂ = Λ)
    (hN : P.ContainedIn (hL ▸ N.planeMatching))
    (h₃M : AuxiliarySectorVerticalActive S₀) (h₃N : AuxiliarySectorVerticalActive N)
    (height : ℤ) :
    let N' : PeriodicHoneycombMatching Λ := hL ▸ N.planeMatching
    let G := matchingPeriodHom N'
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    ∃ S' I' : Cube → Bool,
      CylSurface G S' ∧ CylInterface G I' ∧ tetris 2 I' = S' ∧
      (∀ c, MeetsW W c → S' (c - D) = S (c - A) ∧ I' (c - D) = I (c - A)) ∧
      ∃ (F : Finset (CylAxisDefect G 2 S')) (hsep : CylAxisDefectFamilySeparated F),
        combineCylAxisDefectFamily G 2 S' F hsep = I' ∧
        ∀ (d : ↥F) z, z ∈ nbhd2 (cylAxisSupportLift G 2 d.val.support) ↔
          ∃ (c : Cube) (w : Square), IsWCube W c ∧ d.val.configuration c ≠ S' c ∧
            w ∈ nbhd2 {axisPlanePoint 2 c} ∧
            (QuotientAddGroup.mk z : CylAxisSquareTorus G 2) = QuotientAddGroup.mk w := by
  intro N' G a b A D W S I
  obtain ⟨S', I', hS', hI', _, hsort, hcopy, hdiff, F, hF, _, hp⟩ :=
    auxiliaryNormalizedBlock_thirdStageCopy_defectFamily U s B P hP root hM hW N hL hN h₃M h₃N height
  have hD : diagProj D = 0 := by simp [D, diagProj]
  refine ⟨S', I', hS', hI', hsort, hcopy, F, hF, hp, ?_⟩
  exact copiedOwnerCollar_of_patch hS'.1 F hF hp W D hD (fun c hc => by
    obtain ⟨v, hv, _⟩ := (hdiff c).mp hc
    exact ⟨v, hv⟩)

/-- The actual destination history has the matched owner families and
complete collar readouts on the common lift, with all three invocations
using the same copied intermediate surfaces (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_historyCopy_with_ownerCollars
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆ P.support)
    (N : HoneycombTorusMatching Λ)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (S₀).localEmbedding N))
    (h₃M : AuxiliarySectorVerticalActive S₀)
    (h₃N : AuxiliarySectorVerticalActive
      (interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N))
    (height : ℤ) :
    let N₀ := interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N
    let N' := N₀.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let T := B.val.history.lower.intermediate
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    let φ := auxiliaryReference S₀
    ∃ X : AuxiliaryInterfaceHistory N₀,
      (∀ c, MeetsW W c →
        X.history.lower.intermediate (c - D) = T (c - A) ∧
        X.history.lower.finalSurface (c - D) = S (c - A) ∧
        X.history.interface (c - D) = I (c - A)) ∧
      AuxiliaryStageCopySupport N' W A D φ T X.history.lower.intermediate ∧
      AuxiliaryStageCopySupport N' W A D φ S X.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport N' W A D φ I X.history.interface ∧
      AuxiliaryOwnerSupportMatch 0 B.val.history.lower.outerDefects
        X.history.lower.outerDefects T W A D ∧
      AuxiliaryOwnerSupportMatch 1 B.val.history.lower.innerDefects
        X.history.lower.innerDefects S W A D ∧
      AuxiliaryOwnerSupportMatch 2 B.val.history.verticalDefects
        X.history.verticalDefects I W A D ∧
      AuxiliaryOwnerCollarsOnLift X.history.lower.outerDefects W ∧
      AuxiliaryOwnerCollarsOnLift X.history.lower.innerDefects W ∧
      AuxiliaryOwnerCollarsOnLift X.history.verticalDefects W := by
  intro N₀ N' a b A D W T S I φ
  obtain ⟨X, hcopy, hT, hS, hI, h₀, h₁, h₂⟩ :=
    auxiliaryNormalizedBlock_historyCopy_with_owners U s B P hP root hM hW N hN h₃M h₃N height
  have hD : diagProj D = 0 := by simp [D, diagProj]
  have hφ : AuxiliaryStageCopySupport N' W A D φ φ (matchingSurface N') := by
    intro c
    simp
  refine ⟨X, hcopy, hT, hS, hI, h₀, h₁, h₂, ?_, ?_, ?_⟩
  · exact copiedOwnerCollars_of_stageCopy N' W A D hD φ T φ _ _ hT hφ 0
      X.history.lower.outerDefects X.history.lower.outerSeparated
      X.history.lower.intermediateIsPatch.symm (matchingSurface_periodic N')
  · exact copiedOwnerCollars_of_stageCopy N' W A D hD φ S T _ _ hS hT 1
      X.history.lower.innerDefects X.history.lower.innerSeparated
      X.history.lower.finalIsPatch.symm X.history.lower.intermediatePeriodic.1
  · exact copiedOwnerCollars_of_stageCopy N' W A D hD φ I S _ _ hI hS 2
      X.history.verticalDefects X.history.verticalSeparated
      X.history.interfaceIsPatch.symm X.history.lower.finalPeriodic.1

/-- Both quotient collars of a paired owner are represented by the same
changed cubes and the same transverse offsets on the common pattern lift. -/
def AuxiliaryOwnerCollarMatch {L : Type} [AddCommGroup L] {G G' : L →+ Cube}
    (i : Fin 3) {τ τ' : Cube → Bool} {F : Finset (CylAxisDefect G i τ)}
    {F' : Finset (CylAxisDefect G' i τ')} (e : ↥F ≃ ↥F')
    (σ : Cube → Bool) (W : Set HexVertex) (A D : Cube) : Prop :=
  ∀ d, let anchored (c : Cube) :=
        IsWCube W c ∧ σ (c - A) ≠ τ (c - A) ∧
          (QuotientAddGroup.mk (axisProjection i (c - A)) : CylAxisSquareTorus G i) ∈ d.val.support
    (∀ z, z ∈ nbhd2 (cylAxisSupportLift G i d.val.support) ↔
      ∃ (c : Cube) (w : Square), anchored c ∧ w ∈ nbhd2 {axisPlanePoint i c} ∧
        (QuotientAddGroup.mk z : CylAxisSquareTorus G i) =
          QuotientAddGroup.mk (w - axisProjection i A)) ∧
    (∀ z, z ∈ nbhd2 (cylAxisSupportLift G' i (e d).val.support) ↔
      ∃ (c : Cube) (w : Square), anchored c ∧ w ∈ nbhd2 {axisPlanePoint i c} ∧
        (QuotientAddGroup.mk z : CylAxisSquareTorus G' i) =
          QuotientAddGroup.mk (w - axisProjection i D)) ∧
    (∀ c, IsWCube W c → σ (c - A) ≠ τ (c - A) →
      ((QuotientAddGroup.mk (axisProjection i (c - A)) : CylAxisSquareTorus G i) ∈ d.val.support ↔
        (QuotientAddGroup.mk (axisProjection i (c - D)) : CylAxisSquareTorus G' i) ∈
          (e d).val.support))

/-- Translating a transverse coordinate and its center preserves the two-square collar. -/
theorem axisCollar_sub_mem_iff (i : Fin 3) (c a : Cube) (z : Square) :
    z - axisProjection i a ∈ nbhd2 {axisPlanePoint i (c - a)} ↔
      z ∈ nbhd2 {axisPlanePoint i c} := by
  have hs (x : Square) (y : Square) :
      sqStarDist (x - y) (axisProjection i c - y) = sqStarDist x (axisProjection i c) := by
    simpa only [sub_eq_add_neg] using starDistance_shift x (axisProjection i c) (-y)
  constructor
  · intro hz
    obtain ⟨v, hv, hd⟩ := mem_nbhd2_exists hz
    rw [Set.mem_singleton_iff.mp hv] at hd
    change sqStarDist (z - axisProjection i a) (axisProjection i (c - a)) ≤ 2 at hd
    rw [map_sub, hs] at hd
    exact mem_nbhd2_of_sqStarDist_le (a := axisPlanePoint i c) (by simp) hd
  · intro hz
    obtain ⟨v, hv, hd⟩ := mem_nbhd2_exists hz
    rw [Set.mem_singleton_iff.mp hv] at hd
    apply mem_nbhd2_of_sqStarDist_le (a := axisPlanePoint i (c - a)) (by simp)
    change sqStarDist (z - axisProjection i a) (axisProjection i (c - a)) ≤ 2
    rwa [map_sub, hs]

private theorem ownerCollar_shifted_readout {L : Type} [AddCommGroup L] {G : L →+ Cube}
    (i : Fin 3) {τ σ : Cube → Bool} {F : Finset (CylAxisDefect G i τ)}
    (hF : CylAxisDefectFamilySeparated F)
    (hp : combineCylAxisDefectFamily G i τ F hF = σ)
    {W : Set HexVertex} (hc : AuxiliaryOwnerCollarsOnLift F W)
    (A : Cube) (hA : diagProj A = 0) (d : ↥F) (z : Square) :
    z ∈ nbhd2 (cylAxisSupportLift G i d.val.support) ↔
      ∃ (c : Cube) (w : Square),
        (IsWCube W c ∧ σ (c - A) ≠ τ (c - A) ∧
          (QuotientAddGroup.mk (axisProjection i (c - A)) : CylAxisSquareTorus G i) ∈ d.val.support) ∧
        w ∈ nbhd2 {axisPlanePoint i c} ∧
        (QuotientAddGroup.mk z : CylAxisSquareTorus G i) =
          QuotientAddGroup.mk (w - axisProjection i A) := by
  rw [hc d z]
  constructor
  · rintro ⟨c, w, hcW, hdiff, hw, he⟩
    have hs : axisPlanePoint i c ∈ cylAxisSupportLift G i d.val.support := by
      rw [← d.val.supportLiftEq, axisDefectSupport_eq_changedCube_image]
      exact ⟨c, hdiff, rfl⟩
    refine ⟨c + A, w + axisProjection i A, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro j
      rw [hexTri_vertical _ _ hA]
      exact hcW j
    · rw [add_sub_cancel_right, ← hp]
      exact ownerChange_is_patchChange F hF d hdiff
    · rw [add_sub_cancel_right]
      exact hs
    · apply (axisCollar_sub_mem_iff i (c + A) A _).mp
      simpa only [add_sub_cancel_right] using hw
    · simpa only [add_sub_cancel_right] using he
  · rintro ⟨c, w, ⟨hcW, hdiff, hs⟩, hw, he⟩
    refine ⟨c - A, w - axisProjection i A, ?_, ?_, (axisCollar_sub_mem_iff i c A w).mpr hw, he⟩
    · intro j
      have hneg : diagProj (-A) = 0 := by
        have h := diagProj_add' A (-A)
        rw [add_neg_cancel, hA, zero_add] at h
        exact h.symm
      rw [sub_eq_add_neg, hexTri_vertical _ _ hneg]
      exact hcW j
    · rwa [← hp, combineCylAxisDefectFamily_eq_on_support F hF d.val d.property _ hs] at hdiff

private theorem matchedOwnerCollars_of_copy {L : Type} [AddCommGroup L] {G G' : L →+ Cube}
    (i : Fin 3) {τ σ τ' σ' : Cube → Bool}
    {F : Finset (CylAxisDefect G i τ)} {F' : Finset (CylAxisDefect G' i τ')}
    (hF : CylAxisDefectFamilySeparated F) (hF' : CylAxisDefectFamilySeparated F')
    (hp : combineCylAxisDefectFamily G i τ F hF = σ)
    (hp' : combineCylAxisDefectFamily G' i τ' F' hF' = σ')
    {W : Set HexVertex} (hc : AuxiliaryOwnerCollarsOnLift F W)
    (hc' : AuxiliaryOwnerCollarsOnLift F' W)
    {A D : Cube} (hA : diagProj A = 0) (hD : diagProj D = 0)
    (hcopy : ∀ c, IsWCube W c → σ' (c - D) = σ (c - A) ∧ τ' (c - D) = τ (c - A))
    (howner : AuxiliaryOwnerSupportMatch i F F' σ W A D) :
    ∃ e : ↥F ≃ ↥F', AuxiliaryOwnerCollarMatch i e σ W A D := by
  obtain ⟨e, he⟩ := howner
  refine ⟨e, fun d => ⟨ownerCollar_shifted_readout i hF hp hc A hA d, ?_, he d⟩⟩
  intro z
  rw [ownerCollar_shifted_readout i hF' hp' hc' D hD (e d) z]
  apply exists_congr
  intro c
  apply exists_congr
  intro w
  refine and_congr_left' ?_
  refine and_congr_right fun hW => ?_
  rw [(hcopy c hW).1, (hcopy c hW).2]
  exact and_congr_right fun hdiff => (he d c hW hdiff).symm

/-- The actual copied history represents each paired owner collar by the
same anchored changes on both sides of the common pattern lift
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_historyCopy_with_matchedCollars
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆ P.support)
    (N : HoneycombTorusMatching Λ)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (S₀).localEmbedding N))
    (h₃M : AuxiliarySectorVerticalActive S₀)
    (h₃N : AuxiliarySectorVerticalActive
      (interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N))
    (height : ℤ) :
    let N₀ := interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N
    let N' := N₀.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let T := B.val.history.lower.intermediate
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    let φ := auxiliaryReference S₀
    ∃ X : AuxiliaryInterfaceHistory N₀,
      (∀ c, MeetsW W c →
        X.history.lower.intermediate (c - D) = T (c - A) ∧
        X.history.lower.finalSurface (c - D) = S (c - A) ∧
        X.history.interface (c - D) = I (c - A)) ∧
      AuxiliaryStageCopySupport N' W A D φ T X.history.lower.intermediate ∧
      AuxiliaryStageCopySupport N' W A D φ S X.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport N' W A D φ I X.history.interface ∧
      (∃ e : ↥B.val.history.lower.outerDefects ≃ ↥X.history.lower.outerDefects,
        AuxiliaryOwnerCollarMatch 0 e T W A D) ∧
      (∃ e : ↥B.val.history.lower.innerDefects ≃ ↥X.history.lower.innerDefects,
        AuxiliaryOwnerCollarMatch 1 e S W A D) ∧
      (∃ e : ↥B.val.history.verticalDefects ≃ ↥X.history.verticalDefects,
        AuxiliaryOwnerCollarMatch 2 e I W A D) := by
  intro N₀ N' a b A D W T S I φ
  obtain ⟨X, hcopy, hT, hS, hI, h₀, h₁, h₂, hc₀, hc₁, hc₂⟩ :=
    auxiliaryNormalizedBlock_historyCopy_with_ownerCollars U s B P hP root hM hW
      N hN h₃M h₃N height
  obtain ⟨hs₀, hs₁, hs₂⟩ :=
    auxiliaryNormalizedBlock_ownerCollar_representatives U s B P hP root hW
  have hA : diagProj A = 0 := by simp [A, diagProj]
  have hD : diagProj D = 0 := by simp [D, diagProj]
  have meets (c : Cube) (hc : IsWCube W c) : MeetsW W c := ⟨0, hc 0⟩
  have hφ (c : Cube) (hc : IsWCube W c) :
      matchingSurface N' (c - D) = φ (c - A) :=
    (auxiliaryRootedReference_spin_eq_of_meets (S₀).planeMatching N' P hM hN
      root height c (meets c hc)).symm
  refine ⟨X, hcopy, hT, hS, hI, ?_, ?_, ?_⟩
  · exact matchedOwnerCollars_of_copy 0 B.val.history.lower.outerSeparated
      X.history.lower.outerSeparated B.val.history.lower.intermediateIsPatch.symm
      X.history.lower.intermediateIsPatch.symm hs₀ hc₀ hA hD
      (fun c hc => ⟨(hcopy c (meets c hc)).1, hφ c hc⟩) h₀
  · exact matchedOwnerCollars_of_copy 1 B.val.history.lower.innerSeparated
      X.history.lower.innerSeparated B.val.history.lower.finalIsPatch.symm
      X.history.lower.finalIsPatch.symm hs₁ hc₁ hA hD
      (fun c hc => ⟨(hcopy c (meets c hc)).2.1, (hcopy c (meets c hc)).1⟩) h₁
  · exact matchedOwnerCollars_of_copy 2 B.val.history.verticalSeparated
      X.history.verticalSeparated B.val.history.interfaceIsPatch.symm
      X.history.interfaceIsPatch.symm hs₂ hc₂ hA hD
      (fun c hc => ⟨(hcopy c (meets c hc)).2.2, (hcopy c (meets c hc)).2.1⟩) h₂

end TiltedIsing.Impl.RG
