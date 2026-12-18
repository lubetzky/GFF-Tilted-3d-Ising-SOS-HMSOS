-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockBaseOverlap
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLift
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockConnectivity
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockFirstExit
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPatternFaces
import TiltedIsing.Impl.Interface.InterfacePerturbedCylOldFootprints
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion

/-! # Expanded footprints of copied histories -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.ContourTransferRegion
open scoped Classical

/-- The expanded footprint closes the old face support and the union of changed cubes. -/
theorem auxiliaryExpandedFootprint_eq {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
    (C : AuxiliaryHistoryBaseComponent X) :
    cylInterfaceExpandedFootprint X.history C =
      interfaceReferenceTilingClosure (auxiliaryReference S)
        (projectedFootprintTriangleSupport
          (cylInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects C).1 ∪
          projectCubeSet {c | auxiliaryRestrictedStageChange X C c}) := by
  unfold cylInterfaceExpandedFootprint
  dsimp only
  congr 1
  ext v
  constructor
  · rintro (((hv | ⟨c, hc, hv⟩) | ⟨c, hc, hv⟩) | ⟨c, hc, hv⟩)
    · exact Or.inl hv
    · exact Or.inr ⟨c, Or.inl hc, hv⟩
    · exact Or.inr ⟨c, Or.inr (Or.inl hc), hv⟩
    · exact Or.inr ⟨c, Or.inr (Or.inr hc), hv⟩
  · rintro (hv | ⟨c, (hc | hc | hc), hv⟩)
    · exact Or.inl (Or.inl (Or.inl hv))
    · exact Or.inl (Or.inl (Or.inr ⟨c, hc, hv⟩))
    · exact Or.inl (Or.inr ⟨c, hc, hv⟩)
    · exact Or.inr ⟨c, hc, hv⟩

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

private theorem referenceFace_in_window
    (B : AuxiliaryNormalizedBlock S₀) (f : OrientedReferenceFace)
    (hf : f ∈ orientedReferenceFaces (auxiliaryReference S₀))
    (hp : (U.auxiliaryPlaquetteEquiv s).symm (interfaceCylinderPlaquetteProjection S₀ f.1) ∈
      auxiliaryNormalizedBlockFootprint U s B)
    {v : HexVertex} (hv : v ∈ projectedPlaquetteTriangles f.1) :
    quotientHex Λ v ∈ auxiliaryContactWindowTriangleSupport U s
      (auxiliaryNormalizedBlockFootprint U s B) := by
  let e := U.auxiliaryPlaquetteEquiv s
  let p := e.symm (interfaceCylinderPlaquetteProjection S₀ f.1)
  let r : ↥(interfacePerturbedContactFaces U s (auxiliaryReference S₀)) :=
    ⟨p, auxiliaryHistoryExpandedFaces_contact_subset U s B.val hp⟩
  apply (mem_auxiliaryContactWindowTriangleSupport_iff U s _ _).mpr
  refine ⟨r, hp, ?_⟩
  obtain ⟨_, hface⟩ := orientedReferenceFace_positive_of_monotone _
    (auxiliaryReference_isMonotone S₀) f hf
  rw [auxiliaryContactReferenceTile_eq_projectPeriodicTile U s _ _ hface r
    (e.apply_symm_apply _), periodicTileEdge_project _ _ _ _ (plaquetteEdge_adj _ _)]
  simpa [projectedPlaquetteTriangles, Sym2.mem_iff] using
    (Set.mem_image_of_mem (quotientHex Λ) (show v ∈ (projectedPlaquetteTriangles f.1 : Set _) from hv))

/-- Every projected triangle of an expanded face belongs to the block window. -/
theorem auxiliaryNormalizedBlock_expandedFace_in_window
    (B : AuxiliaryNormalizedBlock S₀) (C : AuxiliaryHistoryBaseComponent B.val)
    (f : OrientedReferenceFace) (hf : f ∈ cylInterfaceExpandedFootprint B.val.history C)
    {v : HexVertex} (hv : v ∈ projectedPlaquetteTriangles f.1) :
    quotientHex Λ v ∈ auxiliaryContactWindowTriangleSupport U s
      (auxiliaryNormalizedBlockFootprint U s B) := by
  apply referenceFace_in_window U s B f hf.1 _ hv
  have hC : cylOrientedFace (auxiliaryPeriodMap S₀) f ∈ auxiliaryHistoryExpandedFootprint B.val C := by
    rw [← Finset.mem_coe, auxiliaryHistoryExpandedFootprint, Set.Finite.coe_toFinset]
    exact ⟨f, hf, rfl⟩
  have hE : cylOrientedFace (auxiliaryPeriodMap S₀) f ∈ auxiliaryHistoryExpandedFaces B.val := by
    unfold auxiliaryHistoryExpandedFaces
    rw [Finset.mem_biUnion]
    exact ⟨C, Finset.mem_univ _, hC⟩
  exact Finset.mem_image_of_mem _ hE

/-- The same copied base-component map carries the whole expanded
footprint forward on the common lift, including tiles added by changes
at the three inverse sorting stages (§3.3.6 [`sec:interface-perturbed-projected-history`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryGas_historyBlock_copy_expandedFootprints
    (h₃M : AuxiliarySectorVerticalActive S₀) (t : ℝ)
    (g : (auxiliaryNormalizedGasData U s t).Config)
    (B : AuxiliaryNormalizedBlock S₀) (hB : Sum.inl B ∈ g.support)
    (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hWin : (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (auxiliaryGasPatternTiles U s t g) : Set _) ⊆ P.support)
    (N : HoneycombTorusMatching Λ) (hTiles : auxiliaryGasPatternTiles U s t g ⊆ canonicalMatchingTiles N)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (S₀).localEmbedding N))
    (height : ℤ) :
    let N₀ := interfaceMatchingSectorOf (S₀).n (S₀).Θ₁ (S₀).Θ₂ (S₀).localEmbedding N
    let N' := N₀.planeMatching
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N' root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let t' := A - D
    let T := B.val.history.lower.intermediate
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    let φ := auxiliaryReference S₀
    let shift (f : OrientedReferenceFace) : OrientedReferenceFace :=
      (interfaceTranslateBond t' f.1, f.2)
    ∃ X : AuxiliaryInterfaceHistory N₀,
      AuxiliaryStageCopySupport N' W A D φ T X.history.lower.intermediate ∧
      AuxiliaryStageCopySupport N' W A D φ S X.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport N' W A D φ I X.history.interface ∧
      X.history.excess = B.val.history.excess ∧
      ∃ Q : AuxiliaryHistoryBaseComponent B.val → AuxiliaryHistoryBaseComponent X,
        Function.Surjective Q ∧ ∀ C f, IsWBond W f.1 →
          f ∈ cylInterfaceExpandedFootprint B.val.history C →
          shift f ∈ cylInterfaceExpandedFootprint X.history (Q C) := by
  intro N₀ N' a b A D W t' T S I φ shift
  let H := B.val.history.lower
  let F := B.val.history.verticalDefects
  have hW := auxiliaryGas_historyBlock_window_subset U s t g B hB P hWin
  obtain ⟨X, hT, hS, hI, hEnergy, href, Q, hQ, hold, hchanges⟩ :=
    auxiliaryGas_historyBlock_copy_baseOverlap U s h₃M t g B hB P hP root
      hM hWin N hTiles hN height
  have hdiag : diagProj t' = 0 := by simp [t', A, D, Prod.sub_def, diagProj]
  have plaquette (f : OrientedReferenceFace) :
      plaquetteEdge (shift f).1.1 (shift f).1.2 = plaquetteEdge f.1.1 f.1.2 := by
    change plaquetteEdge (f.1.1 + t') f.1.2 = _
    rw [plaquetteEdge_translate, hdiag]
    simp [translateHex]
  have htri (f : OrientedReferenceFace) :
      projectedPlaquetteTriangles (shift f).1 = projectedPlaquetteTriangles f.1 := by
    unfold projectedPlaquetteTriangles
    rw [plaquette f]
  have cubeLift (C : AuxiliaryHistoryBaseComponent B.val) (c : Cube)
      (hc : auxiliaryRestrictedStageChange B.val C c) (hcW : MeetsW W c) : IsWCube W c := by
    have active : T c ≠ φ c ∨ S c ≠ φ c ∨ I c ≠ φ c := by
      rcases (auxiliaryRestrictedStageChanges_iff_owner B.val h₃M C c).mp hc with
        ⟨d, _, hd⟩ | ⟨d, _, hd⟩ | ⟨d, _, hd⟩
      · have h := cyl_patch_changed_spin_of_member H.outerDefects H.outerSeparated d.val d.property c hd
        exact Or.inl (fun he => h ((congrFun H.intermediateIsPatch c).symm.trans he))
      · have h := cyl_patch_changed_spin_of_member H.innerDefects H.innerSeparated d.val d.property c hd
        have hd' : S c ≠ T c := fun he => h ((congrFun H.finalIsPatch c).symm.trans he)
        by_cases ht : T c = φ c
        · exact Or.inr (Or.inl (ht ▸ hd'))
        · exact Or.inl ht
      · have h := cyl_patch_changed_spin_of_member F B.val.history.verticalSeparated d.val d.property c hd
        have hd' : I c ≠ S c := fun he => h ((congrFun B.val.history.interfaceIsPatch c).symm.trans he)
        by_cases hs : S c = φ c
        · exact Or.inr (Or.inr (hs ▸ hd'))
        · exact Or.inr (Or.inl hs)
    have cover (j : Fin 6) : hexTri c j ∈ P.liftSupport := by
      rcases active with ht | hs | hi
      · exact hW (auxiliaryNormalizedBlock_stageChange_in_window U s B T
          (Or.inl rfl) c ht (hexTri_mem_projection c j))
      · exact hW (auxiliaryNormalizedBlock_stageChange_in_window U s B S
          (Or.inr (Or.inl rfl)) c hs (hexTri_mem_projection c j))
      · exact hW (auxiliaryNormalizedBlock_stageChange_in_window U s B I
          (Or.inr (Or.inr rfl)) c hi (hexTri_mem_projection c j))
    obtain ⟨j, hj⟩ := hcW
    exact hexTri_all_mem_of_one (fun _ _ hx hy he => liftComponent_closed P root hx hy he)
      c cover hj
  refine ⟨X, hT, hS, hI, hEnergy, Q, hQ, ?_⟩
  intro C f hfW hf
  rw [auxiliaryExpandedFootprint_eq] at hf ⊢
  obtain ⟨hf, v, hv, hvold | ⟨c, hc, hvc⟩⟩ := hf
  · obtain ⟨q, hq, hvq⟩ := hvold
    have hvq' := (mem_projectedPlaquetteTriangles_iff q.1 v).mpr hvq
    have qW : IsWBond W q.1 := projectedFace_in_lift_of_one P root q.1
      (fun w hw => hW (auxiliaryNormalizedBlock_expandedFace_in_window U s B C q (cylInterfaceExpandedFootprint_old_subset _ _ hq) hw))
      hvq' (hfW v hv)
    refine ⟨(href f hfW).mp hf, v, ?_, Or.inl ⟨shift q, hold C q qW hq, ?_⟩⟩
    · rwa [htri]
    · change v = (plaquetteEdge (shift q).1.1 (shift q).1.2).1 ∨
        v = (plaquetteEdge (shift q).1.1 (shift q).1.2).2
      rwa [plaquette]
  · obtain ⟨j, hj⟩ := cubeProjection_mem_hexTri hvc
    have hcW := cubeLift C c hc ⟨j, hj ▸ hfW v hv⟩
    have hA : diagProj A = 0 := by simp [A, diagProj]
    have hcA : IsWCube W (c + A) := fun k => by rw [hexTri_vertical _ _ hA]; exact hcW k
    have hchange := hchanges C (c + A) hcA ((add_sub_cancel_right c A).symm ▸ hc)
    have hshift : c + A - D = c + t' := by dsimp [t']; abel
    rw [hshift] at hchange
    refine ⟨(href f hfW).mp hf, v, ?_, Or.inr ⟨c + t', hchange, ?_⟩⟩
    · rwa [htri]
    · rw [hj, ← hexTri_vertical c t' hdiag j]
      exact hexTri_mem_projection (c + t') j

end TiltedIsing.Impl.RG
