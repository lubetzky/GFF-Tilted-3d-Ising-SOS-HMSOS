-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockConnectivity
public import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedFootprintsAttachment
public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationContourTransfer
import TiltedIsing.Impl.Interface.DiagonalProjectionLines
import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedFootprintsConnectedness
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationPatternRegion
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorLabelIncidence
import TiltedIsing.Impl.Sos.PositiveBudgetLayerSums

/-! # Anchoring changed cubes of actual auxiliary blocks -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

/-- Each of the six diagonal triangles of a cube belongs to its projection. -/
theorem hexTri_mem_projection (c : Cube) (k : Fin 6) :
    hexTri c k ∈ cubeProjectionTriangles c :=
  Finset.mem_biUnion.mpr ⟨(hexLineDir k 0, true), Finset.mem_univ _, (hexTri_line c k).1⟩

/-- The common reference tile of even one triangle of a cube determines its
reference spin. The argument follows the generic diagonal line through the
triangle, with no bound on the distance to its reference face. -/
theorem auxiliaryRootedReference_spin_eq_of_meets {Λ : AddSubgroup HexCoord}
    (M N : PeriodicHoneycombMatching Λ) (P : TorusPartialMatching Λ)
    (hM : P.ContainedIn M) (hN : P.ContainedIn N) (root : P.liftSupport)
    (height : ℤ) (c : Cube) (hc : MeetsW (P.liftComponent root) c) :
    let m := height - matchingHeight M root.val.1
    let n := height - matchingHeight N root.val.1
    matchingSurface M (c - (m, m, m)) = matchingSurface N (c - (n, n, n)) := by
  intro m n
  obtain ⟨j, hjmem⟩ := hc
  let v := hexTri c j
  have hv : v ∈ P.liftComponent root := hjmem
  have hcproj : v ∈ cubeProjectionTriangles c := hexTri_mem_projection c j
  obtain ⟨i, hi⟩ := hv.1
  have hmate : M.mate v ∈ P.liftComponent root := by
    refine liftComponent_closed P root hv ?_ (M.adjacent v)
    change quotientHex Λ (M.mate v) ∈ P.support
    refine ⟨i, ?_⟩
    have he : M.mate v = lozengeNeighbor v i := congrArg (lozengeNeighbor v) (hM v i hi)
    rw [he, ← quotientNeighbor_mk]
    exact P.paired _ _ hi
  have hblack : ∃ p, blackVertex p ∈ P.liftComponent root ∧
      (v = blackVertex p ∨ v = M.mate (blackVertex p)) := by
    rcases hv' : v with ⟨p, color⟩
    cases color
    · obtain ⟨l, hl⟩ := (honeycomb_adj_white_iff p _).mp (hv' ▸ M.adjacent v)
      refine ⟨honeycombWhiteNeighborCoord p l, ?_, Or.inr ?_⟩
      · rw [← hl]
        exact hv' ▸ hmate
      · rw [← hl, M.involutive]
    · refine ⟨p, ?_, Or.inl rfl⟩
      change (p, true) ∈ P.liftComponent root
      rwa [← hv']
  obtain ⟨p, hp, hvp⟩ := hblack
  let face := auxiliaryRootedReferenceFace M root.val.1 height p
  have hfaceN : face = auxiliaryRootedReferenceFace N root.val.1 height p :=
    auxiliaryRootedReferenceFace_eq_on_component M N P hM hN root height p hp
  have hfaceProj : v ∈ projectedPlaquetteTriangles face := by
    change v ∈ (projectedPlaquetteTriangles
      (interfaceTranslateBond (m, m, m)
        (matchingFaceCube M p, M.val (blackVertex p))) : Set HexVertex)
    rw [projectedPlaquetteTriangles_translateBond, show diagProj (m, m, m) = 0 by simp [diagProj]]
    refine ⟨v, ?_, by rcases v with ⟨p, b⟩; simp [translateHex]⟩
    simpa [projectedPlaquetteTriangles, matchingFaceCube_edge] using hvp
  let A : Cube := (m, m, m)
  let D : Cube := (n, n, n)
  let μ (x : Cube) := matchingSurface M (x - A)
  let ν (x : Cube) := matchingSurface N (x - D)
  have hboundary (Q : PeriodicHoneycombMatching Λ) (a : ℤ) :
      let b := interfaceTranslateBond (a, a, a) (matchingFaceCube Q p, Q.val (blackVertex p))
      matchingSurface Q (b.1 - (a, a, a)) = true ∧
        matchingSurface Q (b.1 + TiltedIsing.unitVec b.2 - (a, a, a)) = false := by
    dsimp [interfaceTranslateBond]
    rw [add_right_comm (matchingFaceCube Q p), add_sub_cancel_right, add_sub_cancel_right]
    exact matchingFaceCube_surface Q p
  have hm : μ face.1 = true ∧ μ (face.1 + TiltedIsing.unitVec face.2) = false := hboundary M m
  have hn : ν face.1 = true ∧ ν (face.1 + TiltedIsing.unitVec face.2) = false := by
    rw [hfaceN]
    exact hboundary N n
  have mono (Q : PeriodicHoneycombMatching Λ) (d : Cube) :
      Monotone3 (fun x => matchingSurface Q (x - d)) := by
    intro x k hx
    change matchingSurface Q (x - TiltedIsing.unitVec k - d) = true
    rw [show x - TiltedIsing.unitVec k - d = x - d - TiltedIsing.unitVec k by abel]
    exact matchingSurface_monotone Q (x - d) k hx
  obtain ⟨jface, hface⟩ := (projectedPlaquette_mem_iff_lineBond v face).mp hfaceProj
  obtain ⟨jcube, hcube⟩ := (cubeProjection_mem_iff_lineCube v c).mp hcproj
  have h0 : diagonalLineCube v jface = face.1 := (congrArg Prod.fst hface)
  have h1 : diagonalLineCube v (jface + 1) = face.1 + TiltedIsing.unitVec face.2 := by
    rw [← diagonalLineBond_target, hface]
  have hmAnti := diagonalLine_reference_antitone μ (mono M A) v
  have hnAnti := diagonalLine_reference_antitone ν (mono N D) v
  change μ c = ν c
  rw [← hcube]
  by_cases hj : jcube ≤ jface
  · have hm0 : μ (diagonalLineCube v jface) = true := by rw [h0]; exact hm.1
    have hn0 : ν (diagonalLineCube v jface) = true := by rw [h0]; exact hn.1
    exact (hmAnti hj hm0).trans (hnAnti hj hn0).symm
  · have hj' : jface + 1 ≤ jcube := by omega
    have noTrue (f : Cube → Bool)
        (hf : Antitone (fun k : ℤ => f (diagonalLineCube v k) = true))
        (h : f (face.1 + TiltedIsing.unitVec face.2) = false) :
        f (diagonalLineCube v jcube) = false := by
      cases he : f (diagonalLineCube v jcube)
      · rfl
      · have hbad := hf hj' he
        change f (diagonalLineCube v (jface + 1)) = true at hbad
        rw [h1, h] at hbad
        cases hbad
    exact (noTrue μ hmAnti hm.2).trans (noTrue ν hnAnti hn.2).symm

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- An actual block whose window is contained in a connected quotient
pattern can move each changed cube at all three stages into the selected
lift of that pattern. A cylinder period moves the entire cube, and any
diagonal height shift can be imposed at the same time (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_stageChange_lifts
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support) (σ : Cube → Bool)
    (hσ : σ = B.val.history.lower.intermediate ∨ σ = B.val.history.lower.finalSurface ∨
      σ = B.val.history.interface)
    (c : Cube) (hc : σ c ≠ auxiliaryReference S₀ c) (heightShift : ℤ) :
    ∃ d : Λ, IsWCube (P.liftComponent root)
      (c + auxiliaryPeriodMap S₀ d + (heightShift, heightShift, heightShift)) := by
  have hcovered (k : Fin 6) : quotientHex Λ (hexTri c k) ∈ P.support :=
    hW (auxiliaryNormalizedBlock_stageChange_in_window U s B σ hσ c hc (hexTri_mem_projection c k))
  obtain ⟨v, hv, he⟩ := liftComponent_projects_onto_support P hP root (hcovered 0)
  obtain ⟨hd, hcolor⟩ := (quotientHex_eq_iff Λ v (hexTri c 0)).mp he
  let d : Λ := ⟨v.1 - (hexTri c 0).1, hd⟩
  let w := c + auxiliaryPeriodMap S₀ d + (heightShift, heightShift, heightShift)
  have hshift (k : Fin 6) : hexTri w k = translateHex d.val (hexTri c k) := by
    change hexTri (c + auxiliaryPeriodMap S₀ d + (heightShift, heightShift, heightShift)) k = _
    rw [hexTri_vertical _ _ (by simp [diagProj]), hexTri_translate,
      show diagProj (auxiliaryPeriodMap S₀ d) = d.val from
        matchingPeriodHom_projection (S₀).planeMatching d]
  have hv' : hexTri w 0 = v := by
    rw [hshift]
    exact Prod.ext (by change (hexTri c 0).1 + (v.1 - (hexTri c 0).1) = v.1; abel) hcolor.symm
  have hw (k : Fin 6) : hexTri w k ∈ P.liftSupport := by
    change quotientHex Λ (hexTri w k) ∈ P.support
    rw [hshift, quotientHex_translate_period d.property]
    exact hcovered k
  exact ⟨d, hexTri_all_mem_of_one
    (fun _ _ hv hu hadj => liftComponent_closed P root hv hu hadj) w hw (hv' ▸ hv)⟩

/-- The raw pattern of an actual gas configuration contains the entire
projected window of every one of its history blocks. -/
theorem auxiliaryGas_historyBlock_window_subset
    (t : ℝ) (g : (auxiliaryNormalizedGasData U s t).Config)
    (B : AuxiliaryNormalizedBlock S₀) (hB : Sum.inl B ∈ g.support)
    (P : TorusPartialMatching Λ)
    (hWin : (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (auxiliaryGasPatternTiles U s t g) : Set _) ⊆ P.support) :
    auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support := by
  intro v hv
  obtain ⟨q, hq, hv⟩ := (mem_auxiliaryContactWindowTriangleSupport_iff U s _ _).mp hv
  apply hWin
  rw [Finset.mem_coe, Lozenge.mem_periodicPatternSupport_iff]
  have hqg : q.val ∈ (auxiliaryNormalizedGasData U s t).pattern g :=
    Finset.mem_biUnion.mpr ⟨Sum.inl B, hB, hq⟩
  exact ⟨auxiliaryContactReferenceTile U s q,
    Finset.mem_map_of_mem _ (Finset.mem_subtype.mpr hqg),
    by simpa [periodicTileEdge, Sym2.mem_iff] using hv⟩

/-- For a block appearing in an actual raw marked configuration, it suffices
that its gas pattern be contained in the common window. No separate support
test on the block's changed cubes is needed. -/
theorem auxiliaryGas_historyBlock_stageChange_lifts
    (t : ℝ) (g : (auxiliaryNormalizedGasData U s t).Config)
    (B : AuxiliaryNormalizedBlock S₀) (hB : Sum.inl B ∈ g.support)
    (P : TorusPartialMatching Λ) (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (root : P.liftSupport)
    (hW : (periodicPatternSupport (S₀).n (S₀).Θ₁ (S₀).Θ₂
      (auxiliaryGasPatternTiles U s t g) : Set _) ⊆ P.support)
    (σ : Cube → Bool)
    (hσ : σ = B.val.history.lower.intermediate ∨ σ = B.val.history.lower.finalSurface ∨
      σ = B.val.history.interface)
    (c : Cube) (hc : σ c ≠ auxiliaryReference S₀ c) (heightShift : ℤ) :
    ∃ d : Λ, IsWCube (P.liftComponent root)
      (c + auxiliaryPeriodMap S₀ d + (heightShift, heightShift, heightShift)) := by
  exact auxiliaryNormalizedBlock_stageChange_lifts U s B P hP root
    (auxiliaryGas_historyBlock_window_subset U s t g B hB P hW) σ hσ c hc heightShift

/-- Every triangle in the diagonal projection of a cube is one of its six triangles. -/
theorem cubeProjection_mem_hexTri {c : Cube} {v : HexVertex}
    (hv : v ∈ cubeProjectionTriangles c) : ∃ k, v = hexTri c k := by
  obtain ⟨⟨i, side⟩, _, hi⟩ := Finset.mem_biUnion.mp hv
  cases side
  · change v ∈ projectedPlaquetteTriangles (c - TiltedIsing.unitVec i, i) at hi
    simpa only [sub_add_cancel] using face_mem_hexTri_succ (c - TiltedIsing.unitVec i) i v hi
  · exact face_mem_hexTri c i v hi

/-- A face neighbor of a fully anchored cube shares a projected triangle. -/
theorem auxiliaryFaceNeighbor_meets {W : Set HexVertex} {c d : Cube}
    (hc : IsWCube W c) (hcd : interfaceCubeFaceAdjacent c d) : MeetsW W d := by
  obtain ⟨v, hc', hd'⟩ := interfaceCubeFaceAdjacent_commonProjectedTriangle hcd
  obtain ⟨i, hi⟩ := cubeProjection_mem_hexTri hc'
  obtain ⟨j, hj⟩ := cubeProjection_mem_hexTri hd'
  exact ⟨j, by rw [← hj, hi]; exact hc i⟩

/-- Once the initial changed cube is anchored, the entire same-sign prefix
of an actual third-stage first-exit path remains in that lift. Edge steps
use the honeycomb adjacency between the two cube projections (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_thirdSignReach_in_lift
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ) (root : P.liftSupport)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    {c d : Cube} (hc : IsWCube (P.liftComponent root) c)
    (hd : d ∈ interfaceThirdStageSignReach B.val.history.interface B.val.history.lower.finalSurface c) :
    IsWCube (P.liftComponent root) d := by
  let I := B.val.history.interface
  let S := B.val.history.lower.finalSurface
  let W := P.liftComponent root
  have support (x : Cube) (hx : I x ≠ S x) (k : Fin 6) : hexTri x k ∈ P.liftSupport := by
    have hproj := hexTri_mem_projection x k
    apply hW
    by_cases h : I x = auxiliaryReference S₀ x
    · exact auxiliaryNormalizedBlock_stageChange_in_window U s B S (Or.inr (Or.inl rfl)) x
        (fun he => hx (h.trans he.symm)) hproj
    · exact auxiliaryNormalizedBlock_stageChange_in_window U s B I (Or.inr (Or.inr rfl)) x h hproj
  change Relation.ReflTransGen (fun x y =>
    interfaceThirdStageSignRegion I S c x ∧ interfaceThirdStageSignRegion I S c y ∧
      TiltedIsing.StarAdj x y) c d at hd
  induction hd with
  | refl => exact hc
  | @tail x y _ hxy ih =>
    have hy := support y hxy.2.1.2
    obtain ⟨u, hu, v, hv, huv⟩ := interfaceCubeProjection_supports_touch_of_starAdj hxy.2.2
    obtain ⟨i, rfl⟩ := cubeProjection_mem_hexTri hu
    obtain ⟨j, rfl⟩ := cubeProjection_mem_hexTri hv
    have hj : hexTri y j ∈ W := huv.elim (fun h => h ▸ ih i)
      (fun h => liftComponent_closed P root (ih i) (hy j) h)
    exact hexTri_all_mem_of_one (fun _ _ hv hw h => liftComponent_closed P root hv hw h) y hy hj

/-- Two representatives of a cube in the selected lift differ by a period
in the component stabilizer. This checks that copying its orbit between
the two actual matching cylinders is independent of the representative. -/
theorem auxiliaryBlockLift_period_eq {L₀ : AddSubgroup HexCoord}
    (M N : PeriodicHoneycombMatching L₀) (P : TorusPartialMatching L₀)
    (hP : ((quotientHoneycomb L₀).induce P.support).Connected)
    (hM : P.ContainedIn M) (hN : P.ContainedIn N) (root : P.liftSupport)
    (d : L₀) {c : Cube}
    (hc : IsWCube (P.liftComponent root) c)
    (hd : MeetsW (P.liftComponent root) (c + matchingPeriodHom N d)) :
    matchingPeriodHom M d = matchingPeriodHom N d := by
  obtain ⟨k, hk⟩ := hd
  rw [hexTri_translate, diagProj_matchingPeriodHom N d] at hk
  have hstab : d ∈ P.componentStabilizer root :=
    mem_componentStabilizer_of_meet P root d.property (hc k) hk
  exact periodMapStabilizer P hP M N hM hN root ⟨d, hstab⟩

/-- Copy an actual history stage by placing its changed spins on the
selected lift, then periodically extending them to the destination
cylinder. On that lift the copied spins agree with the original spins
after both reference heights have been aligned (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_stageCopy
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N)
    (σ : Cube → Bool)
    (hσ : σ = B.val.history.lower.intermediate ∨ σ = B.val.history.lower.finalSurface ∨
      σ = B.val.history.interface)
    (height : ℤ) :
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N root.val.1
    ∃ τ : Cube → Bool, CylPeriodic (matchingPeriodHom N) τ ∧
      (∀ c, MeetsW (P.liftComponent root) c →
        τ (c - (b, b, b)) = σ (c - (a, a, a))) ∧
      (∀ c, τ (c - (b, b, b)) ≠ matchingSurface N (c - (b, b, b)) ↔
        ∃ d : Λ, let x := c - matchingPeriodHom N d
          IsWCube (P.liftComponent root) x ∧
            σ (x - (a, a, a)) ≠ auxiliaryReference S₀ (x - (a, a, a))) := by
  intro a b
  let A : Cube := (a, a, a)
  let D : Cube := (b, b, b)
  let W := P.liftComponent root
  let M := (S₀).planeMatching
  have hσper : CylPeriodic (matchingPeriodHom M) σ := by
    rcases hσ with rfl | rfl | rfl
    · exact B.val.history.lower.intermediatePeriodic.1
    · exact B.val.history.lower.finalPeriodic.1
    · exact B.val.history.interfaceAdmissible.1
  let changed (c : Cube) : Prop := ∃ d : Λ,
    IsWCube W (c - matchingPeriodHom N d) ∧
      σ (c - matchingPeriodHom N d - A) ≠ matchingSurface M (c - matchingPeriodHom N d - A)
  have hper (d : Λ) (c : Cube) : changed (c + matchingPeriodHom N d) ↔ changed c := by
    constructor
    · rintro ⟨e, he⟩
      refine ⟨e - d, ?_⟩
      rwa [map_sub, show c - (matchingPeriodHom N e - matchingPeriodHom N d) =
        c + matchingPeriodHom N d - matchingPeriodHom N e by abel]
    · rintro ⟨e, he⟩
      refine ⟨e + d, ?_⟩
      rwa [map_add, show c + matchingPeriodHom N d - (matchingPeriodHom N e + matchingPeriodHom N d) =
        c - matchingPeriodHom N e by abel]
  let τ (x : Cube) := if changed (x + D) then !(matchingSurface N x) else matchingSurface N x
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro d x
    change (if changed (x + matchingPeriodHom N d + D) then
      !(matchingSurface N (x + matchingPeriodHom N d)) else
      matchingSurface N (x + matchingPeriodHom N d)) = _
    rw [add_right_comm x _ D, hper, matchingSurface_periodic]
  · intro c hc
    have hchanged : changed c ↔ σ (c - A) ≠ matchingSurface M (c - A) := by
      constructor
      · rintro ⟨d, hd, he⟩
        have hsum : c - matchingPeriodHom N d + matchingPeriodHom N d = c := sub_add_cancel _ _
        have hdest : MeetsW W (c - matchingPeriodHom N d + matchingPeriodHom N d) := hsum.symm ▸ hc
        have hperiod := auxiliaryBlockLift_period_eq M N P hP hM hN root d hd hdest
        have hcube : c - matchingPeriodHom N d - A + matchingPeriodHom M d = c - A := by
          rw [hperiod]
          abel
        rwa [← hσper d (c - matchingPeriodHom N d - A),
          ← matchingSurface_periodic M d (c - matchingPeriodHom N d - A), hcube] at he
      · intro h
        have htri (k : Fin 6) : hexTri c k ∈ P.liftSupport := by
          have he : c - A + A = c := sub_add_cancel _ _
          have hA : diagProj A = 0 := by simp [A, diagProj]
          change quotientHex Λ (hexTri c k) ∈ P.support
          rw [← he, hexTri_vertical _ _ hA]
          exact hW (auxiliaryNormalizedBlock_stageChange_in_window U s B σ hσ (c - A) h
            (hexTri_mem_projection (c - A) k))
        obtain ⟨k, hk⟩ := hc
        have hfull : IsWCube W c := hexTri_all_mem_of_one
          (fun _ _ hv hu hadj => liftComponent_closed P root hv hu hadj) c htri hk
        exact ⟨0, by simpa using hfull, by simpa using h⟩
    have href : matchingSurface M (c - A) = matchingSurface N (c - D) :=
      auxiliaryRootedReference_spin_eq_of_meets M N P hM hN root height c hc
    change (if changed (c - D + D) then !(matchingSurface N (c - D)) else
      matchingSurface N (c - D)) = σ (c - A)
    rw [sub_add_cancel, hchanged, ← href]
    cases matchingSurface M (c - A) <;> cases σ (c - A) <;> simp
  · intro c
    change (if changed (c - D + D) then !(matchingSurface N (c - D)) else
      matchingSurface N (c - D)) ≠ matchingSurface N (c - D) ↔ changed c
    rw [sub_add_cancel]
    by_cases h : changed c <;> simp only [h, ite_true, ite_false, iff_true, iff_false]
    · cases matchingSurface N (c - D) <;> decide
    · simp

/-- The periodized changed-cube data of a stage copied through a common
pattern lift at the given source and destination height offsets. -/
def AuxiliaryStageCopySupport {L : AddSubgroup HexCoord} (N : PeriodicHoneycombMatching L)
    (W : Set HexVertex) (a b : Cube) (reference σ τ : Cube → Bool) : Prop :=
  ∀ c, τ (c - b) ≠ matchingSurface N (c - b) ↔
    ∃ d : L, let x := c - matchingPeriodHom N d
      IsWCube W x ∧ σ (x - a) ≠ reference (x - a)

private theorem auxiliaryStageCopy_antitone {L : AddSubgroup HexCoord}
    (N : PeriodicHoneycombMatching L) (W : Set HexVertex)
    (σ τ : Cube → Bool) (a b : Cube) (j : Fin 3) (hσ : AntitoneIn j σ)
    (hτ : CylPeriodic (matchingPeriodHom N) τ)
    (hcopy : ∀ c, MeetsW W c → τ (c - b) = σ (c - a))
    (hchanges : ∀ c, τ (c - b) ≠ matchingSurface N (c - b) →
      ∃ d : L, IsWCube W (c - matchingPeriodHom N d)) :
    AntitoneIn j τ := by
  let u := TiltedIsing.unitVec j
  have hstep (x : Cube) : stepCube x j = x + u := by
    fin_cases j <;> simp [u, stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec, Prod.add_def]
  intro x
  rw [hstep]
  let c := x + b
  let G := matchingPeriodHom N
  have compare (d : L) (z : Cube) (hz : MeetsW W (z - G d)) :
      τ (z - b) = σ (z - G d - a) := by
    have he : z - G d - b + G d = z - b := by abel
    rw [← he, hτ]
    exact hcopy _ hz
  have nearby (d : L) (hc : MeetsW W (c - G d)) (hu : MeetsW W (c + u - G d)) :
      τ (x + u) ≤ τ x := by
    have h₀ := compare d c hc
    have h₁ := compare d (c + u) hu
    change τ (x + b - b) = _ at h₀
    rw [add_sub_cancel_right] at h₀
    have hc' : c + u - b = x + u := by dsimp [c]; abel
    rw [hc'] at h₁
    rw [h₀, h₁, show c + u - G d - a = c - G d - a + u by abel, ← hstep]
    exact hσ _
  by_cases hx : τ x = matchingSurface N x
  · by_cases hy : τ (x + u) = matchingSurface N (x + u)
    · rw [hx, hy, ← hstep]
      exact antitoneIn_of_isMonotoneSurface
        (isMonotoneSurface_of_monotone3 (matchingSurface_monotone N)) j x
    · have he : c + u - b = x + u := by dsimp [c]; abel
      obtain ⟨d, hd⟩ := hchanges (c + u) (by rwa [he])
      refine nearby d (auxiliaryFaceNeighbor_meets hd ⟨j, Or.inr ?_⟩) ⟨0, hd 0⟩
      change c + u - G d = c - G d + u
      abel
  · obtain ⟨d, hd⟩ := hchanges c (by simpa only [c, add_sub_cancel_right] using hx)
    refine nearby d ⟨0, hd 0⟩ (auxiliaryFaceNeighbor_meets hd ⟨j, Or.inl ?_⟩)
    change c + u - G d = c - G d + u
    abel

/-- Copy the actual lower graph and final interface with the same alignment.
Their third-stage differences are exactly the periodized differences on the
chosen lift. In particular the periodization introduces no new changed cubes
between these two stages (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_thirdStageCopy
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N) (height : ℤ) :
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N root.val.1
    let W := P.liftComponent root
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    ∃ S' I' : Cube → Bool,
      CylPeriodic (matchingPeriodHom N) S' ∧ CylPeriodic (matchingPeriodHom N) I' ∧
      AntitoneIn 2 S' ∧ (∀ c, MeetsW W c → S' (c - (b, b, b)) = S (c - (a, a, a)) ∧
        I' (c - (b, b, b)) = I (c - (a, a, a))) ∧
      (∀ c, I' (c - (b, b, b)) ≠ S' (c - (b, b, b)) ↔
        ∃ d : Λ, let x := c - matchingPeriodHom N d
          IsWCube W x ∧ I (x - (a, a, a)) ≠ S (x - (a, a, a))) ∧
      AuxiliaryStageCopySupport N W (a, a, a) (b, b, b) (auxiliaryReference S₀) S S' ∧
      AuxiliaryStageCopySupport N W (a, a, a) (b, b, b) (auxiliaryReference S₀) I I' := by
  intro a b W S I
  obtain ⟨S', hS', hS, hSdiff⟩ := auxiliaryNormalizedBlock_stageCopy U s B P hP root hM hW N hN
    S (Or.inr (Or.inl rfl)) height
  obtain ⟨I', hI', hI, hIdiff⟩ := auxiliaryNormalizedBlock_stageCopy U s B P hP root hM hW N hN
    I (Or.inr (Or.inr rfl)) height
  have hSorder : AntitoneIn 2 S' := by
    apply auxiliaryStageCopy_antitone N W S S' (a, a, a) (b, b, b) 2
      B.val.history.lower.finalSos hS' hS
    intro c hc
    obtain ⟨d, hd, _⟩ := (hSdiff c).mp hc
    exact ⟨d, hd⟩
  refine ⟨S', I', hS', hI', hSorder, fun c hc => ⟨hS c hc, hI c hc⟩, ?_, hSdiff, hIdiff⟩
  intro c
  let G := matchingPeriodHom N
  let D : Cube := (b, b, b)
  have compare (d : Λ) (hd : IsWCube W (c - G d)) :
      I' (c - D) ≠ S' (c - D) ↔
        I (c - G d - (a, a, a)) ≠ S (c - G d - (a, a, a)) := by
    have he : c - G d - D + G d = c - D := by abel
    have hm : MeetsW W (c - G d) := ⟨0, hd 0⟩
    change I' (c - D) ≠ S' (c - D) ↔ _
    rw [← he, hI', hS', hI _ hm, hS _ hm]
  constructor
  · intro hc
    have oneChange : I' (c - D) ≠ matchingSurface N (c - D) ∨
        S' (c - D) ≠ matchingSurface N (c - D) := by
      by_contra! he
      exact hc (he.1.trans he.2.symm)
    rcases oneChange with h | h
    · obtain ⟨d, hd, _⟩ := (hIdiff c).mp h
      exact ⟨d, hd, (compare d hd).mp hc⟩
    · obtain ⟨d, hd, _⟩ := (hSdiff c).mp h
      exact ⟨d, hd, (compare d hd).mp hc⟩
  · rintro ⟨d, hd, hchange⟩
    exact (compare d hd).mpr hchange

/-- The two lower graphs of an actual auxiliary block copy with their
retained monotonicity. Their relative disagreement is exactly the
periodization of the anchored second-stage changes. In particular, an
identity stage of the source stays an identity on the copied piece
(Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_lowerStageCopy
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (S₀).planeMatching)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (N : PeriodicHoneycombMatching Λ) (hN : P.ContainedIn N) (height : ℤ) :
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N root.val.1
    let A : Cube := (a, a, a)
    let D : Cube := (b, b, b)
    let W := P.liftComponent root
    let T := B.val.history.lower.intermediate
    let S := B.val.history.lower.finalSurface
    let φ := auxiliaryReference S₀
    let G := matchingPeriodHom N
    ∃ T' S' : Cube → Bool,
      CylPeriodic G T' ∧ CylPeriodic G S' ∧ AntitoneIn 1 T' ∧ AntitoneIn 2 T' ∧
      AntitoneIn 2 S' ∧
      (∀ c, MeetsW W c → T' (c - D) = T (c - A) ∧ S' (c - D) = S (c - A)) ∧
      AuxiliaryStageCopySupport N W A D φ T T' ∧ AuxiliaryStageCopySupport N W A D φ S S' ∧
      (∀ c, S' (c - D) ≠ T' (c - D) ↔
        ∃ d : Λ, let x := c - G d
          IsWCube W x ∧ S (x - A) ≠ T (x - A)) ∧
      (T = φ → T' = matchingSurface N) ∧ (S = T → S' = T') := by
  intro a b A D W T S φ G
  obtain ⟨T', hT', hT, hTdiff⟩ :=
    auxiliaryNormalizedBlock_stageCopy U s B P hP root hM hW N hN T (Or.inl rfl) height
  obtain ⟨S', hS', hS, hSdiff⟩ :=
    auxiliaryNormalizedBlock_stageCopy U s B P hP root hM hW N hN S (Or.inr (Or.inl rfl)) height
  have hT₁ : AntitoneIn 1 T :=
    TiltedIsing.Impl.Sos.sosBudget_hmsos_antitone T B.val.history.lower.intermediateHmsos
  have hT₂ : AntitoneIn 2 T :=
    TiltedIsing.Impl.Sos.sosBudget_graph_antitone T B.val.history.lower.intermediateHmsos.1
  have periodize {u v : Cube → Bool}
      (h : AuxiliaryStageCopySupport N W A D φ u v) (c : Cube)
      (hc : v (c - D) ≠ matchingSurface N (c - D)) :
      ∃ d : Λ, IsWCube W (c - G d) := by
    obtain ⟨d, hd, _⟩ := (h c).mp hc
    exact ⟨d, hd⟩
  have hdiff (c : Cube) : S' (c - D) ≠ T' (c - D) ↔
      ∃ d : Λ, let x := c - G d
        IsWCube W x ∧ S (x - A) ≠ T (x - A) := by
    have compare (d : Λ) (hd : IsWCube W (c - G d)) :
        S' (c - D) ≠ T' (c - D) ↔ S (c - G d - A) ≠ T (c - G d - A) := by
      have he : c - G d - D + G d = c - D := by abel
      have hm : MeetsW W (c - G d) := ⟨0, hd 0⟩
      rw [← he, hS', hT', hS _ hm, hT _ hm]
    constructor
    · intro hc
      by_cases h : S' (c - D) = matchingSurface N (c - D)
      · obtain ⟨d, hd⟩ := periodize hTdiff c (fun he => hc (h.trans he.symm))
        exact ⟨d, hd, (compare d hd).mp hc⟩
      · obtain ⟨d, hd⟩ := periodize hSdiff c h
        exact ⟨d, hd, (compare d hd).mp hc⟩
    · rintro ⟨d, hd, h⟩
      exact (compare d hd).mpr h
  refine ⟨T', S', hT', hS',
    auxiliaryStageCopy_antitone N W T T' A D 1 hT₁ hT' hT (periodize hTdiff),
    auxiliaryStageCopy_antitone N W T T' A D 2 hT₂ hT' hT (periodize hTdiff),
    auxiliaryStageCopy_antitone N W S S' A D 2 B.val.history.lower.finalSos hS' hS
      (periodize hSdiff),
    fun c hc => ⟨hT c hc, hS c hc⟩, hTdiff, hSdiff, hdiff, ?_, ?_⟩
  · intro he
    funext x
    by_contra hc
    have hc' : T' (x + D - D) ≠ matchingSurface N (x + D - D) := by rwa [add_sub_cancel_right]
    obtain ⟨_, _, hd⟩ := (hTdiff (x + D)).mp hc'
    exact hd (congrFun he _)
  · intro he
    funext x
    by_contra hc
    have hc' : S' (x + D - D) ≠ T' (x + D - D) := by rwa [add_sub_cancel_right]
    obtain ⟨_, _, hd⟩ := (hdiff (x + D)).mp hc'
    exact hd (congrFun he _)

end
end TiltedIsing.Impl.RG
