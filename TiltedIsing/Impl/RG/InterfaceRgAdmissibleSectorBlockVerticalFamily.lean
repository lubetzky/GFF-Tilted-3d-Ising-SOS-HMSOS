-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalStage
import TiltedIsing.Impl.Interface.InterfacePerturbedCylVerticalEnergy
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.InterfacePerturbedCylSectorGlue
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorActivity

/-! # Recovering the vertical defect family of a copied history -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
open TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem cfg_tetris_of_quotientModification {Q : FiniteTransverseQuotient}
    {h : QuotientPeriodicHeight Q} {I : Cube → Bool} {D : Set (TransverseQuotientSites Q)}
    (hI : IsQuotientModification Q I h D) : tetris 2 I = sosSpin h.1 := by
  funext c
  change decide (c.2.2 < charge (column I (squareOfCube c))) = decide (c.2.2 < h.1 (squareOfCube c))
  rw [hI.2.2.1]

/-- The connected components of a sorted cylinder change give its separated defect family. -/
theorem cylVerticalFamily_of_sorting {L : Type} [AddCommGroup L] {G : L →+ Cube}
    (hn : CylNoVerticalPeriod G) (hf : CylFiniteIndex G) {S I : Cube → Bool}
    (hS : CylSurface G S) (hI : CylInterface G I) (hanti : AntitoneIn 2 S)
    (hsort : tetris 2 I = S) :
    ∃ (F : Finset (CylAxisDefect G 2 S)) (hsep : CylAxisDefectFamilySeparated F),
      (∀ d ∈ F, d.support.Nonempty) ∧ combineCylAxisDefectFamily G 2 S F hsep = I := by
  let Q := cylQuotient G hn hf
  let h := cylQuotientHeight hn hf hS.1 hS.2
  have hsos : sosSpin h.1 = S := sosSpin_cylHeight hanti hS.2
  let σ : QuotientOneStepFiber Q h := ⟨I,
    fun p c => by rw [quotientTranslateCube_cyl]; exact hI.1 _ c,
    hI.2, fun x => by
      have hc := tetris_preserves_charge 2 I (hasFiberEnds_two_of_verticalEnds hI.2.1) (x.1, x.2, 0)
      rw [hsort] at hc
      exact hc.symm⟩
  let U := quotientFiberDefectSupportFinset Q h σ
  let H := (quotientSupportGraph Q).induce (U : Set _)
  have : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk (fun C => C.nonempty_supp)
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let k := Fintype.card H.ConnectedComponent
  let e : Fin k ≃ H.ConnectedComponent := (Fintype.equivFin _).symm
  let D (i : Fin k) : Set (TransverseQuotientSites Q) := Subtype.val '' (e i).supp
  have hUnion : (⋃ i, D i) = (U : Set _) := by
    ext a
    constructor
    · rintro ha
      obtain ⟨i, b, _, rfl⟩ := Set.mem_iUnion.mp ha
      exact b.property
    · intro ha
      let b : ↥(U : Set (TransverseQuotientSites Q)) := ⟨a, ha⟩
      let i := e.symm (H.connectedComponentMk b)
      refine Set.mem_iUnion.mpr ⟨i, b, ?_, rfl⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, Equiv.apply_symm_apply]
  have separate {i j : Fin k} (hne : i ≠ j) {x y : TransverseQuotientSites Q}
      (hx : x ∈ D i) (hy : y ∈ D j) :
      ¬ (x = y ∨ quotientSqStarAdj Q x y) := by
    rintro hadj
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    apply hne
    apply e.injective
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at ha hb
    have he : H.connectedComponentMk a = H.connectedComponentMk b := by
      by_cases hEq : a.val = b.val
      · rw [Subtype.ext hEq]
      · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          (G := H) (show H.Adj a b from ⟨hEq, hadj.resolve_left hEq⟩)
    exact ha.symm.trans (he.trans hb)
  have hmod : IsQuotientModification Q I h (⋃ i, D i) := by
    rw [hUnion]
    exact ⟨σ.2.1, σ.2.2.1, σ.2.2.2, quotientFiberDefectSupport_lift Q h σ⟩
  obtain ⟨J, ⟨hJ, hpatch⟩, _⟩ := quotient_polymer_unique_decomposition Q h D I
    (fun _ _ hij _ hx _ hy hab => separate hij hx hy (Or.inr hab)) hmod
  have hconn (i : Fin k) : CylAxisQuotientSqStarConnected G 2 (D i) := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    obtain ⟨p⟩ := (e i).reachable_toSimpleGraph hx hy
    have walk {a b : ↥(e i).supp} (p : (e i).toSimpleGraph.Walk a b) :
        Relation.ReflTransGen (fun x y =>
          x ∈ D i ∧ y ∈ D i ∧ CylAxisQuotientSqStarAdj G 2 x y) a.val.val b.val.val := by
      induction p with
      | nil => exact .refl
      | @cons a b d ab _ ih =>
        have hab : H.Adj a.val b.val := ab
        exact ih.head ⟨⟨a.val, a.property, rfl⟩, ⟨b.val, b.property, rfl⟩, hab.2.resolve_left hab.1⟩
    exact walk p
  let d (i : Fin k) : CylAxisDefect G 2 S :=
    { configuration := J i
      support := D i
      periodicBubbleFree := ⟨cylPeriodic_of_quotientPeriodic (hJ i).1, (hJ i).2.1⟩
      tetrisImage := (cfg_tetris_of_quotientModification (hJ i)).trans hsos
      supportLiftEq := by
        have he := (hJ i).2.2.2
        unfold PlaneDiffSupport at he
        rw [hsos] at he
        exact he
      connected := hconn i }
  let F : Finset (CylAxisDefect G 2 S) := Finset.univ.image d
  have hsep : CylAxisDefectFamilySeparated F := by
    intro a ha b hb hab x hx y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    rintro (he | hadj)
    · exact separate (fun h => hab (congrArg d h)) hx hy (Or.inl he)
    · exact separate (fun h => hab (congrArg d h)) hx hy (Or.inr (Or.inr hadj))
  refine ⟨F, hsep, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact (e i).nonempty_supp.image Subtype.val
  · funext c
    have hp := congrFun hpatch c
    unfold combineQuotientPatches at hp
    by_cases hc : ∃ i, QuotientAddGroup.mk (squareOfCube c) ∈ D i
    · rw [dite_eq_left hc] at hp
      let i := Classical.choose hc
      have hi : d i ∈ F := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      rw [combineCylAxisDefectFamily_eq_on_support F hsep (d i) hi c (Classical.choose_spec hc)]
      exact hp
    · rw [dite_eq_right hc, hsos] at hp
      rw [combineCylAxisDefectFamily_eq_off_support F hsep c ?_]
      · exact hp
      · intro a ha hca
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        exact hc ⟨i, hca⟩

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- The third-stage spin copy of an actual auxiliary block has an actual
finite family of nonempty separated cylinder defects, obtained by cutting
the quotient disagreement support into its star-connected components
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryNormalizedBlock_thirdStageCopy_defectFamily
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
    let W := P.liftComponent root
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    ∃ S' I' : Cube → Bool,
      CylSurface (matchingPeriodHom N') S' ∧ CylInterface (matchingPeriodHom N') I' ∧
      AntitoneIn 2 S' ∧ tetris 2 I' = S' ∧
      (∀ c, MeetsW W c → S' (c - (b, b, b)) = S (c - (a, a, a)) ∧
        I' (c - (b, b, b)) = I (c - (a, a, a))) ∧
      (∀ c, I' (c - (b, b, b)) ≠ S' (c - (b, b, b)) ↔
        ∃ d : Λ, let x := c - matchingPeriodHom N' d
          IsWCube W x ∧ I (x - (a, a, a)) ≠ S (x - (a, a, a))) ∧
      ∃ (F : Finset (CylAxisDefect (matchingPeriodHom N') 2 S'))
        (hsep : CylAxisDefectFamilySeparated F),
        (∀ d ∈ F, d.support.Nonempty) ∧
          combineCylAxisDefectFamily (matchingPeriodHom N') 2 S' F hsep = I' := by
  intro N' a b W S I
  obtain ⟨S', I', hS', hI', hanti, hsort, hcopy, hchanges⟩ :=
    auxiliaryNormalizedBlock_thirdStageCopy_cylInterface U s B P hP root hM hW N hL hN h₃M h₃N height
  have transported {L L' : AddSubgroup HexCoord} (e : L = L')
      (M : PeriodicHoneycombMatching L) (hno : CylNoVerticalPeriod (matchingPeriodHom M))
      (hfin : CylFiniteIndex (matchingPeriodHom M)) :
      CylNoVerticalPeriod (matchingPeriodHom (e ▸ M)) ∧
        CylFiniteIndex (matchingPeriodHom (e ▸ M)) := by
    cases e
    exact ⟨hno, hfin⟩
  obtain ⟨hn, hf⟩ := transported hL N.planeMatching
    (cylNoVerticalPeriod_auxiliary N h₃N) (cylFiniteIndex_auxiliary N h₃N)
  exact ⟨S', I', hS', hI', hanti, hsort, hcopy, hchanges,
    cylVerticalFamily_of_sorting hn hf hS' hI' hanti hsort⟩

/-- A history block of an actual auxiliary marked configuration admits the
third-stage family copy on any destination matching containing the raw
tiles. Its block window lies in the common pattern, and the original
horizontal dot forces the destination to be vertically active
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryGas_historyBlock_thirdStage_defectFamily
    (h₃ : AuxiliarySectorVerticalActive S₀) (t : ℝ)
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
    let a := height - matchingHeight (S₀).planeMatching root.val.1
    let b := height - matchingHeight N₀.planeMatching root.val.1
    let W := P.liftComponent root
    let S := B.val.history.lower.finalSurface
    let I := B.val.history.interface
    ∃ S' I' : Cube → Bool,
      CylSurface (matchingPeriodHom N₀.planeMatching) S' ∧
      CylInterface (matchingPeriodHom N₀.planeMatching) I' ∧ AntitoneIn 2 S' ∧ tetris 2 I' = S' ∧
      (∀ c, MeetsW W c → S' (c - (b, b, b)) = S (c - (a, a, a)) ∧
        I' (c - (b, b, b)) = I (c - (a, a, a))) ∧
      (∀ c, I' (c - (b, b, b)) ≠ S' (c - (b, b, b)) ↔
        ∃ d : Λ, let x := c - matchingPeriodHom N₀.planeMatching d
          IsWCube W x ∧ I (x - (a, a, a)) ≠ S (x - (a, a, a))) ∧
      ∃ (F : Finset (CylAxisDefect (matchingPeriodHom N₀.planeMatching) 2 S'))
        (hsep : CylAxisDefectFamilySeparated F), (∀ d ∈ F, d.support.Nonempty) ∧
          combineCylAxisDefectFamily (matchingPeriodHom N₀.planeMatching) 2 S' F hsep = I' := by
  intro N₀ a b W S I
  have hW := auxiliaryGas_historyBlock_window_subset U s t g B hB P hWin
  have h₃N : AuxiliarySectorVerticalActive N₀ :=
    auxiliaryGasPattern_verticalActive_of_block U s t h₃ g B hB N hTiles
  exact auxiliaryNormalizedBlock_thirdStageCopy_defectFamily U s B P hP root hM hW
    N₀ rfl hN h₃ h₃N height

end
end TiltedIsing.Impl.RG
