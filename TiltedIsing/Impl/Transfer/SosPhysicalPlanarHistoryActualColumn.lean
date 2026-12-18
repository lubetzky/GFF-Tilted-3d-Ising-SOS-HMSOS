-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalSelectedColumn
public import TiltedIsing.Impl.Transfer.SosPhysicalPeriodicComponentDecoration
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryWindowCoupling
import TiltedIsing.Impl.Interface.InterfaceComponentsLocalEncodingLower

/-! # The actual chart code gives the two physical SOS column flags -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos.Overlap.TypeGas
open scoped Classical
noncomputable section

local instance sosActualColumnTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _
local instance sosActualColumnTriangleEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _
local instance sosActualColumnComponentEq {n a b : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n a b β) (φ : PeriodicTorusSurface n a b)
    (hφ : IsMonotoneSurface φ.1) : DecidableEq (SosOverlapComponent B φ hφ) :=
  Classical.decEq _

attribute [local instance] Classical.propDecidable

/-- A successful complete observation has one lifted family whose periodic
components and normalized codes are both the actual queried lists. -/
theorem SosPhysicalRadiusHistoryChart.exists_liftedFamily_of_completeObservation
    {n a b : ℕ+} {β ρ : ℝ} {o : DiagonalPoint}
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1)
    (B : SosEnlargedCoefficientScales n a b β)
    (C : SosPhysicalRadiusHistoryChart φ β ρ o)
    (h : twoStepHistory n a b φ hφ) (W : Finset HexVertex)
    (F : Finset SosPlanarHistoryCode)
    (hF : C.completeObservation hφ B W h = SosPlanarHistoryObservation.ofCodes F) :
    let G := sosHistory_overlapGasEquiv B φ hφ h
    let Y := SosPhysicalRadiusHistoryChart.observeFamily hφ B G W
    ∃ V : SosPeriodicLiftedWindowHistory B φ hφ C.tiles,
      Y.val = (Finset.univ : Finset ↥V.1.val).image
        (sosChartPeriodicComponent B φ hφ C.tiles V) ∧
      F = (Finset.univ : Finset ↥V.1.val).image (C.componentCode hφ B V) := by
  intro G Y
  have hAllowed : ∃ X : C.AllowedFamily hφ B, X.val.val = Y.val := by
    have hgood : ∀ d ∈ Y.val, d ∈ sosAllowedComponentTypes B φ hφ
        (C.tiles.image (projectPeriodicTile n a b)) := by
      intro d hd
      change d.1 ⊆ _
      by_contra hbad
      have he := (C.completeObservation_eq_none_iff hφ B W h).mpr ⟨d, hd, hbad⟩
      rw [hF] at he
      cases he
    exact ⟨⟨Y, hgood⟩, rfl⟩
  let X := hAllowed.choose
  let e := C.chartEquiv hφ B
  let V := e.symm X
  have hX : X.val.val = Y.val := hAllowed.choose_spec
  have he : e V = X := e.apply_symm_apply X
  have hY : Y.val = (Finset.univ : Finset ↥V.1.val).image
      (sosChartPeriodicComponent B φ hφ C.tiles V) := by
    rw [← hX, ← he]
    exact sosPhysicalRestrictedHistoryChartEquiv_family B φ hφ C.tiles C.inReference
      o (ρ+1) C.tileMargin C.bounded V
  have hcode : F = (Finset.univ : Finset ↥V.1.val).image (C.componentCode hφ B V) := by
    have h := hF.symm
    unfold SosPhysicalRadiusHistoryChart.completeObservation
      SosPhysicalRadiusHistoryChart.normalizedObservation at h
    change SosPlanarHistoryObservation.ofCodes F =
      sosNormalizePlanarHistoryObservation (C.canonicalReference hφ)
        (sosPhysicalChartHistoryObservation B φ hφ C.tiles C.inReference o (ρ+1)
          C.tileMargin C.bounded C.geometry C.box C.large Y.val) at h
    rw [← hX, sosPhysicalChartHistoryObservation_of_allowed, ← he] at h
    have hz := C.chartHistoryCodes_normalized hφ B V
    exact (Option.some.inj h).trans hz
  exact ⟨V, hY, hcode⟩

/-- Membership in the actual observed family keeps the entire decoration
and tests whether its enlarged pattern intersects the queried triangles. -/
theorem SosPhysicalRadiusHistoryChart.mem_observeFamily
    {n a b : ℕ+} {β : ℝ} {φ : PeriodicTorusSurface n a b}
    (hφ : IsMonotoneSurface φ.1) (B : SosEnlargedCoefficientScales n a b β)
    (G : Family (sosOverlapGasCarrier B φ hφ)) (W : Finset HexVertex)
    (d : SosOverlapComponent B φ hφ) :
    d ∈ (SosPhysicalRadiusHistoryChart.observeFamily hφ B G W).val ↔
      d ∈ G.val ∧ ¬ Disjoint (periodicPatternSupport n a b d.1)
        (W.image (quotientHex (diagonalLattice n a b))) := by
  exact @Finset.mem_filter (SosOverlapComponent B φ hφ)
    (fun e => e ∈ sosObservedComponentTypes B φ hφ
      (W.image (quotientHex (diagonalLattice n a b))))
    (fun _ => Classical.propDecidable _) G.val d

/-- On a successful chart, the actual complete normalized observation
reads the two stage flags of the original periodic physical atom.
The column's reference tile is retained and the queried cube lies in
the embedding neighborhood. -/
theorem sosPhysicalChartCompleteObservation_columnFlags
    {n a b : ℕ+} {β ρ : ℝ} {o : DiagonalPoint}
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1)
    (B : SosEnlargedCoefficientScales n a b β)
    (C : SosPhysicalRadiusHistoryChart φ β ρ o)
    (h : twoStepHistory n a b φ hφ) (W : Finset HexVertex)
    (F : Finset SosPlanarHistoryCode)
    (hF : C.completeObservation hφ B W h = SosPlanarHistoryObservation.ofCodes F)
    (z : Square) (k : ℤ) (hc : (z.1,z.2,k) ∈ C.geometry.neighborWindow)
    (hqChart : SosFinitePlanarHistory.faceTile (columnReferenceFace φ.1 z) ∈ C.tiles)
    (hqW : (SosFinitePlanarHistory.faceTile (columnReferenceFace φ.1 z)).1 ∈ W) :
    let c : Cube := (z.1,z.2,k)
    sosNormalizedHistoryColumnFlags (planarHistory_reference φ hφ) F
        (SosFinitePlanarHistory.faceTile (columnReferenceFace φ.1 z)) c =
      (decide (h.intermediate c ≠ φ.1 c), decide (h.finalSurface c ≠ h.intermediate c)) := by
  intro c
  let q := SosFinitePlanarHistory.faceTile (columnReferenceFace φ.1 z)
  let t := projectPeriodicTile n a b q
  let G := sosHistory_overlapGasEquiv B φ hφ h
  let Y := SosPhysicalRadiusHistoryChart.observeFamily hφ B G W
  obtain ⟨V, hY, hcode⟩ := C.exists_liftedFamily_of_completeObservation hφ B h W F hF
  have hproj : Set.InjOn (projectPeriodicTile n a b) (C.tiles : Set _) :=
    sosKernelPatternProjection_injective (planarHistory_reference φ hφ) C.tiles C.inReference
      o (ρ+1) C.tileMargin C.bounded
  have hmem (d : SosOverlapComponent B φ hφ) :=
    SosPhysicalRadiusHistoryChart.mem_observeFamily hφ B G W d
  have hflag (P : ↥V.1.val) (hq : q ∈ P.1) :
      ((C.componentCode hφ B V P).stageFlags (planarHistory_reference φ hφ) c) =
        (decide (h.intermediate c ≠ φ.1 c), decide (h.finalSurface c ≠ h.intermediate c)) := by
    let d := sosChartPeriodicComponent B φ hφ C.tiles V P
    have hdY : d ∈ Y.val := by
      rw [hY]
      exact Finset.mem_image.mpr ⟨P, Finset.mem_univ _, rfl⟩
    have hdG : d ∈ G.val := ((hmem d).mp hdY).1
    obtain ⟨A, hA⟩ := (sosHistory_overlapGasEquiv_mem_periodicComponent B h d).mp hdG
    have hpattern : P.1.image (projectPeriodicTile n a b) =
        sosReconstructionPattern B h A :=
      (congrArg Sigma.fst hA).symm
    have ht : t ∈ sosEnlargedComponentUnion B h A := by
      have ht : t ∈ sosReconstructionPattern B h A := hpattern ▸ Finset.mem_image_of_mem _ hq
      simpa only [sosReconstructionPattern, Set.Finite.mem_toFinset] using ht
    have hP := (sosPlanarWindowCollection_member C.tiles V.1 P).1
    have hret := sosPhysicalChartSelectedComponent_flags C.geometry B h A P.1
      (fun _ he => C.inReference (hP he)) hpattern
      (fun q hq => C.box q ⟨hq.1, hP hq.2⟩) o (ρ+1)
      (fun t ht => C.bounded t (hP ht)) C.large z k hc ht
    unfold SosPhysicalRadiusHistoryChart.componentCode
    have heq : (V.2 P).1 = (sosPeriodicComponentDecoration B h A).2.1 :=
      congrArg (fun d : SosOverlapComponent B φ hφ => d.2.1) hA.symm
    have hval : V.2 P =
        ⟨(sosPeriodicComponentDecoration B h A).2.1,
          hpattern.symm ▸ sosColumnCarrier_selectedEnlargedSummandIncluded B h A⟩ := Subtype.ext heq
    rw [hval]
    exact hret
  have hfound (d : HistoryDefect h) (hd : historyDefectChangesColumn h z d) :
      ∃ P : ↥V.1.val, q ∈ P.1 := by
    let D := (historyOverlapGraph h).connectedComponentMk d
    let A := (sosEnlargedOverlapGraph B h).connectedComponentMk D
    have hD : D ∈ A.supp := (A.mem_supp_iff D).mpr rfl
    have htD : t ∈ (sosStackCoverComponentPeriodicTiles h D : Set _) := by
      rw [sosSmallLocality_componentTiles_eq_faces]
      exact ⟨columnReferenceFace φ.1 z, historyAssignedFootprint_subset_component h d
        (historyDefectChangesColumn_face_mem h z d hd), rfl⟩
    have htA := sosEnlargedComponentUnion_contains_base B h A D hD htD
    have htA' : t ∈ sosReconstructionPattern B h A := (Set.Finite.mem_toFinset _).mpr htA
    let u := sosPeriodicComponentDecoration B h A
    have huG : u ∈ G.val :=
      (sosHistory_overlapGasEquiv_mem_periodicComponent B h u).mpr ⟨A,rfl⟩
    have huY : u ∈ Y.val := by
      apply (hmem u).mpr
      refine ⟨huG, Finset.not_disjoint_iff.mpr ⟨t.1, ?_, ?_⟩⟩
      · exact (mem_periodicPatternSupport_iff n a b _ _).mpr ⟨t, htA', Or.inl rfl⟩
      · have hq : t.1 = quotientHex (diagonalLattice n a b) q.1 := by
          change (projectPeriodicTile n a b q).1 = _
          change quotientHex _ (if q.1.2 then q.1 else q.2) = _
          have hblack : q.1.2 = true := by
            unfold q SosFinitePlanarHistory.faceTile
            generalize (columnReferenceFace φ.1 z).1.2 = i
            fin_cases i <;> rfl
          simp only [hblack, ite_true]
        rw [hq]
        exact Finset.mem_image_of_mem _ hqW
    rw [hY] at huY
    obtain ⟨P, _, hP⟩ := Finset.mem_image.mp huY
    have hP' := congrArg Sigma.fst hP
    change P.1.image (projectPeriodicTile n a b) = sosReconstructionPattern B h A at hP'
    have htP : projectPeriodicTile n a b q ∈ P.1.image (projectPeriodicTile n a b) := by
      rw [hP']
      exact htA'
    obtain ⟨q', hq', he⟩ := Finset.mem_image.mp htP
    have eq : q' = q := hproj ((sosPlanarWindowCollection_member _ V.1 P).1 hq') hqChart he
    exact ⟨P, eq ▸ hq'⟩
  rw [hcode]
  have hcomparison (select : Bool × Bool → Bool) (b : Prop) [Decidable b]
      (hb : select (decide (h.intermediate c ≠ φ.1 c),
        decide (h.finalSurface c ≠ h.intermediate c)) = decide b)
      (hchange : b → ∃ d, historyDefectChangesColumn h z d) :
      (∃ P : ↥V.1.val, q ∈ P.1 ∧
        select ((C.componentCode hφ B V P).stageFlags (planarHistory_reference φ hφ) c) = true) ↔ b := by
    constructor
    · rintro ⟨P, hq, hp⟩
      rw [hflag P hq, hb] at hp
      exact of_decide_eq_true hp
    · intro hb'
      obtain ⟨d, hd⟩ := hchange hb'
      obtain ⟨P, hq⟩ := hfound d hd
      refine ⟨P, hq, ?_⟩
      rw [hflag P hq, hb, decide_eq_true hb']
  unfold sosNormalizedHistoryColumnFlags
  simp only [Finset.exists_mem_image, Finset.mem_univ, true_and,
    SosPhysicalRadiusHistoryChart.componentCode, SosPlanarHistoryCode.normalize_pattern]
  apply Prod.ext
  · apply Bool.decide_congr
    apply hcomparison Prod.fst _ rfl
    intro he
    rw [h.intermediateIsPatch] at he
    obtain ⟨d, hd, hdc⟩ := patch_changed_spin_member h.outerDefects h.outerSeparated c he
    exact ⟨.inl ⟨d,hd⟩, ⟨k,hdc⟩⟩
  · apply Bool.decide_congr
    apply hcomparison Prod.snd _ rfl
    intro he
    rw [h.finalIsPatch] at he
    obtain ⟨d, hd, hdc⟩ := patch_changed_spin_member h.innerDefects h.innerSeparated c he
    exact ⟨.inr ⟨d,hd⟩, ⟨k,hdc⟩⟩

end
end TiltedIsing.Impl.Transfer
end
