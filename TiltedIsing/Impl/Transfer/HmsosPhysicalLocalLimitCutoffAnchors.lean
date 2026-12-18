-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitCutoffReadout
public import TiltedIsing.Impl.RG.PeriodicLocalityFootprintLift
import TiltedIsing.Impl.Lozenge.GeometryLatticeFootprintPattern
import TiltedIsing.Impl.Lozenge.TorusCardinality

/-! # Anchoring the embedded cutoff support in the observation window -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.RG TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

private theorem translatedFootprint_period
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂) (F : Finset Square) (a : HexCoord) :
    let γ : Cube := ((physicalPeriods n Θ₁ Θ₂ a).2.1, (physicalPeriods n Θ₁ Θ₂ a).2.2,
      (physicalPeriods n Θ₁ Θ₂ a).1)
    footprintStackPattern ψ.sortSpin (F.image (fun x => x + transversePeriods n Θ₁ Θ₂ a)) =
      translatedPattern (diagProj γ) (footprintStackPattern ψ.sortSpin F) := by
  dsimp only
  let γ : Cube := ((physicalPeriods n Θ₁ Θ₂ a).2.1, (physicalPeriods n Θ₁ Θ₂ a).2.2,
    (physicalPeriods n Θ₁ Θ₂ a).1)
  let φ := periodicSortingPlanarReference ψ
  have hspin : (latticeShiftReference (-γ) φ).spin = ψ.sortSpin := by
    funext c
    change ψ.spin (footprintSortCube (c + -γ)) = ψ.spin (footprintSortCube c)
    have hadd : footprintSortCube (c + -γ) = footprintSortCube c + -physicalPeriods n Θ₁ Θ₂ a := by
      cases c
      rfl
    rw [hadd]
    exact ψ.periodic _ _ ((physicalLattice n Θ₁ Θ₂).neg_mem ⟨a, rfl⟩)
  have hs : latticeShiftSupport (-γ) F = F.image (fun x => x + transversePeriods n Θ₁ Θ₂ a) := by
    unfold latticeShiftSupport
    apply Finset.image_congr
    intro x _
    change x - -(transversePeriods n Θ₁ Θ₂ a) = _
    rw [sub_neg_eq_add]
  have hd : -diagProj (-γ) = diagProj γ := by ext <;> simp [diagProj] <;> ring
  have hφ : φ.spin = ψ.sortSpin := rfl
  have hp := footprintStackPattern_latticeShift (-γ) φ F
  rw [hspin, hs, hd, hφ] at hp
  exact hp

private theorem sorted_period_projection
    (a : HexCoord) (v : HexVertex) :
    let γ : Cube := ((physicalPeriods n Θ₁ Θ₂ a).2.1, (physicalPeriods n Θ₁ Θ₂ a).2.2,
      (physicalPeriods n Θ₁ Θ₂ a).1)
    hmsosSortHex (translateHex (diagProj γ) v) =
      translateHex (diagonalPeriods n Θ₁ Θ₂ a) (hmsosSortHex v) := by
  rcases v with ⟨⟨x,y⟩,b⟩
  cases b <;>
    simp [hmsosSortHex, translateHex, diagProj, diagonalPeriods_apply, physicalPeriods, Prod.add_def] <;>
    constructor <;> ring

/-- If the cutoff footprint and literal window lie in one injective
diagonal patch, any embedded lift meeting the window is the chosen lift.
The period freedom of connected component lifts is fixed by one incident
triangle, with the quotient comparison made on that patch. -/
theorem hmsosEmbeddedSupport_unique_of_cutoffPatch
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : Finset HexVertex) (D : Finset (TransverseTorus n Θ₁ Θ₂)) (E F : Finset Square)
    (hV : Set.InjOn (hmsosPlanarTriangleProjection n Θ₁ Θ₂)
      ((A : Set HexVertex) ∪ triangleSupport (footprintStackPattern ψ.sortSpin E)))
    (hN : Set.InjOn (QuotientAddGroup.mk : Square → TransverseTorus n Θ₁ Θ₂)
      (nbhd2 (E : Set Square)))
    (hE : E.image (QuotientAddGroup.mk : Square → TransverseTorus n Θ₁ Θ₂) = D)
    (hF : HmsosEmbeddedSupport ψ A D F) :
    F = E := by
  obtain ⟨a, ha, hFE⟩ := hmsosConnectedSupportLift_eq_periodTranslate D E F hF.1 hF.2.1
    hN hE hF.2.2.2.1
  obtain ⟨b, rfl⟩ := ha
  let γ : Cube := ((physicalPeriods n Θ₁ Θ₂ b).2.1, (physicalPeriods n Θ₁ Θ₂ b).2.2,
    (physicalPeriods n Θ₁ Θ₂ b).1)
  obtain ⟨v, hvA, q, hq, he⟩ := hF.2.2.2.2
  have hpattern := translatedFootprint_period ψ F b
  change footprintStackPattern ψ.sortSpin (F.image (fun x => x + transversePeriods n Θ₁ Θ₂ b)) =
    translatedPattern (diagProj γ) (footprintStackPattern ψ.sortSpin F) at hpattern
  rw [hFE] at hpattern
  have hqE : translatedEdge (diagProj γ) q ∈ footprintStackPattern ψ.sortSpin E := by
    rw [hpattern]
    exact Finset.mem_map.mpr ⟨q, hq, rfl⟩
  have hvE : translateHex (diagProj γ) v ∈ triangleSupport (footprintStackPattern ψ.sortSpin E) := by
    apply (mem_triangleSupport_iff _ _).mpr
    exact ⟨_, hqE, he.imp (congrArg (translateHex (diagProj γ)))
      (congrArg (translateHex (diagProj γ)))⟩
  have hzero : (QuotientAddGroup.mk (diagonalPeriods n Θ₁ Θ₂ b) :
      HexCoord ⧸ diagonalLattice n Θ₁ Θ₂) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨b,rfl⟩
  have hproj : hmsosPlanarTriangleProjection n Θ₁ Θ₂ (translateHex (diagProj γ) v) =
      hmsosPlanarTriangleProjection n Θ₁ Θ₂ v := by
    unfold hmsosPlanarTriangleProjection
    rw [sorted_period_projection (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) b v]
    simp only [quotientHex, translateHex, QuotientAddGroup.mk_add, hzero, add_zero]
  have hv := hV (Or.inr hvE) (Or.inl hvA) hproj
  have hb : diagonalPeriods n Θ₁ Θ₂ b = 0 := by
    have hh := sorted_period_projection (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) b v
    change hmsosSortHex (translateHex (diagProj γ) v) = _ at hh
    rw [hv] at hh
    have hh' : (hmsosSortHex v).1 + 0 =
        (hmsosSortHex v).1 + diagonalPeriods n Θ₁ Θ₂ b :=
      (add_zero _).trans (congrArg Prod.fst hh)
    exact (add_left_cancel hh').symm
  have hb0 := diagonalPeriods_injective n Θ₁ Θ₂ (hb.trans (map_zero _).symm)
  rw [hb0, map_zero] at hFE
  simpa using hFE

/-- Geometry of one lifted observation chart. Both the radius-two
transverse support collar and the diagonal patch have the necessary
injectivity for comparing complete footprint incidences. -/
def HmsosCutoffObservationChart
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (A : Finset HexVertex) (S : Finset Square) : Prop :=
    ∀ d ∈ hmsosDefectListRepresentative ψ
        (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) σ,
      let E := S.filter fun x => QuotientAddGroup.mk x ∈ d.support
      E.Nonempty ∧ SqStarConnected (E : Set Square) ∧
      E.image (QuotientAddGroup.mk : Square → TransverseTorus n Θ₁ Θ₂) = d.support ∧
      EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) (footprintStackNeighborhood E) ∧
      Set.InjOn (hmsosPlanarTriangleProjection n Θ₁ Θ₂)
        ((A : Set HexVertex) ∪ triangleSupport (footprintStackPattern ψ.sortSpin E))

/-- A common cutoff sheet gives the exact faithful observation whenever
the whole lifted footprint and window are inside the same embedded
diagonal patch. The support collar gives the inverse face projection
needed to identify literal incidence. -/
theorem hmsosObservationSheet_of_cutoffChart
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (A : Finset HexVertex) (S : Finset Square)
    (hchart : HmsosCutoffObservationChart ψ σ A S) :
    HmsosObservationSheet ψ σ A S := by
  intro d hd
  let E := S.filter fun x => QuotientAddGroup.mk x ∈ d.support
  obtain ⟨hne, hconn, hproj, hcollar, hV⟩ := hchart d hd
  have hN : Set.InjOn (QuotientAddGroup.mk : Square → TransverseTorus n Θ₁ Θ₂)
      (nbhd2 (E : Set Square)) := by
    intro x hx y hy he
    rw [← footprintStackNeighborhood_coe] at hx hy
    exact hcollar (support_mem_nbhd1 _ hx) (support_mem_nbhd1 _ hy) he
  refine ⟨⟨hne, hconn, hN, hproj, ?_⟩, fun F hF =>
    hmsosEmbeddedSupport_unique_of_cutoffPatch ψ A _ E F hV hN hproj hF⟩
  obtain ⟨D, hD, hdD⟩ := Finset.mem_image.mp hd
  obtain ⟨_, t, ht, hv⟩ := Finset.mem_filter.mp hD
  have hD' : D = d.support := congrArg HmsosLocalDefectDatum.support hdD
  rw [hD', ← Finset.mem_coe, periodicFootprintPattern_coe, ← hproj] at ht
  have htiles := periodicFootprintTiles_eq_planar_image ψ E hcollar
  obtain ⟨q, hq, rfl⟩ := (Set.ext_iff.mp htiles t).mp (by
    convert ht using 4 <;> apply Subsingleton.elim)
  let e := surfacePlaquetteEdge ψ.sortSpin q
  have he : e ∈ footprintStackPattern ψ.sortSpin E := by
    rw [← Finset.mem_coe, footprintStackPattern_coe _ ψ.sortSpin_graph]
    exact ⟨q, hq, rfl⟩
  have hsort :
      (hmsosSortHex e.1, hmsosSortHex e.2) = surfacePlaquetteEdge ψ.spin (ψ.sortFace q) := by
    rcases q with ⟨⟨c,i⟩,hc⟩
    have h := hmsosSortHex_plaquetteEdge c i
    fin_cases i <;> exact h
  have ht := surfaceFace_project_endpoints n Θ₁ Θ₂ ψ.spin (ψ.sortFace q)
  have he₁ : (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge ψ.spin (ψ.sortFace q))).1 =
      hmsosPlanarTriangleProjection n Θ₁ Θ₂ e.1 :=
    ht.1.trans (congrArg (fun x : HexVertex × HexVertex => quotientHex _ x.1) hsort.symm)
  have he₂ :
      quotientNeighbor _ (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge ψ.spin (ψ.sortFace q))).1
        (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge ψ.spin (ψ.sortFace q))).2 =
      hmsosPlanarTriangleProjection n Θ₁ Θ₂ e.2 :=
    ht.2.trans (congrArg (fun x : HexVertex × HexVertex => quotientHex _ x.2) hsort.symm)
  rcases hv with hv | hv
  · rw [he₁] at hv
    obtain ⟨v, hvA, hv⟩ := Finset.mem_image.mp hv
    have heA : e.1 ∈ triangleSupport (footprintStackPattern ψ.sortSpin E) :=
      (mem_triangleSupport_iff _ _).mpr ⟨e, he, Or.inl rfl⟩
    exact ⟨v, hvA, e, he, Or.inl (hV (Or.inl hvA) (Or.inr heA) hv)⟩
  · rw [he₂] at hv
    obtain ⟨v, hvA, hv⟩ := Finset.mem_image.mp hv
    have heA : e.2 ∈ triangleSupport (footprintStackPattern ψ.sortSpin E) :=
      (mem_triangleSupport_iff _ _).mpr ⟨e, he, Or.inr rfl⟩
    exact ⟨v, hvA, e, he, Or.inr (hV (Or.inl hvA) (Or.inr heA) hv)⟩

/-- A chart for the whole union window supplies the same sheet for
every subwindow. The selected support is unchanged and the diagonal
injectivity obligation only becomes smaller. -/
theorem HmsosCutoffObservationChart.subwindow
    {ψ : PeriodicFootprintReference n Θ₁ Θ₂}
    {σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight}
    {A B : Finset HexVertex} {S : Finset Square}
    (hB : HmsosCutoffObservationChart ψ σ B S) (hAB : A ⊆ B) :
    HmsosCutoffObservationChart ψ σ A S := by
  intro d hd
  have hdB : d ∈ hmsosDefectListRepresentative ψ
      (B.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) σ := by
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hC, t, ht, h⟩ := Finset.mem_filter.mp hD
    have hsub := Finset.image_subset_image (f := hmsosPlanarTriangleProjection n Θ₁ Θ₂) hAB
    exact Finset.mem_image.mpr ⟨D, Finset.mem_filter.mpr
      ⟨hC, t, ht, h.imp (fun hx => hsub hx) (fun hx => hsub hx)⟩, rfl⟩
  obtain ⟨hn, hc, hp, hN, hV⟩ := hB d hdB
  exact ⟨hn, hc, hp, hN, hV.mono (Set.union_subset_union_left _ hAB)⟩

/-- All faithful observations of the radius cutoff in a finite set of
windows are read from the sheet of their union. -/
theorem hmsosCutoffFaithfulReadout_eq_of_cutoffChart
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂) (o : HexVertex) (r : ℕ)
    (σ : HmsosRadiusTruncatedStateSpace ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r)
    (W : Finset (Finset HexVertex)) (B : Finset HexVertex) (S : Finset Square)
    (hWB : ∀ A ∈ W, A ⊆ B)
    (hB : HmsosCutoffObservationChart ψ σ.val B S) :
    (fun A : W => hmsosFaithfulObservation ψ σ.val A.val) =
      fun A : W =>
        Sum.inl (Quotient.mk hmsosPlanarCommonListSetoid
          ((hmsosEmbeddedPeriodicList ψ σ.val
            (B.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S).filter
              (fun d => ∃ v ∈ A.val, ∃ q ∈ footprintStackPattern ψ.sortSpin d.1,
                v = q.1 ∨ v = q.2))) :=
  hmsosCutoffFaithfulReadout_eq_of_observationSheets ψ o r σ W B S hWB
    (hmsosObservationSheet_of_cutoffChart ψ σ.val B S hB)
    (fun A hA => ⟨S, hmsosObservationSheet_of_cutoffChart ψ σ.val A S (hB.subwindow (hWB A hA))⟩)

end
end TiltedIsing.Impl.Transfer
end
