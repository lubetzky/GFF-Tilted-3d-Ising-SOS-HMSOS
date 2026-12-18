-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryChartRestriction

/-! # Exact coded readout of the retained periodic family

The same finite-list decoder applies to the full and restricted physical
fibers. On the restricted fiber the decoder reads the restriction of the
planar kernel, at the same triangle queries.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos.Overlap.TypeGas
open scoped Classical
noncomputable section

local instance localHistoryKernelTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) :=
  Classical.decEq _

local instance localKernelQuotientEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _

local instance localKernelComponentEq {n a b : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n a b β) (φ : PeriodicTorusSurface n a b)
    (hφ : IsMonotoneSurface φ.val) : DecidableEq (SosOverlapComponent B φ hφ) := Classical.decEq _

section Chart
variable {n a b : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n a b β)
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.val)
    (Ω : Finset (HexVertex × HexVertex)) (hΩ : (Ω : Set _) ⊆ surfacePlaquetteImage φ.val)
    (center : DiagonalPoint) (r : ℝ) (hn : 6 * (r + 1) < (n : ℝ))
    (hb : ∀ e ∈ Ω, periodDistance true (triangleCenter e.1) center ≤ r ∧
      periodDistance true (triangleCenter e.2) center ≤ r)

private def filteredWindowPatterns (F : ↥(sosPlanarWindowCollections Ω))
    (A : Finset HexVertex) : ↥(sosPlanarWindowCollections Ω) := by
  refine ⟨F.val.filter (fun P => ¬ Disjoint A (triangleSupport P)), ?_⟩
  obtain ⟨hsub, hconn, hdis⟩ := Finset.mem_filter.mp F.property
  let hle := Finset.filter_subset (fun P => ¬ Disjoint A (triangleSupport P)) F.val
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (hle.trans (Finset.mem_powerset.mp hsub)),
    fun P hP => hconn P (hle hP), fun P hP Q hQ hpq => hdis (hle hP) (hle hQ) hpq⟩

private def filteredLiftedHistory (d : SosPeriodicLiftedWindowHistory B φ hφ Ω)
    (A : Finset HexVertex) : SosPeriodicLiftedWindowHistory B φ hφ Ω :=
  ⟨filteredWindowPatterns Ω d.1 A, fun P => d.2 ⟨P.val, (Finset.mem_filter.mp P.property).1⟩⟩

private theorem chart_family_filter (d : SosPeriodicLiftedWindowHistory B φ hφ Ω)
    (A : Finset HexVertex)
    (hA : ∀ a ∈ A, periodDistance true (triangleCenter a) center ≤ r) :
    let E := sosPhysicalRestrictedHistoryChartEquiv B φ hφ Ω hΩ center r hn hb
    (E (filteredLiftedHistory B φ hφ Ω d A)).val.val =
      localTypeList (sosObservedComponentTypes B φ hφ
        (A.image (quotientHex (diagonalLattice n a b)))) (E d).val.val := by
  dsimp only
  rw [sosPhysicalRestrictedHistoryChartEquiv_family, sosPhysicalRestrictedHistoryChartEquiv_family]
  ext e
  let S : Set (sosOverlapGasCarrier B φ hφ).Carrier :=
    sosObservedComponentTypes B φ hφ (A.image (quotientHex (diagonalLattice n a b)))
  have hmem (T : Finset (sosOverlapGasCarrier B φ hφ).Carrier) :
      e ∈ localTypeList S T ↔ e ∈ T ∧ e ∈ S :=
    @Finset.mem_filter _ (fun d => d ∈ S) (fun d => Classical.propDecidable (d ∈ S)) T e
  let T : Finset (sosOverlapGasCarrier B φ hφ).Carrier :=
    (Finset.univ : Finset ↥d.1.val).image (sosChartPeriodicComponent B φ hφ Ω d)
  change _ ↔ e ∈ localTypeList S T
  refine Iff.trans ?_ (hmem T).symm
  change _ ↔ e ∈ (Finset.univ : Finset ↥d.1.val).image
    (sosChartPeriodicComponent B φ hφ Ω d) ∧ e ∈ S
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have hor (P : ↥d.1.val) :
      sosChartPeriodicComponent B φ hφ Ω d P ∈ sosObservedComponentTypes B φ hφ
          (A.image (quotientHex (diagonalLattice n a b))) ↔
        ¬ Disjoint A (triangleSupport P.val) := by
    have hh := sosChartComponent_disjoint_iff φ hφ Ω hΩ center r hn hb hA
      (n := n) (a := a) (b := b) (sosPlanarWindowCollection_member Ω d.1 P).1
    exact not_congr (hh.symm.trans (disjoint_comm : _))
  constructor
  · rintro ⟨P, rfl⟩
    have hP : P.val ∈ d.1.val.filter (fun P => ¬ Disjoint A (triangleSupport P)) := P.property
    let Q : ↥d.1.val := ⟨P.val, (Finset.mem_filter.mp hP).1⟩
    exact ⟨⟨Q,rfl⟩, (hor Q).mpr (Finset.mem_filter.mp hP).2⟩
  · rintro ⟨⟨P,rfl⟩, hP⟩
    exact ⟨⟨P.val, Finset.mem_filter.mpr ⟨P.property, (hor P).mp hP⟩⟩, rfl⟩

variable {L U : Fin 3 → ℤ} (G : PlanarHistoryBoxCopyGeometry n a b L U)
    (hbox : ∀ q ∈ {q ∈ orientedReferenceFaces φ.val |
      SosFinitePlanarHistory.faceTile q ∈ Ω},
      ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (hnLarge : 6 * (r + historyRadius β + 10) < (n : ℝ))

/-- The finite-list decoder on the actual periodic restricted gas depends
only on the local quotient list. It codes exactly the corresponding local
planar list in the chosen chart. -/
theorem sosPhysicalChartHistoryObservation_local
    (X : GasAllowedFamily (G := sosOverlapGasCarrier B φ hφ)
      (sosAllowedComponentTypes B φ hφ (Ω.image (projectPeriodicTile n a b))))
    (A : Finset HexVertex)
    (hA : ∀ a ∈ A, periodDistance true (triangleCenter a) center ≤ r) :
    let E := sosPhysicalRestrictedHistoryChartEquiv B φ hφ Ω hΩ center r hn hb
    let lift := G.windowCollectionEquiv φ hφ B Ω hΩ hbox center r hb hnLarge
    let hex := show ∃ ψ : PlanarFootprintReference, (Ω : Set _) ⊆ ψ.tiling from
      ⟨planarHistory_reference φ hφ, hΩ⟩
    let canon := sosPlanarWindowCanonicalEquiv (planarHistory_reference φ hφ) β B.radiusLower
      Ω hΩ hex
    sosPhysicalChartHistoryObservation B φ hφ Ω hΩ center r hn hb G hbox hnLarge
        (localTypeList (sosObservedComponentTypes B φ hφ
          (A.image (quotientHex (diagonalLattice n a b)))) X.val.val) =
      (some (sosPlanarWindowHistoryCodes
        (sosPlanarWindowComponentList β Ω hex A (canon (lift.symm (E.symm X))))) :
        Option (Finset SosPlanarHistoryCode)) := by
  dsimp only
  let E := sosPhysicalRestrictedHistoryChartEquiv B φ hφ Ω hΩ center r hn hb
  let d := E.symm X
  let S := sosObservedComponentTypes B φ hφ (A.image (quotientHex (diagonalLattice n a b)))
  let F := localTypeList S X.val.val
  let Y := E (filteredLiftedHistory B φ hφ Ω d A)
  have hF : Y.val.val = F := by
    have he := chart_family_filter B φ hφ Ω hΩ center r hn hb d A hA
    change Y.val.val = localTypeList S (E (E.symm X)).val.val at he
    rwa [E.apply_symm_apply] at he
  change sosPhysicalChartHistoryObservation B φ hφ Ω hΩ center r hn hb G hbox hnLarge F = _
  rw [← hF, sosPhysicalChartHistoryObservation_of_allowed]
  apply congrArg (some : Finset SosPlanarHistoryCode → Option (Finset SosPlanarHistoryCode))
  let hex : ∃ ψ : PlanarFootprintReference, (Ω : Set _) ⊆ ψ.tiling :=
    ⟨planarHistory_reference φ hφ, hΩ⟩
  let C (s : SosPeriodicLiftedWindowHistory B φ hφ Ω) :=
    sosPlanarWindowCanonicalEquiv (planarHistory_reference φ hφ) β B.radiusLower Ω hΩ hex
      ((G.windowCollectionEquiv φ hφ B Ω hΩ hbox center r hb hnLarge).symm s)
  let code (s : SosPeriodicLiftedWindowHistory B φ hφ Ω) : Finset SosPlanarHistoryCode :=
    (Finset.univ : Finset ↥(C s).1.val).image (fun P => sosPlanarHistoryCode P.val ((C s).2 P).val)
  change code (E.symm Y) = sosPlanarWindowHistoryCodes (sosPlanarWindowComponentList β Ω hex A (C d))
  have hEd : E.symm Y = filteredLiftedHistory B φ hφ Ω d A :=
    E.symm_apply_apply _
  rw [hEd]
  simp only [code, sosPlanarWindowHistoryCodes, sosPlanarWindowComponentList, Finset.image_image]
  ext code
  simp only [Finset.mem_image, Finset.mem_univ, Finset.mem_filter, true_and]
  constructor
  · rintro ⟨P,rfl⟩
    have hP : P.val ∈ d.1.val.filter (fun P => ¬ Disjoint A (triangleSupport P)) := P.property
    exact ⟨⟨P.val, (Finset.mem_filter.mp hP).1⟩, (Finset.mem_filter.mp hP).2, rfl⟩
  · rintro ⟨P,hP,rfl⟩
    exact ⟨⟨P.val, Finset.mem_filter.mpr ⟨P.property,hP⟩⟩, rfl⟩

end Chart

end
end TiltedIsing.Impl.Transfer
end
