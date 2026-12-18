-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalRestrictedHistoryLaw
public import TiltedIsing.Impl.Sos.ConditionalLocalityTV
import TiltedIsing.Impl.RG.HmsosRgGeometricLift
import TiltedIsing.Impl.Sos.PlanarHistoryKernelLocalChart

/-! # Tile index of the actual SOS radius cutoff

The two-copy estimate uses containment of the whole quotient triangle
support. The planar kernel uses a window of tiles. On the reference
matching these are the same restriction.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

local instance sosRestrictedRadiusTileFintype (n a b : ℕ+) : Fintype (PeriodicTile n a b) :=
  Fintype.ofFinite _

/-- All the reference tiles whose two entire triangles are in the
actual flat quotient ball. -/
def sosReferenceRadiusTiles {n a b : ℕ+} (φ : PeriodicTorusSurface n a b)
    (o : FlatDiagonalTorus n a b) (r : ℝ) : Finset (PeriodicTile n a b) :=
  Finset.univ.filter fun t =>
    t ∈ projectPeriodicTile n a b '' surfacePlaquetteImage φ.val ∧
    t.1 ∈ sosTriangleBall n a b o r ∧
      quotientNeighbor (diagonalLattice n a b) t.1 t.2 ∈ sosTriangleBall n a b o r

/-- Every actual connected history uses reference tiles. Consequently
the radius cutoff on complete types agrees exactly with containment of
their tile patterns in the radius tile set. -/
theorem sosAllowedComponentTypes_referenceRadiusTiles {n a b : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n a b β) (φ : PeriodicTorusSurface n a b)
    (hφ : IsMonotoneSurface φ.val) (o : FlatDiagonalTorus n a b) (r : ℝ) :
    sosAllowedComponentTypes B φ hφ (sosReferenceRadiusTiles φ o r) =
      {d | periodicPatternSupport n a b d.1 ⊆ sosTriangleBall n a b o r} := by
  ext d
  change d.1 ⊆ sosReferenceRadiusTiles φ o r ↔
    periodicPatternSupport n a b d.1 ⊆ sosTriangleBall n a b o r
  constructor
  · intro h x hx
    change x ∈ d.1.biUnion (fun t => {t.1, quotientNeighbor (diagonalLattice n a b) t.1 t.2}) at hx
    obtain ⟨t, ht, htx⟩ := Finset.mem_biUnion.mp hx
    have ht' := (Finset.mem_filter.mp (h ht)).2.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at htx
    rcases htx with rfl | rfl
    · exact ht'.1
    · exact ht'.2
  · intro h t ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, sosOverlapComponent_in_reference B φ hφ d ht, h ?_, h ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_insert_self _ _⟩
    · exact Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

/-- The law used in the source TV estimate is exactly the law used by the
chart equivalence when the chart covers the radius's reference tiles. -/
theorem sosLocalityRestrictedLaw_eq_chart {n a b : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n a b β) (φ : PeriodicTorusSurface n a b)
    (hφ : IsMonotoneSurface φ.val) (hβ : sosKernelTemperatureThreshold ≤ β)
    (o : FlatDiagonalTorus n a b) (r : ℝ) (Ω : Finset (HexVertex × HexVertex))
    (hΩ : Ω.image (projectPeriodicTile n a b) = sosReferenceRadiusTiles φ o r) :
    HEq (sosLocalityRestrictedLaw B φ hφ hβ o r)
      (sosOverlapRestrictedLaw B φ hφ hβ
        (sosAllowedComponentTypes B φ hφ (Ω.image (projectPeriodicTile n a b)))) := by
  rw [hΩ, sosAllowedComponentTypes_referenceRadiusTiles]

private theorem sosPeriodicReferenceTile_translate {n a b : ℕ+}
    (φ : PeriodicTorusSurface n a b) (v : HexCoord) (hv : v ∈ diagonalLattice n a b)
    (e : HexVertex × HexVertex) (he : e ∈ surfacePlaquetteImage φ.val) :
    translatedEdge v e ∈ surfacePlaquetteImage φ.val := by
  obtain ⟨p, hp⟩ := hv
  let γ := physicalPeriods n a b p
  have hγ : diagProj γ = v := hp
  have hper := tiltedConfigs_periodic_physicalPeriod φ.property.choose_spec p
  obtain ⟨⟨⟨c,j⟩,hc⟩,rfl⟩ := he
  have hc' : IsSurfacePlaquette φ.val (c + γ) j := by
    constructor
    · rw [hper c]
      exact hc.1
    · rw [show c + γ + TiltedIsing.unitVec j = (c + TiltedIsing.unitVec j) + γ by abel, hper]
      exact hc.2
  refine ⟨⟨(c + γ,j),hc'⟩,?_⟩
  change plaquetteEdge (c + γ) j = translatedEdge v (plaquetteEdge c j)
  rw [plaquetteEdge_translate, hγ]
  rfl

/-- Every reference tile in the actual quotient cutoff lifts into
one finite planar chart about the chosen center. The extra unit covers
the distance between the two centroids of a tile. -/
theorem sosReferenceRadiusTiles_exists_planarChart {n a b : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.val)
    (center : DiagonalPoint) (r : ℝ) :
    let W := sosReferenceRadiusTiles φ (flatTorusProjection n a b center) r
    ∃ Ω : Finset (HexVertex × HexVertex),
      (Ω : Set _) ⊆ surfacePlaquetteImage φ.val ∧
      Ω.image (projectPeriodicTile n a b) = W ∧
      ∀ e ∈ Ω, periodDistance true (triangleCenter e.1) center ≤ r + 1 ∧
        periodDistance true (triangleCenter e.2) center ≤ r + 1 := by
  dsimp only
  let W := sosReferenceRadiusTiles φ (flatTorusProjection n a b center) r
  let Ω := (rgGeometricLift W center (r + 1)).filter (fun e => e ∈ surfacePlaquetteImage φ.val)
  refine ⟨Ω, fun _ he => (Finset.mem_filter.mp he).2, ?_, ?_⟩
  · ext t
    constructor
    · intro ht
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ht
      exact ((mem_rgGeometricLift W center (r + 1) e).mp (Finset.mem_filter.mp he).1).2.2.2.2
    · intro ht
      have ht' := (Finset.mem_filter.mp ht).2
      obtain ⟨e,he,het⟩ := ht'.1
      let ψ := planarHistory_reference φ hφ
      have hblack : e.1.2 = true := planarReference_edge_black ψ he
      have hadj : honeycomb.Adj e.1 e.2 := ψ.isPerfectMatching.1 e he
      have hep : (projectPeriodicTile n a b e).1 = quotientHex (diagonalLattice n a b) e.1 := by
        simp [projectPeriodicTile, hblack]
      have htblack : quotientHex (diagonalLattice n a b) e.1 = t.1 :=
        hep.symm.trans (congrArg Prod.fst het)
      have hreg : flatTorusProjection n a b (triangleCenter e.1) ∈
          quotientTriangleRegion n a b t.1 := by
        rw [← htblack, quotientTriangleRegion_projection]
        exact ⟨_, triangleCenter_mem_region _, rfl⟩
      have hball := (Finset.mem_filter.mp ht'.2.1).2 hreg
      obtain ⟨x,y,hx,hy,hxy⟩ := hball
      obtain ⟨p,hp,hpc⟩ := flatWithin_representative n a b center ⟨x,y,hx,hy,hxy.le⟩
      obtain ⟨v,hv,hve⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hp
      let f := translatedEdge v e
      have hfadj : honeycomb.Adj f.1 f.2 := honeycomb_translate_adj v hadj
      have hfc : triangleCenter f.1 = p := by
        rw [show f.1 = translateHex v e.1 from rfl, triangleCenter_translateHex]
        change realHex v = p - triangleCenter e.1 at hve
        rw [hve]
        abel
      have h₁ : periodDistance true (triangleCenter f.1) center ≤ r := hfc ▸ hpc
      have h₂ : periodDistance true (triangleCenter f.2) center ≤ r+1 := by
        have hs := honeycomb_triangleCenter_step hfadj
        have htri := periodDistance_diagonal_triangle (triangleCenter f.2) (triangleCenter f.1) center
        linarith
      have hfproj : projectPeriodicTile n a b f = t :=
        (projectPeriodicTile_translate_period v hv e hblack).trans het
      refine Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨?_, ?_⟩, hfproj⟩
      · exact (mem_rgGeometricLift W center (r+1) f).mpr
          ⟨by linarith, h₂, hfadj, hblack, hfproj.symm ▸ ht⟩
      · exact sosPeriodicReferenceTile_translate φ v hv e he
  · intro e he
    obtain ⟨h₁,h₂,_⟩ := (mem_rgGeometricLift W center (r+1) e).mp (Finset.mem_filter.mp he).1
    exact ⟨h₁,h₂⟩

/-- In the regime, the actual flat-radius restriction admits the
full embedded copy geometry. The chart is selected from the reference,
before any complete history is sampled. -/
theorem sosPhysicalRestrictedRadius_commonChart (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) (β r : ℝ) (hr : 0 ≤ r) :
    ∃ N : ℕ, ∀ n a b : ℕ+, N ≤ (n : ℕ) →
      ((a : ℝ) / (n : ℝ), (b : ℝ) / (n : ℝ)) ∈ K →
      ∀ (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.val)
        (center : DiagonalPoint),
        ∃ (Ω : Finset (HexVertex × HexVertex)) (L U : Fin 3 → ℤ)
          (_G : PlanarHistoryBoxCopyGeometry n a b L U),
          (Ω : Set _) ⊆ surfacePlaquetteImage φ.val ∧
          Ω.image (projectPeriodicTile n a b) =
            sosReferenceRadiusTiles φ (flatTorusProjection n a b center) r ∧
          (∀ e ∈ Ω, periodDistance true (triangleCenter e.1) center ≤ r+1 ∧
            periodDistance true (triangleCenter e.2) center ≤ r+1) ∧
          (∀ q ∈ {q ∈ orientedReferenceFaces φ.val |
            SosFinitePlanarHistory.faceTile q ∈ Ω},
            ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j) ∧
          6 * (r+1+historyRadius β+10) < (n : ℝ) ∧
          (∀ j : Fin 3, U j - L j + 2 < (n : ℤ)) := by
  let c := sosCanonicalSlopeLower K hK
  obtain ⟨hc,hcOne,hslopes⟩ := sosCanonicalSlopeLower_properties K hK
  let w := 30*(r+1)+31
  let D := max ((w+14)/c) (6*(r+1+historyRadius β+10))
  refine ⟨⌈D⌉₊+1, fun n a b hn hs φ hφ center => ?_⟩
  have hnR : D < (n : ℝ) := (Nat.le_ceil D).trans_lt (by
    exact_mod_cast (show ⌈D⌉₊ < (n : ℕ) by omega))
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hwidth : w+14 < c*(n : ℝ) := by
    simpa only [mul_comm] using (div_lt_iff₀ hc).mp ((le_max_left _ _).trans_lt hnR)
  have hslope := hslopes _ hs
  have hθ₁ := (le_div_iff₀ hnpos).mp hslope.1
  have hθ₂ := (le_div_iff₀ hnpos).mp hslope.2
  obtain ⟨Ω,hΩ,hW,hb⟩ := sosReferenceRadiusTiles_exists_planarChart φ hφ center r
  obtain ⟨L,U,hbox,hw⟩ := sosKernelWindow_faceBox φ hφ Ω center (r+1) (by linarith) hb
  let G := planarHistory_boxCopyGeometry n a b c hc hcOne hθ₁ hθ₂ L U w hw hwidth
  refine ⟨Ω,L,U,G,hΩ,hW,hb,hbox,(le_max_right _ _).trans_lt hnR,fun j => ?_⟩
  have hcN : c*(n : ℝ) ≤ (n : ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcOne hnpos.le
  exact_mod_cast (show ((U j : ℤ) : ℝ) - (L j : ℝ) + 2 < (n : ℝ) by
    have h := hw j
    change ((U j - L j : ℤ) : ℝ) ≤ w at h
    push_cast at h
    linarith)

/-- Two nested radius restrictions on the same reference have nested
literal planar tile charts once their union embeds. Thus the cutoff
radius does not select a different representative of any retained tile. -/
theorem sosRadiusPlanarCharts_nested {n a b : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.val)
    (center : DiagonalPoint) {r R : ℝ} (hrR : r ≤ R)
    (Ω Γ : Finset (HexVertex × HexVertex))
    (hΩ : (Ω : Set _) ⊆ surfacePlaquetteImage φ.val)
    (hΓ : (Γ : Set _) ⊆ surfacePlaquetteImage φ.val)
    (hΩproj : Ω.image (projectPeriodicTile n a b) =
      sosReferenceRadiusTiles φ (flatTorusProjection n a b center) r)
    (hΓproj : Γ.image (projectPeriodicTile n a b) =
      sosReferenceRadiusTiles φ (flatTorusProjection n a b center) R)
    (hΩball : ∀ e ∈ Ω, periodDistance true (triangleCenter e.1) center ≤ r+1 ∧
      periodDistance true (triangleCenter e.2) center ≤ r+1)
    (hΓball : ∀ e ∈ Γ, periodDistance true (triangleCenter e.1) center ≤ R+1 ∧
      periodDistance true (triangleCenter e.2) center ≤ R+1)
    (hn : 6 * (R+2) < (n : ℝ)) :
    Ω ⊆ Γ := by
  have hball : flatTorusBall n a b (flatTorusProjection n a b center) r ⊆
      flatTorusBall n a b (flatTorusProjection n a b center) R := by
    rintro _ ⟨x,y,hx,hy,hxy⟩
    exact ⟨x,y,hx,hy,hxy.trans_le hrR⟩
  let : Fintype (QuotientHexVertex (diagonalLattice n a b)) := Fintype.ofFinite _
  have htri : sosTriangleBall n a b (flatTorusProjection n a b center) r ⊆
      sosTriangleBall n a b (flatTorusProjection n a b center) R := by
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.trans hball⟩
  have htile : sosReferenceRadiusTiles φ (flatTorusProjection n a b center) r ⊆
      sosReferenceRadiusTiles φ (flatTorusProjection n a b center) R := by
    intro t ht
    obtain ⟨_,href,hu,hv⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,href,htri hu,htri hv⟩
  have hU : (↑(Ω ∪ Γ) : Set _) ⊆ (planarHistory_reference φ hφ).tiling := by
    intro e he
    exact (Finset.mem_union.mp he).elim (fun h => hΩ h) (fun h => hΓ h)
  have hUball (e) (he : e ∈ Ω ∪ Γ) :
      periodDistance true (triangleCenter e.1) center ≤ R + 1 ∧
        periodDistance true (triangleCenter e.2) center ≤ R + 1 := by
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨hu,hv⟩ := hΩball e h
      exact ⟨by linarith,by linarith⟩
    · exact hΓball e h
  have hi := sosKernelPatternProjection_injective
    (n := n) (Θ₁ := a) (Θ₂ := b) (planarHistory_reference φ hφ)
    (Ω ∪ Γ) hU center (R+1) (by linarith) hUball
  intro e he
  have hp : projectPeriodicTile n a b e ∈ Ω.image (projectPeriodicTile n a b) :=
    Finset.mem_image.mpr ⟨e,he,rfl⟩
  rw [hΩproj] at hp
  have hq := htile hp
  rw [← hΓproj] at hq
  obtain ⟨t,ht,hte⟩ := Finset.mem_image.mp hq
  exact hi (Finset.mem_union_right _ ht) (Finset.mem_union_left _ he) hte ▸ ht

end
end TiltedIsing.Impl.Transfer
end
