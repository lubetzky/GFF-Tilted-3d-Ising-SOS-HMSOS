-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarKernelLocalization

/-! # Assembly of the planar kernel identification

§6.3.1 [`sec:hmsos-reconstruction`] (`#planar-kernel-identification`), read. The carrier
bijections between the radius-truncated periodic fiber states, the compatible periodic marked
families, the chart-restricted planar families, and the planar radius gas states, with the
weights and the window observations transported.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
attribute [local instance] Classical.propDecidable
noncomputable section

noncomputable local instance planarKernelAssemblySiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- The chart-restricted radius family equivalence, with the cutoff correspondence supplied
mark by mark (§6.3.1 [`sec:hmsos-reconstruction`]). -/
noncomputable def hmsosPlanarChartMarkedRadiusFamilyEquivOfCut
    {n Θ₁ Θ₂ : ℕ+} (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (o : HexVertex) (r : ℕ)
    (hcut : ∀ d : {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
        U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))},
      hmsosPeriodicMarkedDefectInsideBall ψ
          (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r d.1 ↔
        ∀ t ∈ footprintStackPattern (periodicSortingPlanarReference ψ).spin
          (hmsosPlanarChartMarkedDefectEquiv ψ U hU d).1.1,
          t.1 ∈ honeycomb.ball o (r : ℕ∞) ∧ t.2 ∈ honeycomb.ball o (r : ℕ∞)) :
    HmsosPlanarChartPeriodicRadiusFamily ψ U o r ≃
      HmsosPlanarChartPlanarRadiusFamily ψ U o r := by
  classical
  let e := hmsosPlanarChartMarkedFamilyEquiv ψ U hU
  have hcutFamily (F : HmsosPlanarChartPeriodicFamily ψ U) :
      (∀ d ∈ F.1, hmsosPeriodicMarkedDefectInsideBall ψ
        (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r d.1) ↔
        (∀ d ∈ (e F).1,
          ∀ t ∈ footprintStackPattern (periodicSortingPlanarReference ψ).spin d.1.1,
            t.1 ∈ honeycomb.ball o (r : ℕ∞) ∧ t.2 ∈ honeycomb.ball o (r : ℕ∞)) := by
    constructor
    · intro h m hm
      change m ∈ F.1.map
        (hmsosPlanarChartMarkedDefectEquiv ψ U hU).toEmbedding at hm
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hm
      exact (hcut d).mp (h d hd)
    · intro h d hd
      have hm : hmsosPlanarChartMarkedDefectEquiv ψ U hU d ∈ (e F).1 := by
        change hmsosPlanarChartMarkedDefectEquiv ψ U hU d ∈ F.1.map
          (hmsosPlanarChartMarkedDefectEquiv ψ U hU).toEmbedding
        exact Finset.mem_map.mpr ⟨d, hd, rfl⟩
      exact (hcut d).mpr (h _ hm)
  refine
    { toFun := fun F => ⟨e F.1, (hcutFamily F.1).mp F.2⟩
      invFun := fun F => ⟨e.symm F.1, (hcutFamily (e.symm F.1)).mpr (by
        simpa using F.2)⟩
      left_inv := fun F => Subtype.ext (e.left_inv F.1)
      right_inv := fun F => Subtype.ext (e.right_inv F.1) }

/-- The underlying family of the cutoff equivalence is the chart family equivalence. -/
theorem hmsosPlanarChartMarkedRadiusFamilyEquivOfCut_val
    {n Θ₁ Θ₂ : ℕ+} (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (o : HexVertex) (r : ℕ) hcut (F : HmsosPlanarChartPeriodicRadiusFamily ψ U o r) :
    (hmsosPlanarChartMarkedRadiusFamilyEquivOfCut ψ U hU o r hcut F).1 =
      hmsosPlanarChartMarkedFamilyEquiv ψ U hU F.1 := rfl

/-- The chart data of the planar kernel identification for one window: the planar dot
localization around `c` (radius `6r`), injectivity of the transverse projection on the
coordinate ball of radius `6r + 6`, and injectivity of the planar triangle projection on the graph
ball of radius `r + 1` (§6.3.1 [`sec:hmsos-reconstruction`]). -/
structure HmsosPlanarKernelChartData {n Θ₁ Θ₂ : ℕ+} (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (o : HexVertex) (r : ℕ) (c : Square) : Prop where
  loc : ∀ x : Square, (planarFootprintDot ψ.sortSpin x).1 ∈ honeycomb.ball o (r : ℕ∞) →
    |x.1 - c.1| + |x.2 - c.2| ≤ ((6 * r : ℕ) : ℤ)
  inj : Set.InjOn (QuotientAddGroup.mk : Square → TransverseTorus n Θ₁ Θ₂)
    {x | |x.1 - c.1| + |x.2 - c.2| ≤ ((6 * r : ℕ) : ℤ) + 6}
  ballInj : Set.InjOn (hmsosPlanarTriangleProjection n Θ₁ Θ₂)
    (honeycomb.ball o ((r + 1 : ℕ) : ℕ∞))

/-- Every support whose footprint lies in the quotient ball lifts into the coordinate-ball
chart. -/
theorem hmsosKernelChart_support_subset {n Θ₁ Θ₂ : ℕ+}
    {ψ : PeriodicFootprintReference n Θ₁ Θ₂} {o : HexVertex} {r : ℕ} {c : Square}
    (hdata : HmsosPlanarKernelChartData ψ o r c)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : hmsosFootprintContainedInBall ψ D (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r) :
    D ⊆ (hmsosL1Ball c (6 * r)).image
      (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) := by
  intro v hv
  obtain ⟨x, hxv, hx⟩ := hmsosPlanar_support_lift_mem ψ o r c ((6 * r : ℕ) : ℤ) hdata.loc D hD hv
  exact Finset.mem_image.mpr ⟨x, mem_hmsosL1Ball.mpr hx, hxv⟩

/-- On the chart, the quotient cutoff and the planar cutoff of a marked defect agree: a planar
footprint lying over the quotient ball lies in the planar ball, by path lifting along its
connected tile set from one dot (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosKernelChart_cut {n Θ₁ Θ₂ : ℕ+}
    {ψ : PeriodicFootprintReference n Θ₁ Θ₂} {o : HexVertex} {r : ℕ} {c : Square}
    (hdata : HmsosPlanarKernelChartData ψ o r c)
    (d : {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
      (hmsosL1Ball c (6 * r)).image
        (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))}) :
    hmsosPeriodicMarkedDefectInsideBall ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r d.1 ↔
      ∀ t ∈ footprintStackPattern (periodicSortingPlanarReference ψ).spin
        (hmsosPlanarChartMarkedDefectEquiv ψ (hmsosL1Ball c (6 * r))
          (hmsos_chart_embedded c (6 * r) hdata.inj) d).1.1,
        t.1 ∈ honeycomb.ball o (r : ℕ∞) ∧ t.2 ∈ honeycomb.ball o (r : ℕ∞) := by
  classical
  let hS := hmsos_chart_embedded c (6 * r) hdata.inj
  let m := hmsosPlanarChartMarkedDefectMap ψ (hmsosL1Ball c (6 * r)) hS d.1 d.2
  have hmeq : (hmsosPlanarChartMarkedDefectEquiv ψ (hmsosL1Ball c (6 * r)) hS d).1 = m.1 := rfl
  rw [hmeq]
  have hmS : m.1.1 ⊆ hmsosL1Ball c (6 * r) := m.2.1
  have hN := hmsos_chart_stackNeighborhood_embedded c (6 * r) hdata.inj m.1.1 hmS
  have hballInj : Set.InjOn (hmsosPlanarTriangleProjection n Θ₁ Θ₂)
      (honeycomb.ball o (r : ℕ∞)) :=
    hdata.ballInj.mono (honeycomb.ball_mono (by exact_mod_cast Nat.le_succ r))
  constructor
  · intro hin
    have hadm := m.2.2
    have hfoot := hmsosPlanarChartMarkedDefectMap_footprint_eq ψ (hmsosL1Ball c (6 * r)) hS
      d.1 d.2 hN
    let P := footprintStackPattern (periodicSortingPlanarReference ψ).spin m.1.1
    have hπ : ∀ w ∈ ((triangleSupport P : Finset HexVertex) : Set HexVertex),
        hmsosPlanarTriangleProjection n Θ₁ Θ₂ w ∈
          hmsosReferenceBall (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r := by
      intro w hw
      obtain ⟨e, he, hwe⟩ := (mem_triangleSupport_iff _ _).mp (Finset.mem_coe.mp hw)
      have hadj : honeycomb.Adj e.1 e.2 := by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
        exact plaquetteEdge_adj b.1 b.2
      have ht : projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e) ∈
          periodicFootprintPattern ψ d.1.support := by
        rw [hfoot]
        exact Finset.mem_image.mpr ⟨e, he, rfl⟩
      have htile := hin _ ht
      rcases hmsosPlanarChart_projectedTile_endpoints e hadj with hpair | hpair
      · rcases hwe with rfl | rfl
        · rw [← hpair.1]; exact htile.1
        · rw [← hpair.2]; exact htile.2
      · rcases hwe with rfl | rfl
        · rw [← hpair.2]; exact htile.2
        · rw [← hpair.1]; exact htile.1
    obtain ⟨x, hx⟩ := hadm.1
    have hxN : x ∈ footprintStackNeighborhood m.1.1 := by
      apply Finset.mem_biUnion.mpr
      refine ⟨x, hx, ?_⟩
      simp [footprintSquareBlock, Prod.le_def]
    have hv₀P := planarFootprint_endpoints ψ.sortSpin m.1.1 (planarFootprintDot_mem ψ.sortSpin m.1.1 hxN)
    have hv₀π := hπ _ (Finset.mem_coe.mpr hv₀P.1)
    obtain ⟨x', hx'mk, hx'dot, hx'L⟩ := hmsosPlanar_quotientDot_lift_mem ψ o r c
      ((6 * r : ℕ) : ℤ) hdata.loc x hv₀π
    have hxL : |x.1 - c.1| + |x.2 - c.2| ≤ ((6 * r : ℕ) : ℤ) :=
      mem_hmsosL1Ball.mp (hmS hx)
    have hxx' : x' = x := hdata.inj (by
      change |x'.1 - c.1| + |x'.2 - c.2| ≤ ((6 * r : ℕ) : ℤ) + 6; omega)
      (by change |x.1 - c.1| + |x.2 - c.2| ≤ ((6 * r : ℕ) : ℤ) + 6; omega) hx'mk
    subst hxx'
    have hconn := footprintStackPattern_connected ψ.sortSpin ψ.sortSpin_monotone
      ψ.sortSpin_ends m.1.1 hadm.1 hadm.2.1
    have hall := hmsosPlanar_connected_subset_ball o r hdata.ballInj
      ((triangleSupport P : Finset HexVertex) : Set HexVertex) hconn.preconnected
      _ (Finset.mem_coe.mpr hv₀P.1) hx'dot hπ
    intro t ht
    have hend := planarFootprint_endpoints ψ.sortSpin m.1.1 ht
    exact ⟨hall _ (Finset.mem_coe.mpr hend.1), hall _ (Finset.mem_coe.mpr hend.2)⟩
  · intro hplanar
    exact (hmsosPlanarChartMarkedDefectInsideBall_iff ψ (hmsosL1Ball c (6 * r)) hS d.1 d.2 o r
      (honeycomb.ball o (r : ℕ∞)) subset_rfl hballInj hN hplanar).mpr hplanar

/-- Compatible periodic marked families with footprints in the quotient ball are exactly the
chart-restricted ones, because every such footprint lies over the chart
(§6.3.1 [`sec:hmsos-reconstruction`]). -/
noncomputable def hmsosKernelChart_periodicEquiv {n Θ₁ Θ₂ : ℕ+}
    {ψ : PeriodicFootprintReference n Θ₁ Θ₂} {o : HexVertex} {r : ℕ} {c : Square}
    (hdata : HmsosPlanarKernelChartData ψ o r c) :
    HmsosPeriodicMarkedAllowedFamily ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r ≃
      HmsosPlanarChartPeriodicRadiusFamily ψ (hmsosL1Ball c (6 * r)) o r := by
  classical
  let U := hmsosL1Ball c (6 * r)
  let p : HmsosPeriodicMarkedDefect ψ → Prop := fun d =>
    d.support ⊆ U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))
  have hsub : ∀ d : HmsosPeriodicMarkedDefect ψ,
      hmsosPeriodicMarkedDefectInsideBall ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r d →
        p d := fun d hd => hmsosKernelChart_support_subset hdata d.support hd
  refine
    { toFun := fun F => ⟨⟨F.1.1.subtype p, ?_⟩, ?_⟩
      invFun := fun F => ⟨⟨F.1.1.map (Function.Embedding.subtype p), ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro x hx y hy hxy
    exact F.1.2 (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy)
      (fun h => hxy (Subtype.ext h))
  · intro d hd
    exact F.2 d.1 (Finset.mem_subtype.mp hd)
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact F.1.2 ha hb (fun h => hxy (by simp [h]))
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hd
    exact F.2 a ha
  · intro F
    apply Subtype.ext
    apply Subtype.ext
    exact Finset.subtype_map_of_mem (fun d hd => hsub d (F.2 d hd))
  · intro F
    apply Subtype.ext
    apply Subtype.ext
    ext a
    simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨b, hb, hba⟩
      exact (Subtype.ext hba) ▸ hb
    · intro ha
      exact ⟨a, ha, rfl⟩

/-- A planar mark whose footprint lies in the planar ball is supported in the chart. -/
theorem hmsosKernelChart_planarMark_subset {n Θ₁ Θ₂ : ℕ+}
    {ψ : PeriodicFootprintReference n Θ₁ Θ₂} {o : HexVertex} {r : ℕ} {c : Square}
    (hdata : HmsosPlanarKernelChartData ψ o r c) (m : HmsosPlanarDefectMark)
    (hin : ∀ t ∈ footprintStackPattern (periodicSortingPlanarReference ψ).spin m.1,
      t.1 ∈ honeycomb.ball o (r : ℕ∞) ∧ t.2 ∈ honeycomb.ball o (r : ℕ∞)) :
    m.1 ⊆ hmsosL1Ball c (6 * r) := by
  intro x hx
  have hxN : x ∈ footprintStackNeighborhood m.1 := by
    apply Finset.mem_biUnion.mpr
    refine ⟨x, hx, ?_⟩
    simp [footprintSquareBlock, Prod.le_def]
  exact mem_hmsosL1Ball.mpr (hdata.loc x
    (hin _ (planarFootprintDot_mem ψ.sortSpin m.1 hxN)).1)

/-- Chart-restricted planar families with footprints in the planar ball are exactly the planar
radius gas states (§6.3.1 [`sec:hmsos-reconstruction`]). -/
noncomputable def hmsosKernelChart_planarEquiv {n Θ₁ Θ₂ : ℕ+}
    {ψ : PeriodicFootprintReference n Θ₁ Θ₂} {o : HexVertex} {r : ℕ} {c : Square}
    (hdata : HmsosPlanarKernelChartData ψ o r c) :
    HmsosPlanarChartPlanarRadiusFamily ψ (hmsosL1Ball c (6 * r)) o r ≃
      HmsosPlanarRadiusGasState (periodicSortingPlanarReference ψ) o r := by
  classical
  let U := hmsosL1Ball c (6 * r)
  let φ := periodicSortingPlanarReference ψ
  let p : HmsosPlanarDefectMark → Prop := fun m => m.1 ⊆ U ∧ HmsosPlanarMarkAdmissible φ m
  have hp : ∀ G : HmsosPlanarRadiusGasState φ o r, ∀ m ∈ G.1, p m := by
    intro G m hm
    exact ⟨hmsosKernelChart_planarMark_subset hdata m (G.2.2.2 m hm), G.2.1 m hm⟩
  refine
    { toFun := fun F => ⟨F.1.1.map (Function.Embedding.subtype p), ?_, ?_, ?_⟩
      invFun := fun G => ⟨⟨G.1.subtype p, ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hd
    exact a.2.2
  · intro d hd e he hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hd
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp he
    exact F.1.2 ha hb (fun h => hne (by simp [h]))
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hd
    exact F.2 a ha
  · intro x hx y hy hxy
    have hx' := Finset.mem_subtype.mp hx
    have hy' := Finset.mem_subtype.mp hy
    exact G.2.2.1 _ hx' _ hy' (fun h => hxy (Subtype.ext h))
  · intro d hd
    exact G.2.2.2 d.1 (Finset.mem_subtype.mp hd)
  · intro F
    apply Subtype.ext
    apply Subtype.ext
    ext a
    simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨b, hb, hba⟩
      exact (Subtype.ext hba) ▸ hb
    · intro ha
      exact ⟨a, ha, rfl⟩
  · intro G
    apply Subtype.ext
    exact Finset.subtype_map_of_mem (hp G)

/-- The composite carrier bijection from the radius-truncated periodic fiber states to the planar
radius gas states. -/
noncomputable def hmsosKernelChart_stateEquiv {n Θ₁ Θ₂ : ℕ+}
    {ψ : PeriodicFootprintReference n Θ₁ Θ₂} {o : HexVertex} {r : ℕ} {c : Square}
    (hdata : HmsosPlanarKernelChartData ψ o r c) :
    HmsosRadiusTruncatedStateSpace ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r ≃
      HmsosPlanarRadiusGasState (periodicSortingPlanarReference ψ) o r :=
  (hmsosPeriodicMarkedTruncatedEquiv ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r).symm.trans
    ((hmsosKernelChart_periodicEquiv hdata).trans
      ((hmsosPlanarChartMarkedRadiusFamilyEquivOfCut ψ (hmsosL1Ball c (6 * r))
        (hmsos_chart_embedded c (6 * r) hdata.inj) o r (hmsosKernelChart_cut hdata)).trans
      (hmsosKernelChart_planarEquiv hdata)))

/-- The product of any per-mark quantity over the chart-restricted periodic family is the
product over the family itself. -/
theorem hmsosKernelChart_periodicEquiv_prod {n Θ₁ Θ₂ : ℕ+}
    {ψ : PeriodicFootprintReference n Θ₁ Θ₂} {o : HexVertex} {r : ℕ} {c : Square}
    (hdata : HmsosPlanarKernelChartData ψ o r c)
    (F : HmsosPeriodicMarkedAllowedFamily ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r)
    (g : HmsosPeriodicMarkedDefect ψ → ENNReal) :
    ∏ d ∈ (hmsosKernelChart_periodicEquiv hdata F).1.1, g d.1 = ∏ d ∈ F.1.1, g d := by
  classical
  let U := hmsosL1Ball c (6 * r)
  let p : HmsosPeriodicMarkedDefect ψ → Prop := fun d =>
    d.support ⊆ U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))
  have hsub : ∀ d ∈ F.1.1, p d := fun d hd =>
    hmsosKernelChart_support_subset hdata d.support (F.2 d hd)
  have hmap := Finset.subtype_map_of_mem hsub
  calc
    ∏ d ∈ (hmsosKernelChart_periodicEquiv hdata F).1.1, g d.1
        = ∏ d ∈ F.1.1.subtype p, g d.1 := rfl
    _ = ∏ d ∈ (F.1.1.subtype p).map (Function.Embedding.subtype p), g d := by
      rw [Finset.prod_map]; rfl
    _ = ∏ d ∈ F.1.1, g d := by rw [hmap]

/-- The planar radius gas weight of a chart-restricted planar family. -/
theorem hmsosKernelChart_planarEquiv_weight {n Θ₁ Θ₂ : ℕ+}
    {ψ : PeriodicFootprintReference n Θ₁ Θ₂} {o : HexVertex} {r : ℕ} {c : Square}
    (hdata : HmsosPlanarKernelChartData ψ o r c) (β : ℝ)
    (F : HmsosPlanarChartPlanarRadiusFamily ψ (hmsosL1Ball c (6 * r)) o r) :
    hmsosPlanarRadiusGasWeight β (periodicSortingPlanarReference ψ) o r
      (hmsosKernelChart_planarEquiv hdata F) =
      hmsosPlanarChartPlanarFamilyWeight β ψ F.1 := by
  classical
  unfold hmsosPlanarRadiusGasWeight hmsosPlanarChartPlanarFamilyWeight
  change ∏ d ∈ F.1.1.map (Function.Embedding.subtype _), _ = _
  rw [Finset.prod_map]
  rfl

/-- The weight of a radius-truncated periodic fiber state is the planar radius gas weight of its
image under the carrier bijection: both are the product of the isolated activities of the
connected components, transported by the chart (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosKernelChart_weight {n Θ₁ Θ₂ : ℕ+}
    {ψ : PeriodicFootprintReference n Θ₁ Θ₂} {o : HexVertex} {r : ℕ} {c : Square}
    (hdata : HmsosPlanarKernelChartData ψ o r c) (β : ℝ)
    (s : HmsosRadiusTruncatedStateSpace ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r) :
    hmsosRadiusTruncatedStateWeight β ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r s =
      hmsosPlanarRadiusGasWeight β (periodicSortingPlanarReference ψ) o r
        (hmsosKernelChart_stateEquiv hdata s) := by
  classical
  let q := hmsosPlanarTriangleProjection n Θ₁ Θ₂ o
  let eT := hmsosPeriodicMarkedTruncatedEquiv ψ q r
  let F := eT.symm s
  let E1F := hmsosKernelChart_periodicEquiv hdata F
  let E2 := hmsosPlanarChartMarkedRadiusFamilyEquivOfCut ψ (hmsosL1Ball c (6 * r))
    (hmsos_chart_embedded c (6 * r) hdata.inj) o r (hmsosKernelChart_cut hdata)
  have hs : s.val = (hmsosPeriodicMarkedFamily_toState F.1).val := by
    have := congrArg Subtype.val (eT.apply_symm_apply s)
    exact this.symm
  have h1 : hmsosRadiusTruncatedStateWeight β ψ q r s =
      ∏ d ∈ F.1.1, hmsosPeriodicMarkedDefectActivity ψ β d := by
    have h := hmsosPeriodicMarkedFamily_weightFactorizationNNReal β ψ F.1
    unfold TiltedIsing.Impl.Ising.ContourGas.familyWeight at h
    simp only [hmsosPeriodicMarkedDefectActivityNNReal_coe] at h
    unfold hmsosRadiusTruncatedStateWeight
    rw [hs]
    exact h.symm
  have h2 : ∏ d ∈ F.1.1, hmsosPeriodicMarkedDefectActivity ψ β d =
      hmsosPlanarChartPeriodicFamilyWeight β ψ E1F.1 := by
    unfold hmsosPlanarChartPeriodicFamilyWeight
    exact (hmsosKernelChart_periodicEquiv_prod hdata F
      (hmsosPeriodicMarkedDefectActivity ψ β)).symm
  have h3 := hmsosPlanarChartMarkedFamilyWeight_eq β ψ (hmsosL1Ball c (6 * r))
    (hmsos_chart_embedded c (6 * r) hdata.inj) E1F.1
  have h4 := hmsosKernelChart_planarEquiv_weight hdata β (E2 E1F)
  change _ = hmsosPlanarRadiusGasWeight β (periodicSortingPlanarReference ψ) o r
    (hmsosKernelChart_planarEquiv hdata (E2 E1F))
  rw [h4, h1, h2]
  exact h3

/-- The chart mark of a component atom is the embedded mark of that component of the state:
both record the support lift in the chart and every changed cube of the state over it
(§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosKernelChart_chartMark_eq_embedded {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂) (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (σ : HmsosPeriodicCompleteFiberState ψ)
    (D : Finset (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂)))
    (hD : D ∈ quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
      (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
        ψ.quotientHeight σ.1))
    (hp : (hmsosPeriodicCompleteState_componentAtom σ D hD).support ⊆
      U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) :
    (hmsosPlanarChartMarkedDefectMap ψ U hU
      (hmsosPeriodicCompleteState_componentAtom σ D hD) hp).1 =
      hmsosEmbeddedPeriodicMark ψ σ.1 D U := by
  classical
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let φ := periodicSortingPlanarReference ψ
  let atom := hmsosPeriodicCompleteState_componentAtom σ D hD
  let E := chartSupportLift Q U atom.support
  have hEsub : E ⊆ U := chartSupportLift_subset Q U atom.support
  have hEchart : EmbeddedSupportChart Q E := EmbeddedSupportChart.mono hU hEsub
  have hEimage : E.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) =
      atom.support := chartSupportLift_image Q U atom.support hp
  have hconn : PeriodicSupportConnected atom.support :=
    (TiltedIsing.Impl.RG.CanonicalPeriodicGas.periodicSupportConnected_iff_quotientGraph
      atom.support).2 atom.supportConnected.2
  have hEconn : PeriodicSupportConnected
      (E.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) := by
    simpa [hEimage] using hconn
  have hEplanar : IsPlanarDefectSupport E :=
    (periodicSupportConnected_image_iff E hEchart).mp hEconn
  let hstate := hmsosPlanarChartMarkedDefectFiberState ψ U hU atom hp
  let mark := hmsosPlanarPeriodicFiberMarkEquiv ψ E hEchart hEplanar hstate
  have hmap : (hmsosPlanarChartMarkedDefectMap ψ U hU atom hp).1 = mark.1 := by
    unfold hmsosPlanarChartMarkedDefectMap
    rfl
  rw [hmap]
  have hsupp : mark.1.1 = E := mark.2.1
  have hbase : HMSOSLocalMonotonicity (sosSpin ψ.quotientHeight.val) := by
    rw [ψ.quotientHeight_spin]
    exact ⟨hmsos_antitone_of_monotone3 ψ.sortSpin_monotone 0,
      hmsos_antitone_of_monotone3 ψ.sortSpin_monotone 1⟩
  let e := quotientPlanarHmsosFiberEquiv Q ψ.quotientHeight E hEchart hbase
  have hchanges : ∀ c : Cube, c ∈ mark.1.2 ↔
      squareOfCube c ∈ E ∧ (e hstate).val c ≠ φ.spin c := fun c =>
    mem_hmsosPlanarChangedCubesOn E (e hstate).val φ.spin (e hstate).2.1.1.1
      (hmsosPlanarReferenceVerticalEnds φ) c
  have hmark := hmsosPlanarFiniteCoordinateMark_eq_of_fiberEquiv ψ E hEchart hstate
  have href (c : Cube) : sosSpin ψ.quotientHeight.val c = φ.spin c := by
    simpa [φ, periodicSortingPlanarReference] using congrFun ψ.quotientHeight_spin c
  have hpatch : ∀ c : Cube, QuotientAddGroup.mk (squareOfCube c) ∈ D →
      hstate.val.val c = σ.1.1 c := by
    intro c hc
    have hconfig := hmsosPeriodicCompleteState_componentAtom_config σ D hD
    have : hstate.val.val = atom.state.1.1 := rfl
    rw [this, hconfig]
    simp [isolateQuotientPatch, hc]
  let D' : Finset (TransverseTorus n Θ₁ Θ₂) := D
  have hEmem : ∀ x : Square, x ∈ E ↔
      x ∈ U ∧ (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂) ∈ D' := by
    intro x
    simp only [E, chartSupportLift, Finset.mem_filter]
    exact Iff.rfl
  apply Prod.ext
  · rw [hsupp]
    ext x
    rw [hEmem]
    simp only [hmsosEmbeddedPeriodicMark, Finset.mem_filter]
    exact Iff.rfl
  · ext c
    rw [hchanges]
    have hcm := congrFun hmark c
    simp only [hmsosPlanarFiniteCoordinateMark] at hcm
    simp only [hmsosEmbeddedPeriodicMark, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      hmsosIsolatedSpinChange]
    have hrel : squareOfCube c ∈ E →
        ((e hstate).val c ≠ φ.spin c ↔ σ.1.1 c ≠ φ.spin c) := by
      intro hcE
      obtain ⟨-, hcD⟩ := (hEmem _).mp hcE
      simp only [hcE, ↓reduceIte] at hcm
      rw [href c, hpatch c hcD] at hcm
      exact (decide_eq_decide.mp hcm).symm
    have hrhs : (squareOfCube c ∈ U ∧
        (if (QuotientAddGroup.mk (squareOfCube c) : TransverseTorus n Θ₁ Θ₂) ∈
            (D' : Set (TransverseTorus n Θ₁ Θ₂)) then
          decide (σ.1.1 c ≠ sosSpin ψ.quotientHeight.val c) else false) = true) ↔
        (squareOfCube c ∈ E ∧ σ.1.1 c ≠ φ.spin c) := by
      constructor
      · rintro ⟨hU', hb⟩
        by_cases hm : (QuotientAddGroup.mk (squareOfCube c) : TransverseTorus n Θ₁ Θ₂) ∈ D'
        · have hm' : (QuotientAddGroup.mk (squareOfCube c) : TransverseTorus n Θ₁ Θ₂) ∈
              (D' : Set (TransverseTorus n Θ₁ Θ₂)) := hm
          simp only [hm', ↓reduceIte] at hb
          exact ⟨(hEmem _).mpr ⟨hU', hm⟩, by simpa [href c] using hb⟩
        · have hm' : (QuotientAddGroup.mk (squareOfCube c) : TransverseTorus n Θ₁ Θ₂) ∉
              (D' : Set (TransverseTorus n Θ₁ Θ₂)) := hm
          simp only [hm', ↓reduceIte] at hb
          exact absurd hb (by simp)
      · rintro ⟨hE', hne⟩
        obtain ⟨hU', hm⟩ := (hEmem _).mp hE'
        have hm' : (QuotientAddGroup.mk (squareOfCube c) : TransverseTorus n Θ₁ Θ₂) ∈
            (D' : Set (TransverseTorus n Θ₁ Θ₂)) := hm
        refine ⟨hU', ?_⟩
        simp only [hm', ↓reduceIte]
        simpa [href c] using hne
    refine Iff.trans ?_ hrhs.symm
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (hrel h1).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (hrel h1).mpr h2⟩

/-- Membership in the planar image of a state: the marks are the chart marks of the atoms of the
state's marked family. -/
theorem hmsosKernelChart_stateEquiv_mem {n Θ₁ Θ₂ : ℕ+}
    {ψ : PeriodicFootprintReference n Θ₁ Θ₂} {o : HexVertex} {r : ℕ} {c : Square}
    (hdata : HmsosPlanarKernelChartData ψ o r c)
    (s : HmsosRadiusTruncatedStateSpace ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r)
    (m : HmsosPlanarDefectMark) :
    m ∈ (hmsosKernelChart_stateEquiv hdata s).1 ↔
      ∃ d ∈ ((hmsosPeriodicMarkedTruncatedEquiv ψ
          (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r).symm s).1.1,
        ∃ hp : d.support ⊆ (hmsosL1Ball c (6 * r)).image
            (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)),
          (hmsosPlanarChartMarkedDefectMap ψ (hmsosL1Ball c (6 * r))
            (hmsos_chart_embedded c (6 * r) hdata.inj) d hp).1 = m := by
  classical
  constructor
  · intro hm
    change m ∈ (((((hmsosKernelChart_periodicEquiv hdata
      ((hmsosPeriodicMarkedTruncatedEquiv ψ
          (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r).symm s)).1.1).map
        (hmsosPlanarChartMarkedDefectEquiv ψ (hmsosL1Ball c (6 * r))
          (hmsos_chart_embedded c (6 * r) hdata.inj)).toEmbedding).map
        (Function.Embedding.subtype _))) at hm
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hm
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
    exact ⟨z.1, Finset.mem_subtype.mp hz, z.2, rfl⟩
  · rintro ⟨d, hd, hp, rfl⟩
    change _ ∈ (((((hmsosKernelChart_periodicEquiv hdata
      ((hmsosPeriodicMarkedTruncatedEquiv ψ
          (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r).symm s)).1.1).map
        (hmsosPlanarChartMarkedDefectEquiv ψ (hmsosL1Ball c (6 * r))
          (hmsos_chart_embedded c (6 * r) hdata.inj)).toEmbedding).map
        (Function.Embedding.subtype _)))
    refine Finset.mem_map.mpr ⟨_, Finset.mem_map.mpr ⟨⟨d, hp⟩, ?_, rfl⟩, rfl⟩
    exact Finset.mem_subtype.mpr hd

/-- The atoms of the marked family of a truncated state are the component atoms. -/
theorem hmsosKernelChart_family_mem {n Θ₁ Θ₂ : ℕ+}
    {ψ : PeriodicFootprintReference n Θ₁ Θ₂} {o : HexVertex} {r : ℕ}
    (s : HmsosRadiusTruncatedStateSpace ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r)
    (d : HmsosPeriodicMarkedDefect ψ) :
    d ∈ ((hmsosPeriodicMarkedTruncatedEquiv ψ
        (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r).symm s).1.1 ↔
      ∃ D, ∃ hD : D ∈ quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
        (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
          ψ.quotientHeight s.1),
        hmsosPeriodicCompleteState_componentAtom (⟨s.1, s.2.1⟩ : HmsosPeriodicCompleteFiberState ψ)
          D hD = d := by
  classical
  change d ∈ Finset.univ.image (fun E : {E // E ∈ quotientSupportComponentFamily
      (periodicFootprintQuotient n Θ₁ Θ₂)
      (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
        ψ.quotientHeight s.1)} =>
      hmsosPeriodicCompleteState_componentAtom
        (⟨s.1, s.2.1⟩ : HmsosPeriodicCompleteFiberState ψ) E.1 E.2) ↔ _
  constructor
  · intro h
    obtain ⟨E, -, rfl⟩ := Finset.mem_image.mp h
    exact ⟨E.1, E.2, rfl⟩
  · rintro ⟨D, hD, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨D, hD⟩, Finset.mem_univ _, rfl⟩

/-- The observed embedded list of a truncated state is the window-selected sub-family of its planar
image: the chart mark of each component atom is its embedded mark, and the footprint meets the
window on the torus exactly when the planar footprint meets it
(§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosKernelChart_observation {n Θ₁ Θ₂ : ℕ+}
    {ψ : PeriodicFootprintReference n Θ₁ Θ₂} {o : HexVertex} {r : ℕ} {c : Square}
    (hdata : HmsosPlanarKernelChartData ψ o r c)
    (A : Finset HexVertex) (hA : ∀ v ∈ A, v ∈ honeycomb.ball o (r : ℕ∞))
    (s : HmsosRadiusTruncatedStateSpace ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r) :
    hmsosEmbeddedPeriodicList ψ s.val
        (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) (hmsosL1Ball c (6 * r)) =
      (hmsosKernelChart_stateEquiv hdata s).1.filter fun d =>
        ∃ v ∈ A, ∃ t ∈ footprintStackPattern (periodicSortingPlanarReference ψ).spin d.1,
          v = t.1 ∨ v = t.2 := by
  classical
  let U := hmsosL1Ball c (6 * r)
  let hS := hmsos_chart_embedded c (6 * r) hdata.inj
  let σ' : HmsosPeriodicCompleteFiberState ψ := ⟨s.1, s.2.1⟩
  have hballInj : Set.InjOn (hmsosPlanarTriangleProjection n Θ₁ Θ₂)
      (honeycomb.ball o (r : ℕ∞)) :=
    hdata.ballInj.mono (honeycomb.ball_mono (by exact_mod_cast Nat.le_succ r))
  -- window correspondence for the atom of a component
  have hwindow : ∀ (D : Finset (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂)))
      (hD : D ∈ quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
        (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
          ψ.quotientHeight s.1))
      (hp : (hmsosPeriodicCompleteState_componentAtom σ' D hD).support ⊆
        U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))),
      (∃ t ∈ periodicFootprintPattern ψ D,
        t.1 ∈ A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂) ∨
          quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 ∈
            A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) ↔
      ∃ v ∈ A, ∃ t ∈ footprintStackPattern (periodicSortingPlanarReference ψ).spin
          (hmsosPlanarChartMarkedDefectMap ψ U hS
            (hmsosPeriodicCompleteState_componentAtom σ' D hD) hp).1.1,
        v = t.1 ∨ v = t.2 := by
    intro D hD hp
    let atom := hmsosPeriodicCompleteState_componentAtom σ' D hD
    let m := hmsosPlanarChartMarkedDefectMap ψ U hS atom hp
    have hmS : m.1.1 ⊆ U := m.2.1
    have hN := hmsos_chart_stackNeighborhood_embedded c (6 * r) hdata.inj m.1.1 hmS
    have hinside : hmsosPeriodicMarkedDefectInsideBall ψ
        (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r atom := s.2.2 D hD
    have hpattern := (hmsosKernelChart_cut hdata ⟨atom, hp⟩).mp hinside
    have hw := hmsosPlanarChartMarkedDefect_meetsWindow_iff ψ U hS atom hp A
      (honeycomb.ball o (r : ℕ∞)) hA hballInj hN hpattern
    exact hw.trans (hmsosPlanarPatternWindowObservation_iff A _).symm
  apply Finset.ext
  intro m
  rw [Finset.mem_filter, hmsosKernelChart_stateEquiv_mem hdata s m]
  have hL : m ∈ hmsosEmbeddedPeriodicList ψ s.val
        (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) U ↔
      ∃ D, (D ∈ quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
          (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
            ψ.quotientHeight s.1) ∧
        ∃ t ∈ periodicFootprintPattern ψ D,
          t.1 ∈ A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂) ∨
            quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 ∈
              A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) ∧
        hmsosEmbeddedPeriodicMark ψ s.1 D U = m := by
    unfold hmsosEmbeddedPeriodicList
    rw [Finset.mem_image]
    constructor
    · rintro ⟨D, hD, rfl⟩
      exact ⟨D, Finset.mem_filter.mp hD, rfl⟩
    · rintro ⟨D, hD, rfl⟩
      exact ⟨D, Finset.mem_filter.mpr hD, rfl⟩
  rw [hL]
  constructor
  · rintro ⟨D, ⟨hD, htouch⟩, rfl⟩
    have hfoot : hmsosFootprintContainedInBall ψ D
        (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r := s.2.2 D hD
    have hp : (hmsosPeriodicCompleteState_componentAtom σ' D hD).support ⊆
        U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) :=
      hmsosKernelChart_support_subset hdata D hfoot
    have hM := hmsosKernelChart_chartMark_eq_embedded ψ U hS σ' D hD hp
    refine ⟨⟨_, (hmsosKernelChart_family_mem s _).mpr ⟨D, hD, rfl⟩, hp, hM⟩, ?_⟩
    rw [← hM]
    exact (hwindow D hD hp).mp htouch
  · rintro ⟨⟨d, hd, hp, hdm⟩, hsel⟩
    obtain ⟨D, hD, rfl⟩ := (hmsosKernelChart_family_mem s d).mp hd
    have hM := hmsosKernelChart_chartMark_eq_embedded ψ U hS σ' D hD hp
    refine ⟨D, ⟨hD, ?_⟩, ?_⟩
    · rw [← hdm] at hsel
      exact (hwindow D hD hp).mpr hsel
    · rw [← hdm]
      exact hM.symm

/-- The planar radius kernel is the law of the window observation under the normalized planar gas
weight, once the normalizer is positive and finite. -/
theorem hmsosPlanarRadiusKernel_eq_toMeasure (β : ℝ) (φ : PlanarFootprintReference)
    (A : Finset HexVertex) (o : HexVertex) (r : ℕ)
    (hpos : (∑' F, hmsosPlanarRadiusGasWeight β φ o r F) ≠ 0)
    (htop : (∑' F, hmsosPlanarRadiusGasWeight β φ o r F) ≠ ⊤) :
    hmsosPlanarRadiusKernel β φ A o r =
      ((PMF.normalize (hmsosPlanarRadiusGasWeight β φ o r) hpos htop).map
        (hmsosPlanarRadiusGasObservation φ o r A)).toMeasure := by
  classical
  apply Measure.ext_of_singleton
  intro a
  have hmeas : MeasurableSet ({a} : Set HmsosPlanarCommonList) := trivial
  rw [PMF.toMeasure_apply_singleton _ _ hmeas, PMF.map_apply]
  simp only [hmsosPlanarRadiusKernel, Measure.smul_apply, Measure.sum_apply _ hmeas,
    Measure.dirac_apply' _ hmeas, smul_eq_mul]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro F
  have hn : (PMF.normalize (hmsosPlanarRadiusGasWeight β φ o r) hpos htop) F =
      hmsosPlanarRadiusGasWeight β φ o r F *
        (∑' F, hmsosPlanarRadiusGasWeight β φ o r F)⁻¹ := rfl
  rw [hn]
  by_cases h : a = hmsosPlanarRadiusGasObservation φ o r A F
  · simp [h, Set.indicator, mul_comm]
  · have h' : hmsosPlanarRadiusGasObservation φ o r A F ∉ ({a} : Set HmsosPlanarCommonList) := by
      intro hm
      exact h (Set.mem_singleton_iff.mp hm).symm
    simp [h, h', Set.indicator]

/-- On the chart, the planar radius kernel is a probability measure and equals the pulled-back
periodic radius kernel (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosKernelChart_kernel_eq {n Θ₁ Θ₂ : ℕ+}
    {ψ : PeriodicFootprintReference n Θ₁ Θ₂} {o : HexVertex} {r : ℕ} {c : Square}
    (hdata : HmsosPlanarKernelChartData ψ o r c) (β : ℝ)
    (hβ : hmsosConditionalLocalityBetaThreshold ≤ β)
    (A : Finset HexVertex) (hA : ∀ v ∈ A, v ∈ honeycomb.ball o (r : ℕ∞)) :
    IsProbabilityMeasure
      (hmsosPlanarRadiusKernel β (periodicSortingPlanarReference ψ) A o r) ∧
    hmsosPlanarRadiusKernel β (periodicSortingPlanarReference ψ) A o r =
      hmsosPulledBackPeriodicRadiusKernel β ψ A o r (hmsosL1Ball c (6 * r)) hβ := by
  classical
  let q := hmsosPlanarTriangleProjection n Θ₁ Θ₂ o
  let φ := periodicSortingPlanarReference ψ
  let e := hmsosKernelChart_stateEquiv hdata
  let hsummable : ∃ β₀ : ℝ, β₀ ≤ β ∧
      Summable (quotientFiberBoltzmannWeight β (periodicFootprintQuotient n Θ₁ Θ₂)
        ψ.quotientHeight) :=
    ⟨hmsosConditionalLocalityBetaThreshold, hβ,
      hmsosConditionalLocalityWeightSummable_of_largeBeta β ψ hβ⟩
  have hnorm := hmsosRadiusTruncatedStateWeight_normalizer_good β ψ q r hsummable
  have hweight : ∀ s, hmsosRadiusTruncatedStateWeight β ψ q r s =
      hmsosPlanarRadiusGasWeight β φ o r (e s) := hmsosKernelChart_weight hdata β
  have hZ : (∑' F, hmsosPlanarRadiusGasWeight β φ o r F) =
      ∑' s, hmsosRadiusTruncatedStateWeight β ψ q r s := by
    calc
      (∑' F, hmsosPlanarRadiusGasWeight β φ o r F) =
          ∑' s, hmsosPlanarRadiusGasWeight β φ o r (e s) :=
        (e.tsum_eq (hmsosPlanarRadiusGasWeight β φ o r)).symm
      _ = _ := tsum_congr fun s => (hweight s).symm
  have hposP : (∑' F, hmsosPlanarRadiusGasWeight β φ o r F) ≠ 0 := by
    rw [hZ]; exact hnorm.1
  have htopP : (∑' F, hmsosPlanarRadiusGasWeight β φ o r F) ≠ ⊤ := by
    rw [hZ]; exact hnorm.2
  let read : HmsosRadiusTruncatedStateSpace ψ q r → HmsosPlanarCommonList := fun σ =>
    (Quotient.mk hmsosPlanarCommonListSetoid
      (hmsosEmbeddedPeriodicList ψ σ.val (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂))
        (hmsosL1Ball c (6 * r))) :
        HmsosPlanarCommonList)
  have hobserve : ∀ s, read s = hmsosPlanarRadiusGasObservation φ o r A (e s) := by
    intro s
    change Quotient.mk _ _ = Quotient.mk _ _
    exact congrArg (Quotient.mk hmsosPlanarCommonListSetoid)
      (hmsosKernelChart_observation hdata A hA s)
  have hlaw := normalizedMarkedLaw_map_eq_of_equiv
    (hmsosRadiusTruncatedStateWeight β ψ q r) (hmsosPlanarRadiusGasWeight β φ o r)
    e read (hmsosPlanarRadiusGasObservation φ o r A) hweight hobserve
    hnorm.1 hnorm.2 hposP htopP
  have hkernel : hmsosPlanarRadiusKernel β φ A o r =
      hmsosPulledBackPeriodicRadiusKernel β ψ A o r (hmsosL1Ball c (6 * r)) hβ := by
    rw [hmsosPlanarRadiusKernel_eq_toMeasure β φ A o r hposP htopP, ← hlaw]
    rfl
  refine ⟨?_, hkernel⟩
  rw [hkernel]
  exact PMF.toMeasure.isProbabilityMeasure _

/-- Every component of a truncated state has a connected lift in the chart: the lift is the part of
the chart over the component, which is nonempty and `*`-connected because the quotient map is a
graph embedding on the chart (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosKernelChart_component_lift {n Θ₁ Θ₂ : ℕ+}
    [instDec : DecidableEq (TransverseTorus n Θ₁ Θ₂)]
    {ψ : PeriodicFootprintReference n Θ₁ Θ₂} {o : HexVertex} {r : ℕ} {c : Square}
    (hdata : HmsosPlanarKernelChartData ψ o r c)
    (σ : HmsosRadiusTruncatedStateSpace ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r)
    (D : Finset (TransverseQuotientSites (periodicFootprintQuotient n Θ₁ Θ₂)))
    (hD : D ∈ quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
      (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
        ψ.quotientHeight σ.val))
    (E : Finset Square)
    (hE : ∀ x : Square, x ∈ E ↔ x ∈ hmsosL1Ball c (6 * r) ∧
      (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂) ∈ D) :
    E.Nonempty ∧ SqStarConnected (E : Set Square) ∧
      (Finset.image (fun x : Square =>
        (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂)) E) = D := by
  classical
  have hfoot : hmsosFootprintContainedInBall ψ D
      (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r := σ.2.2 D hD
  have himg : Finset.image (fun x : Square =>
      (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂)) E = D := by
    ext v
    constructor
    · intro hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      exact ((hE x).mp hx).2
    · intro hv
      obtain ⟨x, hxv, hx⟩ := hmsosPlanar_support_lift_mem ψ o r c _ hdata.loc D hfoot hv
      exact Finset.mem_image.mpr ⟨x, (hE x).mpr ⟨mem_hmsosL1Ball.mpr hx, hxv ▸ hv⟩, hxv⟩
  have hS := hmsos_chart_embedded c (6 * r) hdata.inj
  have hEsub : E ⊆ hmsosL1Ball c (6 * r) := fun x hx => ((hE x).mp hx).1
  have hEchart : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) E :=
    EmbeddedSupportChart.mono hS hEsub
  have hconnD : PeriodicSupportConnected D :=
    (TiltedIsing.Impl.RG.CanonicalPeriodicGas.periodicSupportConnected_iff_quotientGraph D).2
      (hmsosMarkedComponentFamily_member_connected hD).2
  have hEconn : PeriodicSupportConnected
      (E.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) := by
    have h : E.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) = D := by
      ext v
      constructor
      · intro hv
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
        exact ((hE x).mp hx).2
      · intro hv
        have := himg ▸ hv
        obtain ⟨x, hx, hxv⟩ := Finset.mem_image.mp this
        exact Finset.mem_image.mpr ⟨x, hx, hxv⟩
    rw [h]
    exact hconnD
  have hplanar := (periodicSupportConnected_image_iff E hEchart).mp (by convert hEconn)
  exact ⟨hplanar.1, hplanar.2, himg⟩

end
end TiltedIsing.Impl.Transfer
end
