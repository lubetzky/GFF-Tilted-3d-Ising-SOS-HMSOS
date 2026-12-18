-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarKernelStatement
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMarkedFiberLaw
public import TiltedIsing.Impl.RG.CanonicalPeriodicSupportGraph

/-! # Marked defects through a common finite chart

The fixed-support quotient-to-plane mark equivalence extends to each marked periodic defect
whose support lies in a common chart (§6.3.1 [`sec:hmsos-reconstruction`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
attribute [local instance] Classical.propDecidable

noncomputable local instance planarMarkedChartSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

noncomputable local instance planarMarkedChartQuotientSiteEq (Q : FiniteTransverseQuotient) :
    DecidableEq (TransverseQuotientSites Q) := Classical.decEq _

def hmsosPlanarMarkedChartUnsortHex (v : HexVertex) : HexVertex :=
  ((v.1.2 - v.1.1 - if v.2 then 1 else 0, -v.1.1 - 1), v.2)

theorem hmsosPlanarMarkedChart_sortUnsort (v : HexVertex) :
    hmsosSortHex (hmsosPlanarMarkedChartUnsortHex v) = v := by
  obtain ⟨p, b⟩ := v
  cases b <;> ext <;> simp [hmsosSortHex, hmsosPlanarMarkedChartUnsortHex] <;> omega

theorem hmsosPlanarMarkedChart_unsortSort (v : HexVertex) :
    hmsosPlanarMarkedChartUnsortHex (hmsosSortHex v) = v := by
  obtain ⟨p, b⟩ := v
  cases b <;> ext <;> simp [hmsosSortHex, hmsosPlanarMarkedChartUnsortHex] <;> omega

theorem hmsosPlanarMarkedChart_unsort_eq_twoRotations (v : HexVertex) :
    hmsosPlanarMarkedChartUnsortHex v = sortingRotateHex (sortingRotateHex v) := by
  obtain ⟨p, b⟩ := v
  cases b <;> ext <;> simp [hmsosPlanarMarkedChartUnsortHex, sortingRotateHex] <;> omega

theorem hmsosPlanarMarkedChart_quotientWalk_lift
    {n Θ₁ Θ₂ : ℕ+} {a b : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : (honeycombTorus n Θ₁ Θ₂).Walk a b) (v : HexVertex)
    (hv : quotientHex (diagonalLattice n Θ₁ Θ₂) v = a) :
    ∃ w : HexVertex, ∃ q : honeycomb.Walk v w,
      quotientHex (diagonalLattice n Θ₁ Θ₂) w = b ∧ q.length = p.length := by
  induction p generalizing v with
  | nil =>
    exact ⟨v, .nil, hv, rfl⟩
  | @cons a b c hab p ih =>
    obtain ⟨i, rfl⟩ := hab
    have hnext : quotientHex (diagonalLattice n Θ₁ Θ₂)
        (lozengeNeighbor v i) = quotientNeighbor (diagonalLattice n Θ₁ Θ₂) a i := by
      rw [← quotientNeighbor_mk, hv]
    obtain ⟨w, q, hw, hlen⟩ := ih (lozengeNeighbor v i) hnext
    refine ⟨w, .cons (honeycomb_adj_lozengeNeighbor v i) q, hw, ?_⟩
    · change q.length + 1 = p.length + 1
      rw [hlen]

/-- On an embedded graph ball, the projection is an isometry from its planar lift to the
quotient ball. This is the pointwise graph-distance clause. -/
theorem hmsosPlanarTriangleProjection_ball_iff_of_injOn
    {n Θ₁ Θ₂ : ℕ+} (o v : HexVertex) (r R : ℕ)
    (hr : r ≤ R)
    (hV : Set.InjOn (hmsosPlanarTriangleProjection n Θ₁ Θ₂)
      (honeycomb.ball o (R : ℕ∞)))
    (hv : v ∈ honeycomb.ball o (R : ℕ∞)) :
    hmsosPlanarTriangleProjection n Θ₁ Θ₂ v ∈
        hmsosReferenceBall (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r ↔
      v ∈ honeycomb.ball o (r : ℕ∞) := by
  constructor
  · intro hquot
    change (honeycombTorus n Θ₁ Θ₂).edist
      (hmsosPlanarTriangleProjection n Θ₁ Θ₂ v)
      (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) < (r : ℕ∞) at hquot
    have hquotRev : (honeycombTorus n Θ₁ Θ₂).edist
        (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o)
        (hmsosPlanarTriangleProjection n Θ₁ Θ₂ v) < (r : ℕ∞) := by
      calc
        _ = (honeycombTorus n Θ₁ Θ₂).edist
            (hmsosPlanarTriangleProjection n Θ₁ Θ₂ v)
            (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) := by
              rw [SimpleGraph.edist_comm]
        _ < _ := hquot
    obtain ⟨p, hp⟩ := (honeycombTorus n Θ₁ Θ₂).exists_walk_of_edist_ne_top
      (ne_top_of_lt hquotRev)
    have hstart : quotientHex (diagonalLattice n Θ₁ Θ₂)
        (sortingRotateHex o) = hmsosPlanarTriangleProjection n Θ₁ Θ₂ o := rfl
    obtain ⟨w, q, hw, hlen⟩ := hmsosPlanarMarkedChart_quotientWalk_lift p
      (sortingRotateHex o) hstart
    let g : honeycomb →g honeycomb :=
      ⟨hmsosPlanarMarkedChartUnsortHex, fun h => by
        rw [hmsosPlanarMarkedChart_unsort_eq_twoRotations, hmsosPlanarMarkedChart_unsort_eq_twoRotations]
        exact sortingRotateHex_adj (sortingRotateHex_adj h)⟩
    let q' := q.map g
    have hmap : hmsosPlanarTriangleProjection n Θ₁ Θ₂
        (hmsosPlanarMarkedChartUnsortHex w) =
        hmsosPlanarTriangleProjection n Θ₁ Θ₂ v := by
      change quotientHex (diagonalLattice n Θ₁ Θ₂)
          (hmsosSortHex (hmsosPlanarMarkedChartUnsortHex w)) =
        quotientHex (diagonalLattice n Θ₁ Θ₂) (hmsosSortHex v)
      rw [hmsosPlanarMarkedChart_sortUnsort]
      exact hw
    have hlen' : q'.length = p.length := by
      simp [q', hlen]
    have hwBall : hmsosPlanarMarkedChartUnsortHex w ∈ honeycomb.ball o (r : ℕ∞) := by
      change honeycomb.edist (hmsosPlanarMarkedChartUnsortHex w) o < (r : ℕ∞)
      have hp' : (p.length : ℕ∞) = (honeycombTorus n Θ₁ Θ₂).edist
          (hmsosPlanarTriangleProjection n Θ₁ Θ₂ v)
          (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) := by
        calc
          _ = (honeycombTorus n Θ₁ Θ₂).edist
              (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o)
              (hmsosPlanarTriangleProjection n Θ₁ Θ₂ v) := hp
          _ = _ := by rw [SimpleGraph.edist_comm]
      have hshort : (q'.length : ℕ∞) < (r : ℕ∞) := by
        rw [hlen', hp']
        exact hquot
      have hle := q'.edist_le
      have hsortUnsort :
          hmsosPlanarMarkedChartUnsortHex (sortingRotateHex o) = o := by
        change hmsosPlanarMarkedChartUnsortHex (hmsosSortHex o) = o
        exact hmsosPlanarMarkedChart_unsortSort o
      change honeycomb.edist
          (hmsosPlanarMarkedChartUnsortHex (sortingRotateHex o))
          (hmsosPlanarMarkedChartUnsortHex w) ≤ q'.length at hle
      rw [hsortUnsort] at hle
      have hle' : honeycomb.edist (hmsosPlanarMarkedChartUnsortHex w) o ≤ q'.length := by
        rw [SimpleGraph.edist_comm]
        exact hle
      exact hle'.trans_lt hshort
    have hvBallR : hmsosPlanarMarkedChartUnsortHex w ∈ honeycomb.ball o (R : ℕ∞) :=
      honeycomb.ball_mono (by exact_mod_cast hr) hwBall
    have heq := hV hvBallR hv hmap
    simpa [heq] using hwBall
  · intro hplane
    change honeycomb.edist v o < (r : ℕ∞) at hplane
    obtain ⟨p, hp⟩ := honeycomb.exists_walk_of_edist_ne_top (ne_top_of_lt hplane)
    let g : honeycomb →g honeycombTorus n Θ₁ Θ₂ :=
      ⟨fun x => hmsosPlanarTriangleProjection n Θ₁ Θ₂ x, fun h =>
        (quotientHoneycomb_adj_iff (diagonalLattice n Θ₁ Θ₂) _ _).mpr
          ⟨sortingRotateHex _, sortingRotateHex _, rfl, rfl, sortingRotateHex_adj h⟩⟩
    change (honeycombTorus n Θ₁ Θ₂).edist
      (hmsosPlanarTriangleProjection n Θ₁ Θ₂ v)
      (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) < (r : ℕ∞)
    have hle : (honeycombTorus n Θ₁ Θ₂).edist
        (hmsosPlanarTriangleProjection n Θ₁ Θ₂ v)
        (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) ≤ p.length := by
      have h := (p.map g).edist_le
      change (honeycombTorus n Θ₁ Θ₂).edist
          (hmsosPlanarTriangleProjection n Θ₁ Θ₂ v)
          (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) ≤ (p.map g).length at h
      rw [SimpleGraph.Walk.length_map] at h
      exact h
    rw [hp] at hle
    exact hle.trans_lt hplane

/-- Isometry of the quotient map on any embedded chart containing the cutoff ball and the lifted
mark. A short quotient walk lifts from the chart center; injectivity identifies its endpoint with
the chosen chart representative (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPlanarTriangleProjection_ball_iff_of_chartInjOn
    {n Θ₁ Θ₂ : ℕ+} (o v : HexVertex) (r : ℕ) (C : Set HexVertex)
    (hball : honeycomb.ball o (r : ℕ∞) ⊆ C)
    (hV : Set.InjOn (hmsosPlanarTriangleProjection n Θ₁ Θ₂) C)
    (hv : v ∈ C) :
    hmsosPlanarTriangleProjection n Θ₁ Θ₂ v ∈
        hmsosReferenceBall (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r ↔
      v ∈ honeycomb.ball o (r : ℕ∞) := by
  constructor
  · intro hquot
    change (honeycombTorus n Θ₁ Θ₂).edist
      (hmsosPlanarTriangleProjection n Θ₁ Θ₂ v)
      (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) < (r : ℕ∞) at hquot
    have hquotRev : (honeycombTorus n Θ₁ Θ₂).edist
        (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o)
        (hmsosPlanarTriangleProjection n Θ₁ Θ₂ v) < (r : ℕ∞) := by
      calc
        _ = (honeycombTorus n Θ₁ Θ₂).edist
            (hmsosPlanarTriangleProjection n Θ₁ Θ₂ v)
            (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) := by
              rw [SimpleGraph.edist_comm]
        _ < _ := hquot
    obtain ⟨p, hp⟩ := (honeycombTorus n Θ₁ Θ₂).exists_walk_of_edist_ne_top
      (ne_top_of_lt hquotRev)
    have hstart : quotientHex (diagonalLattice n Θ₁ Θ₂)
        (sortingRotateHex o) = hmsosPlanarTriangleProjection n Θ₁ Θ₂ o := rfl
    obtain ⟨w, q, hw, hlen⟩ := hmsosPlanarMarkedChart_quotientWalk_lift p
      (sortingRotateHex o) hstart
    let g : honeycomb →g honeycomb :=
      ⟨hmsosPlanarMarkedChartUnsortHex, fun h => by
        rw [hmsosPlanarMarkedChart_unsort_eq_twoRotations,
          hmsosPlanarMarkedChart_unsort_eq_twoRotations]
        exact sortingRotateHex_adj (sortingRotateHex_adj h)⟩
    let q' := q.map g
    have hmap : hmsosPlanarTriangleProjection n Θ₁ Θ₂
        (hmsosPlanarMarkedChartUnsortHex w) =
        hmsosPlanarTriangleProjection n Θ₁ Θ₂ v := by
      change quotientHex (diagonalLattice n Θ₁ Θ₂)
          (hmsosSortHex (hmsosPlanarMarkedChartUnsortHex w)) =
        quotientHex (diagonalLattice n Θ₁ Θ₂) (hmsosSortHex v)
      rw [hmsosPlanarMarkedChart_sortUnsort]
      exact hw
    have hlen' : q'.length = p.length := by simp [q', hlen]
    have hvBall : hmsosPlanarMarkedChartUnsortHex w ∈ honeycomb.ball o (r : ℕ∞) := by
      change honeycomb.edist (hmsosPlanarMarkedChartUnsortHex w) o < (r : ℕ∞)
      have hp' : (p.length : ℕ∞) = (honeycombTorus n Θ₁ Θ₂).edist
          (hmsosPlanarTriangleProjection n Θ₁ Θ₂ v)
          (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) := by
        calc
          _ = (honeycombTorus n Θ₁ Θ₂).edist
              (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o)
              (hmsosPlanarTriangleProjection n Θ₁ Θ₂ v) := hp
          _ = _ := by rw [SimpleGraph.edist_comm]
      have hshort : (q'.length : ℕ∞) < (r : ℕ∞) := by
        rw [hlen', hp']
        exact hquot
      have hle := q'.edist_le
      have hsortUnsort :
          hmsosPlanarMarkedChartUnsortHex (sortingRotateHex o) = o := by
        change hmsosPlanarMarkedChartUnsortHex (hmsosSortHex o) = o
        exact hmsosPlanarMarkedChart_unsortSort o
      change honeycomb.edist
          (hmsosPlanarMarkedChartUnsortHex (sortingRotateHex o))
          (hmsosPlanarMarkedChartUnsortHex w) ≤ q'.length at hle
      rw [hsortUnsort] at hle
      have hle' : honeycomb.edist (hmsosPlanarMarkedChartUnsortHex w) o ≤ q'.length := by
        rw [SimpleGraph.edist_comm]
        exact hle
      exact hle'.trans_lt hshort
    have heq := hV (hball hvBall) hv hmap
    simpa [heq] using hvBall
  · intro hplane
    change honeycomb.edist v o < (r : ℕ∞) at hplane
    obtain ⟨p, hp⟩ := honeycomb.exists_walk_of_edist_ne_top (ne_top_of_lt hplane)
    let g : honeycomb →g honeycombTorus n Θ₁ Θ₂ :=
      ⟨fun x => hmsosPlanarTriangleProjection n Θ₁ Θ₂ x, fun h =>
        (quotientHoneycomb_adj_iff (diagonalLattice n Θ₁ Θ₂) _ _).mpr
          ⟨sortingRotateHex _, sortingRotateHex _, rfl, rfl, sortingRotateHex_adj h⟩⟩
    change (honeycombTorus n Θ₁ Θ₂).edist
      (hmsosPlanarTriangleProjection n Θ₁ Θ₂ v)
      (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) < (r : ℕ∞)
    have hle : (honeycombTorus n Θ₁ Θ₂).edist
        (hmsosPlanarTriangleProjection n Θ₁ Θ₂ v)
        (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) ≤ p.length := by
      have h := (p.map g).edist_le
      change (honeycombTorus n Θ₁ Θ₂).edist
          (hmsosPlanarTriangleProjection n Θ₁ Θ₂ v)
          (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) ≤ (p.map g).length at h
      rw [SimpleGraph.Walk.length_map] at h
      exact h
    rw [hp] at hle
    exact hle.trans_lt hplane

/-- The quotient fiber state of one periodic mark, transported to its connected chart lift. -/
noncomputable def hmsosPlanarChartMarkedDefectFiberState
    {n Θ₁ Θ₂ : ℕ+} (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (d : HmsosPeriodicMarkedDefect ψ)
    (hD : d.support ⊆ U.image
      (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) :
    HmsosConditionalLocalityPlanarFiberState ψ
      (chartSupportLift (periodicFootprintQuotient n Θ₁ Θ₂) U d.support) := by
  let E := chartSupportLift (periodicFootprintQuotient n Θ₁ Θ₂) U d.support
  have hEimage : E.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) =
      d.support := chartSupportLift_image
        (periodicFootprintQuotient n Θ₁ Θ₂) U d.support hD
  have hEimageSet :
      (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) '' (E : Set Square) =
        (d.support : Set (TransverseTorus n Θ₁ Θ₂)) := by
    rw [← Finset.coe_image]
    exact congrArg (fun T : Finset (TransverseTorus n Θ₁ Θ₂) =>
      (T : Set (TransverseTorus n Θ₁ Θ₂))) hEimage
  refine ⟨d.state.1, ?_⟩
  refine ⟨?_, d.coordinateMonotone⟩
  have hstateSupport : quotientFiberDefectSupport
      (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight d.state.1 =
      (d.support : Set (TransverseTorus n Θ₁ Θ₂)) := by
    change quotientFiberDefectSupport
        (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight d.state.1 = _
    exact d.state.2
  have hEimageSet' :
      (d.support : Set (TransverseTorus n Θ₁ Θ₂)) =
        (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) ''
          (E : Set Square) := by
    simpa only [periodicFootprintQuotient, TransverseQuotientSites] using
      hEimageSet.symm
  change quotientFiberDefectSupport (periodicFootprintQuotient n Θ₁ Θ₂)
      ψ.quotientHeight d.state.1 =
    (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) '' (E : Set Square)
  exact hstateSupport.trans hEimageSet'

/-- Lift one complete periodic marked defect through the common chart. Its finite full spin
change is transported with the support, not reconstructed from a cropped observation. -/
noncomputable def hmsosPlanarChartMarkedDefectMap
    {n Θ₁ Θ₂ : ℕ+} (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (d : HmsosPeriodicMarkedDefect ψ)
    (hD : d.support ⊆ U.image
      (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) :
    {m : HmsosPlanarDefectMark //
      m.1 ⊆ U ∧ HmsosPlanarMarkAdmissible
        (periodicSortingPlanarReference ψ) m} := by
  let E := chartSupportLift (periodicFootprintQuotient n Θ₁ Θ₂) U d.support
  have hEsub : E ⊆ U :=
    chartSupportLift_subset (periodicFootprintQuotient n Θ₁ Θ₂) U d.support
  have hEchart : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) E :=
    EmbeddedSupportChart.mono hU hEsub
  have hEimage : E.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) =
      d.support := chartSupportLift_image
        (periodicFootprintQuotient n Θ₁ Θ₂) U d.support hD
  have hEimageSet :
      (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) '' (E : Set Square) =
        (d.support : Set (TransverseTorus n Θ₁ Θ₂)) := by
    rw [← Finset.coe_image]
    exact congrArg (fun T : Finset (TransverseTorus n Θ₁ Θ₂) =>
      (T : Set (TransverseTorus n Θ₁ Θ₂))) hEimage
  have hconn : PeriodicSupportConnected d.support := by
    exact (TiltedIsing.Impl.RG.CanonicalPeriodicGas.periodicSupportConnected_iff_quotientGraph
      d.support).2 d.supportConnected.2
  have hEconn : PeriodicSupportConnected
      (E.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) := by
    simpa [hEimage] using hconn
  have hEplanar : IsPlanarDefectSupport E :=
    (periodicSupportConnected_image_iff E hEchart).mp hEconn
  let hstate := hmsosPlanarChartMarkedDefectFiberState ψ U hU d hD
  let mark := hmsosPlanarPeriodicFiberMarkEquiv ψ E hEchart hEplanar hstate
  refine ⟨mark.1, ?_⟩
  refine ⟨?_, mark.2.2⟩
  change mark.1.1 ⊆ U
  rw [mark.2.1]
  exact hEsub

 /-- The chart atom map preserves the full isolated activity. This is the per-mark energy bridge
needed before reindexing compatible finite families (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPlanarChartMarkedDefectMap_activity
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (d : HmsosPeriodicMarkedDefect ψ)
    (hD : d.support ⊆ U.image
      (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) :
    hmsosPeriodicMarkedDefectActivity ψ β d =
      ENNReal.ofReal (Real.exp (-β *
        (hmsosPlanarMarkExcess (periodicSortingPlanarReference ψ)
          (hmsosPlanarChartMarkedDefectMap ψ U hU d hD).1 : ℝ))) := by
  let E := chartSupportLift (periodicFootprintQuotient n Θ₁ Θ₂) U d.support
  have hEsub : E ⊆ U :=
    chartSupportLift_subset (periodicFootprintQuotient n Θ₁ Θ₂) U d.support
  have hEchart : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) E :=
    EmbeddedSupportChart.mono hU hEsub
  have hEimage : E.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) =
      d.support := chartSupportLift_image
        (periodicFootprintQuotient n Θ₁ Θ₂) U d.support hD
  have hEimageSet :
      (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) '' (E : Set Square) =
        (d.support : Set (TransverseTorus n Θ₁ Θ₂)) := by
    rw [← Finset.coe_image]
    exact congrArg (fun T : Finset (TransverseTorus n Θ₁ Θ₂) =>
      (T : Set (TransverseTorus n Θ₁ Θ₂))) hEimage
  have hconn : PeriodicSupportConnected d.support := by
    exact (TiltedIsing.Impl.RG.CanonicalPeriodicGas.periodicSupportConnected_iff_quotientGraph
      d.support).2 d.supportConnected.2
  have hEconn : PeriodicSupportConnected
      (E.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) := by
    simpa [hEimage] using hconn
  have hEplanar : IsPlanarDefectSupport E :=
    (periodicSupportConnected_image_iff E hEchart).mp hEconn
  let hstate := hmsosPlanarChartMarkedDefectFiberState ψ U hU d hD
  let mark := hmsosPlanarPeriodicFiberMarkEquiv ψ E hEchart hEplanar hstate
  have hmap : (hmsosPlanarChartMarkedDefectMap ψ U hU d hD).1 = mark.1 := by
    unfold hmsosPlanarChartMarkedDefectMap
    rfl
  have henergy := hmsosPlanarPeriodicFiberMarkEquiv_excess
    ψ E hEchart hEplanar hstate
  have henergyR : (quotientFiberExcess
      (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight hstate.val : ℝ) =
      (hmsosPlanarMarkExcess (periodicSortingPlanarReference ψ) mark.1 : ℝ) := by
    exact_mod_cast henergy
  have henergyR' : (quotientFiberExcess
      (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight d.state.1 : ℝ) =
      (hmsosPlanarMarkExcess (periodicSortingPlanarReference ψ) mark.1 : ℝ) := by
    have hstateval : hstate.val = d.state.1 := by
      simp [hstate, hmsosPlanarChartMarkedDefectFiberState]
    rw [hstateval] at henergyR
    exact henergyR
  change ENNReal.ofReal (Real.exp (-β *
      (quotientFiberExcess (periodicFootprintQuotient n Θ₁ Θ₂)
        ψ.quotientHeight d.state.1 : ℝ))) = _
  rw [henergyR', ← hmap]

/-- The chart mark records the exact quotient support: projecting its lifted support recovers
the original periodic support (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPlanarChartMarkedDefectMap_support_image
    {n Θ₁ Θ₂ : ℕ+} (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (d : HmsosPeriodicMarkedDefect ψ)
    (hD : d.support ⊆ U.image
      (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))):
    (hmsosPlanarChartMarkedDefectMap ψ U hU d hD).1.1.image
      (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) = d.support := by
  exact chartSupportLift_image (periodicFootprintQuotient n Θ₁ Θ₂) U d.support hD

/-- A common chart transports the complete periodic footprint of a marked defect to the
rotated planar stack footprint, including both triangle endpoints. The explicit chart on the
stack neighborhood is the geometric hypothesis used by the periodic/planar footprint
identity (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPlanarChartMarkedDefectMap_footprint_eq
    {n Θ₁ Θ₂ : ℕ+} (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (d : HmsosPeriodicMarkedDefect ψ)
    (hD : d.support ⊆ U.image
      (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)))
    (hN : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
      (footprintStackNeighborhood
        (hmsosPlanarChartMarkedDefectMap ψ U hU d hD).1.1)) :
    periodicFootprintPattern ψ d.support =
      (footprintStackPattern (periodicSortingPlanarReference ψ).spin
        (hmsosPlanarChartMarkedDefectMap ψ U hU d hD).1.1).image
        (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) := by
  let E := chartSupportLift (periodicFootprintQuotient n Θ₁ Θ₂) U d.support
  have hEimage : E.image (QuotientAddGroup.mk
      (s := transverseLattice n Θ₁ Θ₂)) = d.support :=
    chartSupportLift_image (periodicFootprintQuotient n Θ₁ Θ₂) U d.support hD
  have hsupport :
      (hmsosPlanarChartMarkedDefectMap ψ U hU d hD).1.1 = E := by
    unfold hmsosPlanarChartMarkedDefectMap
    rfl
  rw [← hEimage, hsupport]
  have hpattern := periodicFootprintPattern_eq_rotated_image ψ E hN
  apply Finset.ext
  intro t
  rw [hpattern]
  simp [periodicSortingPlanarReference]

theorem hmsosPlanarChart_projectedTile_endpoints
    {n Θ₁ Θ₂ : ℕ+} (e : HexVertex × HexVertex) (he : honeycomb.Adj e.1 e.2) :
    let t := projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)
    (t.1 = hmsosPlanarTriangleProjection n Θ₁ Θ₂ e.1 ∧
        quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 =
          hmsosPlanarTriangleProjection n Θ₁ Θ₂ e.2) ∨
      (t.1 = hmsosPlanarTriangleProjection n Θ₁ Θ₂ e.2 ∧
        quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 =
          hmsosPlanarTriangleProjection n Θ₁ Θ₂ e.1) := by
  dsimp only
  let v := sortingRotateHex e.1
  let w := sortingRotateHex e.2
  have hadj : honeycomb.Adj v w := by
    exact sortingRotateHex_adj he
  change
    (projectPeriodicTile n Θ₁ Θ₂ (v, w)).1 =
        quotientHex (diagonalLattice n Θ₁ Θ₂) v ∧
      quotientNeighbor (diagonalLattice n Θ₁ Θ₂)
        (projectPeriodicTile n Θ₁ Θ₂ (v, w)).1
        (projectPeriodicTile n Θ₁ Θ₂ (v, w)).2 =
          quotientHex (diagonalLattice n Θ₁ Θ₂) w ∨
    (projectPeriodicTile n Θ₁ Θ₂ (v, w)).1 =
        quotientHex (diagonalLattice n Θ₁ Θ₂) w ∧
      quotientNeighbor (diagonalLattice n Θ₁ Θ₂)
        (projectPeriodicTile n Θ₁ Θ₂ (v, w)).1
        (projectPeriodicTile n Θ₁ Θ₂ (v, w)).2 =
          quotientHex (diagonalLattice n Θ₁ Θ₂) v
  by_cases hv : v.2 = true
  · left
    constructor
    · simp [projectPeriodicTile, v, w, hv]
    · rw [show (projectPeriodicTile n Θ₁ Θ₂ (v, w)).1 =
          quotientHex (diagonalLattice n Θ₁ Θ₂) v by simp [projectPeriodicTile, hv]]
      change quotientNeighbor (diagonalLattice n Θ₁ Θ₂)
          (quotientHex (diagonalLattice n Θ₁ Θ₂) v) (edgeOrientation v w) = _
      rw [quotientNeighbor_mk, lozengeNeighbor_edgeOrientation hadj]
  · have hw : w.2 = true := by
      rcases he with h | h
      · exact False.elim (hv h.1)
      · exact h.1
    right
    constructor
    · simp [projectPeriodicTile, v, w, hv, hw]
    · rw [show (projectPeriodicTile n Θ₁ Θ₂ (v, w)).1 =
          quotientHex (diagonalLattice n Θ₁ Θ₂) w by simp [projectPeriodicTile, hv]]
      change quotientNeighbor (diagonalLattice n Θ₁ Θ₂)
          (quotientHex (diagonalLattice n Θ₁ Θ₂) w) (edgeOrientation v w) = _
      rw [edgeOrientation_symm hadj, quotientNeighbor_mk,
        lozengeNeighbor_edgeOrientation hadj.symm]

/-- A full marked defect has the same radius cutoff after chart transport. The periodic footprint
is first identified with the image of the complete planar footprint; the injective graph chart
then preserves each endpoint's ball membership (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPlanarChartMarkedDefectInsideBall_iff
    {n Θ₁ Θ₂ : ℕ+} (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (d : HmsosPeriodicMarkedDefect ψ)
    (hD : d.support ⊆ U.image
      (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)))
    (o : HexVertex) (r : ℕ) (C : Set HexVertex)
    (hball : honeycomb.ball o (r : ℕ∞) ⊆ C)
    (hV : Set.InjOn (hmsosPlanarTriangleProjection n Θ₁ Θ₂) C)
    (hN : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
      (footprintStackNeighborhood
        (hmsosPlanarChartMarkedDefectMap ψ U hU d hD).1.1))
    (hpatternC : ∀ e ∈ footprintStackPattern (periodicSortingPlanarReference ψ).spin
        (hmsosPlanarChartMarkedDefectMap ψ U hU d hD).1.1,
      e.1 ∈ C ∧ e.2 ∈ C) :
    hmsosPeriodicMarkedDefectInsideBall ψ
        (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r d ↔
      ∀ e ∈ footprintStackPattern (periodicSortingPlanarReference ψ).spin
          (hmsosPlanarChartMarkedDefectMap ψ U hU d hD).1.1,
        e.1 ∈ honeycomb.ball o (r : ℕ∞) ∧ e.2 ∈ honeycomb.ball o (r : ℕ∞) := by
  have hfoot := hmsosPlanarChartMarkedDefectMap_footprint_eq ψ U hU d hD hN
  change (∀ t ∈ periodicFootprintPattern ψ d.support,
      t.1 ∈ hmsosReferenceBall (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r ∧
        quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 ∈
          hmsosReferenceBall (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r) ↔ _
  rw [hfoot]
  constructor
  · intro hperiodic e he
    have hadj : honeycomb.Adj e.1 e.2 := by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
      exact plaquetteEdge_adj b.1 b.2
    have ht : projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e) ∈
        (footprintStackPattern (periodicSortingPlanarReference ψ).spin
          (hmsosPlanarChartMarkedDefectMap ψ U hU d hD).1.1).image
          (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) :=
      Finset.mem_image.mpr ⟨e, he, rfl⟩
    have htile := hperiodic _ ht
    rcases hmsosPlanarChart_projectedTile_endpoints e hadj with hpair | hpair
    · have hq₁ : hmsosPlanarTriangleProjection n Θ₁ Θ₂ e.1 ∈
          hmsosReferenceBall (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r := by
        rw [← hpair.1]
        exact htile.1
      have hq₂ : hmsosPlanarTriangleProjection n Θ₁ Θ₂ e.2 ∈
          hmsosReferenceBall (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r := by
        rw [← hpair.2]
        exact htile.2
      refine ⟨?_, ?_⟩
      · exact (hmsosPlanarTriangleProjection_ball_iff_of_chartInjOn o e.1 r C
          hball hV (hpatternC e he).1).mp hq₁
      · exact (hmsosPlanarTriangleProjection_ball_iff_of_chartInjOn o e.2 r C
          hball hV (hpatternC e he).2).mp hq₂
    · have hq₁ : hmsosPlanarTriangleProjection n Θ₁ Θ₂ e.1 ∈
          hmsosReferenceBall (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r := by
        rw [← hpair.2]
        exact htile.2
      have hq₂ : hmsosPlanarTriangleProjection n Θ₁ Θ₂ e.2 ∈
          hmsosReferenceBall (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r := by
        rw [← hpair.1]
        exact htile.1
      refine ⟨?_, ?_⟩
      · exact (hmsosPlanarTriangleProjection_ball_iff_of_chartInjOn o e.1 r C
          hball hV (hpatternC e he).1).mp hq₁
      · exact (hmsosPlanarTriangleProjection_ball_iff_of_chartInjOn o e.2 r C
          hball hV (hpatternC e he).2).mp hq₂
  · intro hplanar t ht
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
    have hadj : honeycomb.Adj e.1 e.2 := by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
      exact plaquetteEdge_adj b.1 b.2
    have hq₁ := (hmsosPlanarTriangleProjection_ball_iff_of_chartInjOn o e.1 r C
      hball hV ((hpatternC e he).1)).mpr (hplanar e he).1
    have hq₂ := (hmsosPlanarTriangleProjection_ball_iff_of_chartInjOn o e.2 r C
      hball hV ((hpatternC e he).2)).mpr (hplanar e he).2
    rcases hmsosPlanarChart_projectedTile_endpoints e hadj with hpair | hpair
    · exact ⟨by rw [hpair.1]; exact hq₁, by rw [hpair.2]; exact hq₂⟩
    · exact ⟨by rw [hpair.1]; exact hq₂, by rw [hpair.2]; exact hq₁⟩

/-- The chart map preserves the predicate that a complete marked footprint meets a finite
reference window. This is the observation part of the finite-coordinate reindexing: the window
vertices and both endpoints of every transported tile lie in the same injective graph chart
(§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPlanarChartMarkedDefect_meetsWindow_iff
    {n Θ₁ Θ₂ : ℕ+} (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (d : HmsosPeriodicMarkedDefect ψ)
    (hD : d.support ⊆ U.image
      (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)))
    (A : Finset HexVertex) (C : Set HexVertex)
    (hA : ∀ v ∈ A, v ∈ C)
    (hV : Set.InjOn (hmsosPlanarTriangleProjection n Θ₁ Θ₂) C)
    (hN : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
      (footprintStackNeighborhood
        (hmsosPlanarChartMarkedDefectMap ψ U hU d hD).1.1))
    (hpatternC : ∀ e ∈ footprintStackPattern (periodicSortingPlanarReference ψ).spin
        (hmsosPlanarChartMarkedDefectMap ψ U hU d hD).1.1,
      e.1 ∈ C ∧ e.2 ∈ C) :
    (∃ t ∈ periodicFootprintPattern ψ d.support,
      t.1 ∈ A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂) ∨
        quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 ∈
          A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) ↔
    (∃ e ∈ footprintStackPattern (periodicSortingPlanarReference ψ).spin
        (hmsosPlanarChartMarkedDefectMap ψ U hU d hD).1.1,
      e.1 ∈ A ∨ e.2 ∈ A) := by
  let π := hmsosPlanarTriangleProjection n Θ₁ Θ₂
  have hfoot := hmsosPlanarChartMarkedDefectMap_footprint_eq ψ U hU d hD hN
  constructor
  · rintro ⟨t, ht, hhit⟩
    rw [hfoot] at ht
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
    have hadj : honeycomb.Adj e.1 e.2 := by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
      exact plaquetteEdge_adj b.1 b.2
    rcases hmsosPlanarChart_projectedTile_endpoints e hadj with hp | hp
    · rcases hhit with hfirst | hsecond
      · obtain ⟨v, hv, hvπ⟩ := Finset.mem_image.mp hfirst
        have hvEq : v = e.1 := hV (hA v hv) (hpatternC e he).1 (by simpa [π] using hvπ.trans hp.1)
        exact ⟨e, he, Or.inl (hvEq.symm ▸ hv)⟩
      · obtain ⟨v, hv, hvπ⟩ := Finset.mem_image.mp hsecond
        have hvEq : v = e.2 := hV (hA v hv) (hpatternC e he).2 (by simpa [π] using hvπ.trans hp.2)
        exact ⟨e, he, Or.inr (hvEq.symm ▸ hv)⟩
    · rcases hhit with hfirst | hsecond
      · obtain ⟨v, hv, hvπ⟩ := Finset.mem_image.mp hfirst
        have hvEq : v = e.2 := hV (hA v hv) (hpatternC e he).2 (by simpa [π] using hvπ.trans hp.1)
        exact ⟨e, he, Or.inr (hvEq.symm ▸ hv)⟩
      · obtain ⟨v, hv, hvπ⟩ := Finset.mem_image.mp hsecond
        have hvEq : v = e.1 := hV (hA v hv) (hpatternC e he).1 (by simpa [π] using hvπ.trans hp.2)
        exact ⟨e, he, Or.inl (hvEq.symm ▸ hv)⟩
  · rintro ⟨e, he, hhit⟩
    have hadj : honeycomb.Adj e.1 e.2 := by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
      exact plaquetteEdge_adj b.1 b.2
    have htmem : projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e) ∈
        periodicFootprintPattern ψ d.support := by
      rw [hfoot]
      exact Finset.mem_image.mpr ⟨e, he, rfl⟩
    refine ⟨projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e), htmem, ?_⟩
    rcases hmsosPlanarChart_projectedTile_endpoints e hadj with hp | hp
    · rcases hhit with hfirst | hsecond
      · exact Or.inl (Finset.mem_image.mpr ⟨e.1, hfirst, hp.1.symm⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨e.2, hsecond, hp.2.symm⟩)
    · rcases hhit with hfirst | hsecond
      · exact Or.inr (Finset.mem_image.mpr ⟨e.1, hfirst, hp.2.symm⟩)
      · exact Or.inl (Finset.mem_image.mpr ⟨e.2, hsecond, hp.1.symm⟩)

/-- Invert one marked atom by lifting its support in the common chart and applying the inverse
fixed-support fiber/mark equivalence (§6.3.1 [`sec:hmsos-reconstruction`]). -/
noncomputable def hmsosPlanarChartMarkedDefectMapInverse
    {n Θ₁ Θ₂ : ℕ+} (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (m : {m : HmsosPlanarDefectMark // m.1 ⊆ U ∧
      HmsosPlanarMarkAdmissible (periodicSortingPlanarReference ψ) m}) :
    {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
      U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))} := by
  classical
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let φ := periodicSortingPlanarReference ψ
  let S := m.1.1
  let D : Finset (TransverseQuotientSites Q) :=
    S.image (QuotientAddGroup.mk (s := Q.periods))
  have hS : EmbeddedSupportChart Q S := EmbeddedSupportChart.mono hU m.2.1
  let E := chartSupportLift Q U D
  have hEsub : E ⊆ U := chartSupportLift_subset Q U D
  have hEchart : EmbeddedSupportChart Q E := EmbeddedSupportChart.mono hU hEsub
  have hD : D ⊆ U.image (QuotientAddGroup.mk (s := Q.periods)) :=
    Finset.image_subset_image m.2.1
  have hEimage : E.image (QuotientAddGroup.mk (s := Q.periods)) = D :=
    chartSupportLift_image Q U D hD
  have hEeqS : E = S :=
    chartSupportLift_image_inverse Q U hU.injOn_support S m.2.1
  have hplanar : IsPlanarDefectSupport E := by
    have hconn : PeriodicSupportConnected D := by
      exact (periodicSupportConnected_image_iff S hS).2 ⟨m.2.2.1, m.2.2.2.1⟩
    have hEconn : PeriodicSupportConnected
        (E.image (QuotientAddGroup.mk (s := Q.periods))) := by
      exact hEimage ▸ hconn
    exact (periodicSupportConnected_image_iff E hEchart).mp hEconn
  have hadmE : HmsosPlanarMarkAdmissible φ ⟨E, m.1.2⟩ := by
    simpa [hEeqS] using m.2.2
  let hm : HmsosPlanarMarksOnSupport φ E := ⟨⟨E, m.1.2⟩, rfl, hadmE⟩
  let e := hmsosPlanarPeriodicFiberMarkEquiv ψ E hEchart hplanar
  let s := e.symm hm
  have hconn : PeriodicSupportConnected D :=
    by
      have hconnE : PeriodicSupportConnected
          (E.image (QuotientAddGroup.mk (s := Q.periods))) :=
        (periodicSupportConnected_image_iff E hEchart).2 hplanar
      exact hEimage ▸ hconnE
  have hconnQ : IsQuotientConnectedSupport Q D := by
    refine ⟨hconn.1, ?_⟩
    exact (TiltedIsing.Impl.RG.CanonicalPeriodicGas.periodicSupportConnected_iff_quotientGraph D).1
      hconn
  have hDset : (D : Set (TransverseQuotientSites Q)) =
      (QuotientAddGroup.mk (s := Q.periods)) '' (E : Set Square) := by
    rw [← hEimage]
    exact Finset.coe_image
  have hsupp : quotientFiberDefectSupport Q ψ.quotientHeight s.1 = (D : Set _) :=
    s.2.1.trans hDset.symm
  let d : HmsosPeriodicMarkedDefect ψ :=
    ⟨D, ⟨s.1, hsupp⟩, hconnQ, s.2.2⟩
  refine ⟨d, ?_⟩
  exact Finset.image_subset_image m.2.1

/-- Every admissible planar full mark supported in the common chart comes from one periodic
marked atom. This is the inverse direction of the finite chart map, retaining the whole spin
change (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPlanarChartMarkedDefectMap_surjective
    {n Θ₁ Θ₂ : ℕ+} (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (m : {m : HmsosPlanarDefectMark // m.1 ⊆ U ∧
      HmsosPlanarMarkAdmissible (periodicSortingPlanarReference ψ) m}) :
    ∃ d : HmsosPeriodicMarkedDefect ψ,
      ∃ hD : d.support ⊆ U.image
        (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)),
        hmsosPlanarChartMarkedDefectMap ψ U hU d hD = m := by
  classical
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let φ := periodicSortingPlanarReference ψ
  let S := m.1.1
  let D : Finset (TransverseQuotientSites Q) :=
    S.image (QuotientAddGroup.mk (s := Q.periods))
  let E := chartSupportLift Q U D
  have hEsub : E ⊆ U := chartSupportLift_subset Q U D
  have hEchart : EmbeddedSupportChart Q E := EmbeddedSupportChart.mono hU hEsub
  have hD : D ⊆ U.image (QuotientAddGroup.mk (s := Q.periods)) :=
    Finset.image_subset_image m.2.1
  have hEimage : E.image (QuotientAddGroup.mk (s := Q.periods)) = D :=
    chartSupportLift_image Q U D hD
  have hEeqS : E = S :=
    chartSupportLift_image_inverse Q U hU.injOn_support S m.2.1
  have hplanar : IsPlanarDefectSupport E := by
    rw [hEeqS]
    exact ⟨m.2.2.1, m.2.2.2.1⟩
  have hadmE : HmsosPlanarMarkAdmissible φ ⟨E, m.1.2⟩ := by
    simpa [hEeqS] using m.2.2
  let hm : HmsosPlanarMarksOnSupport φ E := ⟨⟨E, m.1.2⟩, rfl, hadmE⟩
  let e := hmsosPlanarPeriodicFiberMarkEquiv ψ E hEchart hplanar
  let s := e.symm hm
  have hEimageSet :
      (QuotientAddGroup.mk (s := Q.periods)) '' (E : Set Square) =
        (D : Set (TransverseQuotientSites Q)) := by
    rw [← Finset.coe_image, hEimage]
  have hsupp : quotientFiberDefectSupport Q ψ.quotientHeight s.1 =
      (D : Set (TransverseQuotientSites Q)) := s.2.1.trans hEimageSet
  have hconn : PeriodicSupportConnected D := by
    rw [← hEimage]
    exact (periodicSupportConnected_image_iff E hEchart).2 hplanar
  have hconnQ : IsQuotientConnectedSupport Q D := by
    refine ⟨hconn.1, ?_⟩
    exact (TiltedIsing.Impl.RG.CanonicalPeriodicGas.periodicSupportConnected_iff_quotientGraph D).1
      hconn
  let d : HmsosPeriodicMarkedDefect ψ :=
    ⟨D, ⟨s.1, hsupp⟩, hconnQ, s.2.2⟩
  have hdU : d.support ⊆ U.image (QuotientAddGroup.mk (s := Q.periods)) :=
    Finset.image_subset_image m.2.1
  have hstate : hmsosPlanarChartMarkedDefectFiberState ψ U hU d hdU = s := by
    apply Subtype.ext
    rfl
  refine ⟨d, hdU, ?_⟩
  · apply Subtype.ext
    unfold hmsosPlanarChartMarkedDefectMap
    change (e (hmsosPlanarChartMarkedDefectFiberState ψ U hU d
      hdU)).1 = m.1
    rw [hstate]
    rw [Equiv.apply_symm_apply]
    change hm.1 = m.1
    rw [show hm.1 = (E, m.1.2) by rfl]
    simpa [S] using congrArg (fun X : Finset Square => (X, m.1.2)) hEeqS

/-- Injectivity of the per-mark chart map: the support projects back to the original quotient
support, and the fixed-support fiber/mark equivalence retains the entire spin change
(§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPlanarChartMarkedDefectMap_injective
    {n Θ₁ Θ₂ : ℕ+} (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (d₁ d₂ : HmsosPeriodicMarkedDefect ψ)
    (hD₁ : d₁.support ⊆ U.image
      (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)))
    (hD₂ : d₂.support ⊆ U.image
      (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)))
    (hmap : hmsosPlanarChartMarkedDefectMap ψ U hU d₁ hD₁ =
      hmsosPlanarChartMarkedDefectMap ψ U hU d₂ hD₂) : d₁ = d₂ := by
  classical
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  have hmark :
      (hmsosPlanarChartMarkedDefectMap ψ U hU d₁ hD₁).1 =
        (hmsosPlanarChartMarkedDefectMap ψ U hU d₂ hD₂).1 :=
    congrArg Subtype.val hmap
  have hmarkSupport :
      (hmsosPlanarChartMarkedDefectMap ψ U hU d₁ hD₁).1.1 =
        (hmsosPlanarChartMarkedDefectMap ψ U hU d₂ hD₂).1.1 :=
    congrArg (fun m : HmsosPlanarDefectMark => m.1) hmark
  have hsupport : d₁.support = d₂.support := by
    calc
      d₁.support =
          (hmsosPlanarChartMarkedDefectMap ψ U hU d₁ hD₁).1.1.image
            (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) :=
        (hmsosPlanarChartMarkedDefectMap_support_image ψ U hU d₁ hD₁).symm
      _ = (hmsosPlanarChartMarkedDefectMap ψ U hU d₂ hD₂).1.1.image
            (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) :=
        congrArg (fun S : Finset Square => S.image
          (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) hmarkSupport
      _ = d₂.support :=
        hmsosPlanarChartMarkedDefectMap_support_image ψ U hU d₂ hD₂
  cases d₁ with
  | mk D₁ s₁ hc₁ hm₁ =>
    cases d₂ with
    | mk D₂ s₂ hc₂ hm₂ =>
      change D₁ = D₂ at hsupport
      subst D₂
      let E := chartSupportLift Q U D₁
      have hEsub : E ⊆ U := chartSupportLift_subset Q U D₁
      have hEchart : EmbeddedSupportChart Q E := EmbeddedSupportChart.mono hU hEsub
      have hEimage : E.image (QuotientAddGroup.mk (s := Q.periods)) = D₁ :=
        chartSupportLift_image Q U D₁ hD₁
      have hconn : PeriodicSupportConnected D₁ := by
        exact (TiltedIsing.Impl.RG.CanonicalPeriodicGas.periodicSupportConnected_iff_quotientGraph
          D₁).2 hc₁.2
      have hEconn : PeriodicSupportConnected
          (E.image (QuotientAddGroup.mk (s := Q.periods))) := by
        exact hEimage ▸ hconn
      have hEplanar : IsPlanarDefectSupport E :=
        (periodicSupportConnected_image_iff E hEchart).mp hEconn
      let e := hmsosPlanarPeriodicFiberMarkEquiv ψ E hEchart hEplanar
      let q₁ := hmsosPlanarChartMarkedDefectFiberState ψ U hU
        ⟨D₁, s₁, hc₁, hm₁⟩ hD₁
      let q₂ := hmsosPlanarChartMarkedDefectFiberState ψ U hU
        ⟨D₁, s₂, hc₂, hm₂⟩ hD₂
      have heq : e q₁ = e q₂ := by
        apply Subtype.ext
        simpa [e, q₁, q₂, E, hmsosPlanarChartMarkedDefectMap,
          hmsosPlanarChartMarkedDefectFiberState] using hmark
      have hq : q₁ = q₂ := e.injective heq
      have hs : s₁.1 = s₂.1 := by
        have hstate : q₁.1 = q₂.1 :=
          congrArg (fun q : HmsosConditionalLocalityPlanarFiberState ψ E => q.1) hq
        simpa [q₁, q₂, hmsosPlanarChartMarkedDefectFiberState] using hstate
      have hs' : s₁ = s₂ := by
        apply Subtype.ext
        exact hs
      subst s₂
      have hc : hc₁ = hc₂ := Subsingleton.elim _ _
      have hm : hm₁ = hm₂ := Subsingleton.elim _ _
      subst hc₂
      subst hm₂
      rfl

/-- The common-chart atom map is a bijection between periodic marked defects whose supports lie
in the chart and admissible full planar marks supported there. The map retains the full spin
change in both directions (§6.3.1 [`sec:hmsos-reconstruction`]). -/
noncomputable def hmsosPlanarChartMarkedDefectEquiv
    {n Θ₁ Θ₂ : ℕ+} (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U) :
    {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
      U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))} ≃
    {m : HmsosPlanarDefectMark // m.1 ⊆ U ∧
      HmsosPlanarMarkAdmissible (periodicSortingPlanarReference ψ) m} := by
  classical
  let f := fun d : {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
      U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))} =>
    hmsosPlanarChartMarkedDefectMap ψ U hU d.1 d.2
  have hf : Function.Bijective f := by
    constructor
    · intro d₁ d₂ h
      apply Subtype.ext
      apply hmsosPlanarChartMarkedDefectMap_injective ψ U hU d₁.1 d₂.1 d₁.2 d₂.2
      simpa [f] using h
    · intro m
      obtain ⟨d, hD, hmap⟩ :=
        hmsosPlanarChartMarkedDefectMap_surjective ψ U hU m
      exact ⟨⟨d, hD⟩, hmap⟩
  exact Equiv.ofBijective f hf

/-- Marked-atom incompatibility is transported exactly by the common chart. This is the pairwise
condition needed when the atom equivalence is extended to finite families
(§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPlanarChartMarkedDefectsCompatible_iff
    {n Θ₁ Θ₂ : ℕ+} (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (d e : {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
      U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))}) :
    hmsosPeriodicMarkedDefectsCompatible d.1 e.1 ↔
      ¬ footprintIncompatible
        (hmsosPlanarChartMarkedDefectEquiv ψ U hU d).1.1
        (hmsosPlanarChartMarkedDefectEquiv ψ U hU e).1.1 := by
  classical
  let md := hmsosPlanarChartMarkedDefectEquiv ψ U hU d
  let me := hmsosPlanarChartMarkedDefectEquiv ψ U hU e
  have hdimg : md.1.1.image
      (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) = d.1.support := by
    exact hmsosPlanarChartMarkedDefectMap_support_image ψ U hU d.1 d.2
  have heimg : me.1.1.image
      (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) = e.1.support := by
    exact hmsosPlanarChartMarkedDefectMap_support_image ψ U hU e.1 e.2
  have hsep := hU.separated_iff md.1.1 me.1.1 md.2.1 me.2.1
  change (∀ v ∈ d.1.support, ∀ w ∈ e.1.support,
      ¬ quotientSqStarAdj (periodicFootprintQuotient n Θ₁ Θ₂) v w) ↔
    ¬ footprintIncompatible md.1.1 me.1.1
  constructor
  · intro h
    have hq : ∀ x ∈ md.1.1, ∀ y ∈ me.1.1,
        ¬ quotientSqStarAdj (periodicFootprintQuotient n Θ₁ Θ₂)
          (QuotientAddGroup.mk x) (QuotientAddGroup.mk y) := by
      intro x hx y hy hxy
      exact h (QuotientAddGroup.mk x)
        (by rw [← hdimg]; exact Finset.mem_image_of_mem _ hx)
        (QuotientAddGroup.mk y)
        (by rw [← heimg]; exact Finset.mem_image_of_mem _ hy) hxy
    simp only [footprintIncompatible, not_exists, not_and]
    exact hsep.mp hq
  · intro h
    have hplanar : ∀ x ∈ md.1.1, ∀ y ∈ me.1.1, ¬ (x = y ∨ SqStarAdj x y) := by
      intro x hx y hy hadj
      apply h
      exact ⟨x, hx, y, hy, hadj⟩
    have hquot := hsep.mpr hplanar
    intro v hv w hw hvw
    obtain ⟨x, hx, hxm⟩ := Finset.mem_image.mp (hdimg.symm ▸ hv)
    obtain ⟨y, hy, hym⟩ := Finset.mem_image.mp (heimg.symm ▸ hw)
    subst v
    subst w
    exact hquot x hx y hy hvw

/-- Families of chart-contained marked atoms reindex bijectively. The compatibility relation,
and hence the whole admissible-family predicate, is preserved by the atom map. -/
noncomputable def hmsosPlanarChartMarkedFamilyEquiv
    {n Θ₁ Θ₂ : ℕ+} (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U) :
    {F : Finset {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
        U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))} //
      (F : Set {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
        U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))}).Pairwise
        (fun d e : {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
          U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))} =>
          hmsosPeriodicMarkedDefectsCompatible d.1 e.1)} ≃
    {F : Finset {m : HmsosPlanarDefectMark // m.1 ⊆ U ∧
        HmsosPlanarMarkAdmissible (periodicSortingPlanarReference ψ) m} //
      (F : Set {m : HmsosPlanarDefectMark // m.1 ⊆ U ∧
        HmsosPlanarMarkAdmissible (periodicSortingPlanarReference ψ) m}).Pairwise
        (fun d e : {m : HmsosPlanarDefectMark // m.1 ⊆ U ∧
          HmsosPlanarMarkAdmissible (periodicSortingPlanarReference ψ) m} =>
          ¬ footprintIncompatible d.1.1 e.1.1)} := by
  classical
  let a := hmsosPlanarChartMarkedDefectEquiv ψ U hU
  let E := Equiv.finsetCongr a
  let R := fun x y : {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
      U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))} =>
    hmsosPeriodicMarkedDefectsCompatible x.1 y.1
  let T := fun x y : {m : HmsosPlanarDefectMark // m.1 ⊆ U ∧
      HmsosPlanarMarkAdmissible (periodicSortingPlanarReference ψ) m} =>
    ¬ footprintIncompatible x.1.1 y.1.1
  have hpair (F : Finset {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
      U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))}) :
      (F : Set _).Pairwise R ↔ (E F : Set _).Pairwise T := by
    constructor
    · intro h x hx y hy hxy
      change x ∈ F.map a.toEmbedding at hx
      change y ∈ F.map a.toEmbedding at hy
      obtain ⟨x₀, hx₀, hxeq⟩ := Finset.mem_map.mp hx
      obtain ⟨y₀, hy₀, hyeq⟩ := Finset.mem_map.mp hy
      have hne : x₀ ≠ y₀ := by
        intro heq
        apply hxy
        calc
          x = a x₀ := hxeq.symm
          _ = a y₀ := congrArg a heq
          _ = y := hyeq
      have hcompat := (hmsosPlanarChartMarkedDefectsCompatible_iff ψ U hU x₀ y₀).mp
        (@h x₀ hx₀ y₀ hy₀ hne)
      rw [← hxeq, ← hyeq]
      exact hcompat
    · intro h x hx y hy hxy
      have hxy' : a x ≠ a y := by
        intro he
        apply hxy
        exact a.injective he
      have hxmap : a x ∈ E F := by
        change a x ∈ F.map a.toEmbedding
        exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
      have hymap : a y ∈ E F := by
        change a y ∈ F.map a.toEmbedding
        exact Finset.mem_map.mpr ⟨y, hy, rfl⟩
      have hcompat := @h (a x) hxmap (a y) hymap hxy'
      exact (hmsosPlanarChartMarkedDefectsCompatible_iff ψ U hU x y).mpr hcompat
  let f :
      {F : Finset {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
          U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))} //
        (F : Set _).Pairwise R} →
      {F : Finset {m : HmsosPlanarDefectMark // m.1 ⊆ U ∧
          HmsosPlanarMarkAdmissible (periodicSortingPlanarReference ψ) m} //
        (F : Set _).Pairwise T} := fun F => ⟨E F.1, (hpair F.1).mp F.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro F G h
      apply Subtype.ext
      exact E.injective (congrArg Subtype.val h)
    · intro G
      refine ⟨⟨E.symm G.1, ?_⟩, ?_⟩
      · exact (hpair (E.symm G.1)).mpr (by simpa using G.2)
      · apply Subtype.ext
        exact E.apply_symm_apply G.1
  exact Equiv.ofBijective f hf

/-- The planar observation filter can be stated either by selecting a window vertex or by asking
whether one endpoint of a footprint edge lies in the window. -/
theorem hmsosPlanarPatternWindowObservation_iff (A : Finset HexVertex)
    (P : Finset (HexVertex × HexVertex)) :
    (∃ v ∈ A, ∃ e ∈ P, v = e.1 ∨ v = e.2) ↔
      ∃ e ∈ P, e.1 ∈ A ∨ e.2 ∈ A := by
  constructor
  · rintro ⟨v, hv, e, he, hvEq⟩
    refine ⟨e, he, ?_⟩
    rcases hvEq with hvEq | hvEq
    · exact Or.inl (hvEq.symm ▸ hv)
    · exact Or.inr (hvEq.symm ▸ hv)
  · rintro ⟨e, he, hv⟩
    rcases hv with h₁ | h₂
    · exact ⟨e.1, h₁, e, he, Or.inl rfl⟩
    · exact ⟨e.2, h₂, e, he, Or.inr rfl⟩

/-- Filtering a chart family by whether its complete footprint meets `A` commutes with the
marked-family chart bijection. This identifies the observed finite list before taking its common
height-shift quotient (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPlanarChartMarkedFamilyWindowFilter_map_eq
    {n Θ₁ Θ₂ : ℕ+} (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (A : Finset HexVertex) (C : Set HexVertex)
    (hA : ∀ v ∈ A, v ∈ C)
    (hV : Set.InjOn (hmsosPlanarTriangleProjection n Θ₁ Θ₂) C)
    (hN : ∀ d : {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
        U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))},
      EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
        (footprintStackNeighborhood
          (hmsosPlanarChartMarkedDefectEquiv ψ U hU d).1.1))
    (hpatternC : ∀ d : {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
        U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))},
      ∀ e ∈ footprintStackPattern (periodicSortingPlanarReference ψ).spin
        (hmsosPlanarChartMarkedDefectEquiv ψ U hU d).1.1,
        e.1 ∈ C ∧ e.2 ∈ C)
    (F : {F : Finset {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
        U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))} //
      (F : Set {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
        U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))}).Pairwise
        (fun d e : {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
          U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))} =>
          hmsosPeriodicMarkedDefectsCompatible d.1 e.1)}) :
    (F.1.filter fun d => hmsosPeriodicMarkedDefectTouchesWindow ψ
      (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) d.1).map
        (hmsosPlanarChartMarkedDefectEquiv ψ U hU).toEmbedding =
      (hmsosPlanarChartMarkedFamilyEquiv ψ U hU F).1.filter fun m =>
        ∃ v ∈ A, ∃ e ∈ footprintStackPattern (periodicSortingPlanarReference ψ).spin
          m.1.1, v = e.1 ∨ v = e.2 := by
  classical
  let a := hmsosPlanarChartMarkedDefectEquiv ψ U hU
  let e := hmsosPlanarChartMarkedFamilyEquiv ψ U hU
  have he : (e F).1 = F.1.map a.toEmbedding := rfl
  apply Finset.ext
  intro m
  constructor
  · intro hm
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hm
    have hfilter := Finset.mem_filter.mp hd
    have hwindow := hmsosPlanarChartMarkedDefect_meetsWindow_iff ψ U hU
      d.1 d.2 A C hA hV (hN d) (hpatternC d)
    have hsel := hwindow.mp hfilter.2
    have hobs := hmsosPlanarPatternWindowObservation_iff A
      (footprintStackPattern (periodicSortingPlanarReference ψ).spin
        (hmsosPlanarChartMarkedDefectEquiv ψ U hU d).1.1)
    apply Finset.mem_filter.mpr
    refine ⟨?_, hobs.mpr hsel⟩
    rw [he]
    exact Finset.mem_map.mpr ⟨d, hfilter.1, rfl⟩
  · intro hm
    obtain ⟨hmF, hsel⟩ := Finset.mem_filter.mp hm
    rw [he] at hmF
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hmF
    have hwindow := hmsosPlanarChartMarkedDefect_meetsWindow_iff ψ U hU
      d.1 d.2 A C hA hV (hN d) (hpatternC d)
    have hobs := hmsosPlanarPatternWindowObservation_iff A
      (footprintStackPattern (periodicSortingPlanarReference ψ).spin
        (hmsosPlanarChartMarkedDefectEquiv ψ U hU d).1.1)
    have hsel' := hwindow.mpr (hobs.mp hsel)
    exact Finset.mem_map.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, hsel'⟩, rfl⟩

/-- The product activity of every compatible finite marked family is preserved by the family
equivalence. The per-atom equality is the physical-bond identity proved above
(§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPlanarChartMarkedFamilyWeight_eq
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (F : {F : Finset {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
        U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))} //
      (F : Set {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
        U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))}).Pairwise
        (fun d e : {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
          U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))} =>
          hmsosPeriodicMarkedDefectsCompatible d.1 e.1)}) :
    (∏ d ∈ F.1, hmsosPeriodicMarkedDefectActivity ψ β d.1) =
      ∏ m ∈ (hmsosPlanarChartMarkedFamilyEquiv ψ U hU F).1,
        ENNReal.ofReal (Real.exp (-β * (hmsosPlanarMarkExcess
          (periodicSortingPlanarReference ψ) m.1 : ℝ))) := by
  classical
  let a := hmsosPlanarChartMarkedDefectEquiv ψ U hU
  let eF := Equiv.finsetCongr a
  change (∏ d ∈ F.1, hmsosPeriodicMarkedDefectActivity ψ β d.1) =
    ∏ m ∈ eF F.1,
      ENNReal.ofReal (Real.exp (-β * (hmsosPlanarMarkExcess
        (periodicSortingPlanarReference ψ) m.1 : ℝ)))
  rw [Equiv.finsetCongr_apply, ← Finset.prod_comp_equiv a]
  apply Finset.prod_congr rfl
  intro d hd
  exact hmsosPlanarChartMarkedDefectMap_activity β ψ U hU d.1 d.2

/-- The common-chart bijection preserves the full marked-family normalizer. This is the
partition-function part of the finite-coordinate kernel reindexing: each product weight is
transported by `hmsosPlanarChartMarkedFamilyWeight_eq`, and `Equiv.tsum_eq` reindexes the sum.
(§6.3.1 [`sec:hmsos-reconstruction`].) -/
theorem hmsosPlanarChartMarkedFamilyNormalizer_eq
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U) :
    (∑' F : {F : Finset {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
        U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))} //
      (F : Set {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
        U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))}).Pairwise
        (fun d e : {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
          U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))} =>
          hmsosPeriodicMarkedDefectsCompatible d.1 e.1)},
      ∏ d ∈ F.1, hmsosPeriodicMarkedDefectActivity ψ β d.1) =
    ∑' F : {F : Finset {m : HmsosPlanarDefectMark // m.1 ⊆ U ∧
        HmsosPlanarMarkAdmissible (periodicSortingPlanarReference ψ) m} //
      (F : Set {m : HmsosPlanarDefectMark // m.1 ⊆ U ∧
        HmsosPlanarMarkAdmissible (periodicSortingPlanarReference ψ) m}).Pairwise
        (fun d e : {m : HmsosPlanarDefectMark // m.1 ⊆ U ∧
          HmsosPlanarMarkAdmissible (periodicSortingPlanarReference ψ) m} =>
          ¬ footprintIncompatible d.1.1 e.1.1)},
      ∏ d ∈ F.1, ENNReal.ofReal (Real.exp (-β *
        (hmsosPlanarMarkExcess (periodicSortingPlanarReference ψ) d.1 : ℝ))) := by
  classical
  let e := hmsosPlanarChartMarkedFamilyEquiv ψ U hU
  calc
    _ = ∑' F, ∏ d ∈ (e F).1,
        ENNReal.ofReal (Real.exp (-β *
          (hmsosPlanarMarkExcess (periodicSortingPlanarReference ψ) d.1 : ℝ))) := by
      apply tsum_congr
      intro F
      exact hmsosPlanarChartMarkedFamilyWeight_eq β ψ U hU F
    _ = _ := e.tsum_eq (fun F => ∏ d ∈ F.1,
      ENNReal.ofReal (Real.exp (-β *
        (hmsosPlanarMarkExcess (periodicSortingPlanarReference ψ) d.1 : ℝ))))

/-- Finite compatible periodic marked families supported in a chart. -/
abbrev HmsosPlanarChartPeriodicFamily {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂) (U : Finset Square) :=
  {F : Finset {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
      U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))} //
    (F : Set {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
      U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))}).Pairwise
      (fun d e : {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
        U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))} =>
        hmsosPeriodicMarkedDefectsCompatible d.1 e.1)}

/-- Finite compatible planar marked families supported in the same chart. -/
abbrev HmsosPlanarChartPlanarFamily {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂) (U : Finset Square) :=
  {F : Finset {m : HmsosPlanarDefectMark // m.1 ⊆ U ∧
      HmsosPlanarMarkAdmissible (periodicSortingPlanarReference ψ) m} //
    (F : Set {m : HmsosPlanarDefectMark // m.1 ⊆ U ∧
      HmsosPlanarMarkAdmissible (periodicSortingPlanarReference ψ) m}).Pairwise
      (fun d e : {m : HmsosPlanarDefectMark // m.1 ⊆ U ∧
        HmsosPlanarMarkAdmissible (periodicSortingPlanarReference ψ) m} =>
        ¬ footprintIncompatible d.1.1 e.1.1)}

/-- Activity product of a chart-supported periodic marked family. -/
noncomputable def hmsosPlanarChartPeriodicFamilyWeight
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    {U : Finset Square}
    (F : HmsosPlanarChartPeriodicFamily ψ U) : ENNReal :=
  ∏ d ∈ F.1, hmsosPeriodicMarkedDefectActivity ψ β d.1

/-- Physical-bond activity product of a chart-supported planar marked family. -/
noncomputable def hmsosPlanarChartPlanarFamilyWeight
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    {U : Finset Square}
    (F : HmsosPlanarChartPlanarFamily ψ U) : ENNReal :=
  ∏ d ∈ F.1, ENNReal.ofReal (Real.exp (-β *
    (hmsosPlanarMarkExcess (periodicSortingPlanarReference ψ) d.1 : ℝ)))

/-- The existing chart family equivalence using concise carrier abbreviations. -/
noncomputable def hmsosPlanarChartMarkedFamilyEquiv' {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂) (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U) :
    HmsosPlanarChartPeriodicFamily ψ U ≃ HmsosPlanarChartPlanarFamily ψ U :=
  hmsosPlanarChartMarkedFamilyEquiv ψ U hU

/-- Chart-contained periodic marked families satisfying the source footprint cutoff. -/
abbrev HmsosPlanarChartPeriodicRadiusFamily {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂) (U : Finset Square)
    (o : HexVertex) (r : ℕ) :=
  {F : HmsosPlanarChartPeriodicFamily ψ U //
    ∀ d ∈ F.1, hmsosPeriodicMarkedDefectInsideBall ψ
      (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r d.1}

/-- Chart-contained planar marked families satisfying the same full-footprint ball cutoff. -/
abbrev HmsosPlanarChartPlanarRadiusFamily {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂) (U : Finset Square)
    (o : HexVertex) (r : ℕ) :=
  {F : HmsosPlanarChartPlanarFamily ψ U //
    ∀ d ∈ F.1, ∀ t ∈ footprintStackPattern (periodicSortingPlanarReference ψ).spin d.1.1,
      t.1 ∈ honeycomb.ball o (r : ℕ∞) ∧ t.2 ∈ honeycomb.ball o (r : ℕ∞)}

/-- The finite-family bijection respects the cutoff as soon as each atom's complete footprint is
identified by the common chart. This is the carrier-level form of the source's local planar
reindexing (§6.3.1 [`sec:hmsos-reconstruction`]). -/
noncomputable def hmsosPlanarChartMarkedRadiusFamilyEquiv
    {n Θ₁ Θ₂ : ℕ+} (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (o : HexVertex) (r : ℕ) (C : Set HexVertex)
    (hball : honeycomb.ball o (r : ℕ∞) ⊆ C)
    (hV : Set.InjOn (hmsosPlanarTriangleProjection n Θ₁ Θ₂) C)
    (hN : ∀ d : {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
        U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))},
      EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
        (footprintStackNeighborhood
          (hmsosPlanarChartMarkedDefectEquiv ψ U hU d).1.1))
    (hpatternC : ∀ d : {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
        U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))},
      ∀ t ∈ footprintStackPattern (periodicSortingPlanarReference ψ).spin
        (hmsosPlanarChartMarkedDefectEquiv ψ U hU d).1.1,
        t.1 ∈ C ∧ t.2 ∈ C) :
    HmsosPlanarChartPeriodicRadiusFamily ψ U o r ≃
      HmsosPlanarChartPlanarRadiusFamily ψ U o r := by
  classical
  let e := hmsosPlanarChartMarkedFamilyEquiv ψ U hU
  have hcut (d : {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
      U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))}) :
      hmsosPeriodicMarkedDefectInsideBall ψ
          (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r d.1 ↔
        ∀ t ∈ footprintStackPattern (periodicSortingPlanarReference ψ).spin
          (hmsosPlanarChartMarkedDefectEquiv ψ U hU d).1.1,
          t.1 ∈ honeycomb.ball o (r : ℕ∞) ∧ t.2 ∈ honeycomb.ball o (r : ℕ∞) :=
    hmsosPlanarChartMarkedDefectInsideBall_iff ψ U hU d.1 d.2 o r C
      hball hV (hN d) (hpatternC d)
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

/-- On the cutoff subfamilies, the normalized chart laws still agree. Their unnormalized
weights are the same products of the per-mark isolated activities. -/
theorem hmsosPlanarChartMarkedRadiusFamilyLaw_map_eq
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (o : HexVertex) (r : ℕ) (C : Set HexVertex)
    (hball : honeycomb.ball o (r : ℕ∞) ⊆ C)
    (hV : Set.InjOn (hmsosPlanarTriangleProjection n Θ₁ Θ₂) C)
    (hN : ∀ d : {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
        U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))},
      EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂)
        (footprintStackNeighborhood
          (hmsosPlanarChartMarkedDefectEquiv ψ U hU d).1.1))
    (hpatternC : ∀ d : {d : HmsosPeriodicMarkedDefect ψ // d.support ⊆
        U.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))},
      ∀ t ∈ footprintStackPattern (periodicSortingPlanarReference ψ).spin
        (hmsosPlanarChartMarkedDefectEquiv ψ U hU d).1.1,
        t.1 ∈ C ∧ t.2 ∈ C)
    (hperiodicPos : (∑' F : HmsosPlanarChartPeriodicRadiusFamily ψ U o r,
      hmsosPlanarChartPeriodicFamilyWeight β ψ F.1) ≠ 0)
    (hperiodicTop : (∑' F : HmsosPlanarChartPeriodicRadiusFamily ψ U o r,
      hmsosPlanarChartPeriodicFamilyWeight β ψ F.1) ≠ ⊤)
    (hplanarPos : (∑' F : HmsosPlanarChartPlanarRadiusFamily ψ U o r,
      hmsosPlanarChartPlanarFamilyWeight β ψ F.1) ≠ 0)
    (hplanarTop : (∑' F : HmsosPlanarChartPlanarRadiusFamily ψ U o r,
      hmsosPlanarChartPlanarFamilyWeight β ψ F.1) ≠ ⊤) :
    let e := hmsosPlanarChartMarkedRadiusFamilyEquiv ψ U hU o r C hball hV hN hpatternC
    (PMF.normalize (fun F => hmsosPlanarChartPeriodicFamilyWeight β ψ F.1)
      hperiodicPos hperiodicTop).map e =
    PMF.normalize (fun F => hmsosPlanarChartPlanarFamilyWeight β ψ F.1)
      hplanarPos hplanarTop := by
  classical
  dsimp only
  let e := hmsosPlanarChartMarkedRadiusFamilyEquiv ψ U hU o r C hball hV hN hpatternC
  have hweight (F : HmsosPlanarChartPeriodicRadiusFamily ψ U o r) :
      hmsosPlanarChartPeriodicFamilyWeight β ψ F.1 =
        hmsosPlanarChartPlanarFamilyWeight β ψ (e F).1 :=
    hmsosPlanarChartMarkedFamilyWeight_eq β ψ U hU F.1
  have hnorm := TiltedIsing.Impl.Hmsos.normalizedMarkedLaw_map_eq_of_equiv
    (fun F : HmsosPlanarChartPeriodicRadiusFamily ψ U o r =>
      hmsosPlanarChartPeriodicFamilyWeight β ψ F.1)
    (fun F : HmsosPlanarChartPlanarRadiusFamily ψ U o r =>
      hmsosPlanarChartPlanarFamilyWeight β ψ F.1)
    e (fun F => e F) id hweight (fun _ => rfl)
    hperiodicPos hperiodicTop hplanarPos hplanarTop
  calc
    _ = (PMF.normalize (fun F : HmsosPlanarChartPlanarRadiusFamily ψ U o r =>
        hmsosPlanarChartPlanarFamilyWeight β ψ F.1)
        hplanarPos hplanarTop).map id := hnorm
    _ = PMF.normalize (fun F : HmsosPlanarChartPlanarRadiusFamily ψ U o r =>
        hmsosPlanarChartPlanarFamilyWeight β ψ F.1)
        hplanarPos hplanarTop := PMF.map_id _

/-- The normalized probability laws on chart-supported compatible marked families agree under
one chart bijection. This is the finite-coordinate marked-law reindexing
(§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPlanarChartMarkedFamilyLaw_map_eq
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset Square)
    (hU : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) U)
    (hperiodicPos : (∑' F : HmsosPlanarChartPeriodicFamily ψ U,
      hmsosPlanarChartPeriodicFamilyWeight β ψ F) ≠ 0)
    (hperiodicTop : (∑' F : HmsosPlanarChartPeriodicFamily ψ U,
      hmsosPlanarChartPeriodicFamilyWeight β ψ F) ≠ ⊤)
    (hplanarPos : (∑' F : HmsosPlanarChartPlanarFamily ψ U,
      hmsosPlanarChartPlanarFamilyWeight β ψ F) ≠ 0)
    (hplanarTop : (∑' F : HmsosPlanarChartPlanarFamily ψ U,
      hmsosPlanarChartPlanarFamilyWeight β ψ F) ≠ ⊤) :
    let e := hmsosPlanarChartMarkedFamilyEquiv' ψ U hU
    (PMF.normalize (hmsosPlanarChartPeriodicFamilyWeight β ψ)
      hperiodicPos hperiodicTop).map e =
    PMF.normalize (hmsosPlanarChartPlanarFamilyWeight β ψ)
      hplanarPos hplanarTop := by
  classical
  dsimp only
  let e := hmsosPlanarChartMarkedFamilyEquiv' ψ U hU
  have hweight : ∀ F, hmsosPlanarChartPeriodicFamilyWeight β ψ F =
      hmsosPlanarChartPlanarFamilyWeight β ψ (e F) := by
    intro F
    exact hmsosPlanarChartMarkedFamilyWeight_eq β ψ U hU F
  have hnorm := TiltedIsing.Impl.Hmsos.normalizedMarkedLaw_map_eq_of_equiv
    (hmsosPlanarChartPeriodicFamilyWeight β ψ)
    (hmsosPlanarChartPlanarFamilyWeight β ψ) e (fun F => e F) id hweight (fun _ => rfl)
    hperiodicPos hperiodicTop hplanarPos hplanarTop
  calc
    _ = (PMF.normalize (hmsosPlanarChartPlanarFamilyWeight β ψ)
        hplanarPos hplanarTop).map id := hnorm
    _ = PMF.normalize (hmsosPlanarChartPlanarFamilyWeight β ψ)
        hplanarPos hplanarTop := PMF.map_id _

end TiltedIsing.Impl.Transfer
end
