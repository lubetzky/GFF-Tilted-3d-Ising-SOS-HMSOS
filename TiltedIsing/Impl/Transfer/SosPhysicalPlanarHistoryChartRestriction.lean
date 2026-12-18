-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryObservation
import TiltedIsing.Impl.RG.PeriodicLocalityOutputChart

/-! # Local incidence in the common SOS chart

Selection of a complete quotient list and selection of its finite planar
codes use the same triangle incidence whenever the observed triangles
and all retained patterns lie in one embedded chart.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos.Overlap.TypeGas TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

local instance chartRestrictionTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) :=
  Classical.decEq _

local instance chartRestrictionQuotientEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _

local instance chartRestrictionComponentEq {n a b : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n a b β) (φ : PeriodicTorusSurface n a b)
    (hφ : IsMonotoneSurface φ.val) : DecidableEq (SosOverlapComponent B φ hφ) := Classical.decEq _

section Chart
variable {n a b : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n a b β)
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.val)
    (Ω : Finset (HexVertex × HexVertex)) (hΩ : (Ω : Set _) ⊆ surfacePlaquetteImage φ.val)
    (center : DiagonalPoint) (r : ℝ) (hn : 6 * (r + 1) < (n : ℝ))
    (hb : ∀ e ∈ Ω, periodDistance true (triangleCenter e.1) center ≤ r ∧
      periodDistance true (triangleCenter e.2) center ≤ r)

include hΩ hφ hn hb in
/-- An observed triangle meets a complete planar component precisely when
its quotient meets the corresponding periodic component in the chart. -/
theorem sosChartComponent_disjoint_iff {A : Finset HexVertex}
    (hA : ∀ a ∈ A, periodDistance true (triangleCenter a) center ≤ r)
    {P : Finset (HexVertex × HexVertex)} (hP : P ⊆ Ω) :
    Disjoint (triangleSupport P) A ↔
      Disjoint (periodicPatternSupport n a b (P.image (projectPeriodicTile n a b)))
        (A.image (quotientHex (diagonalLattice n a b))) := by
  have hedges : ∀ e ∈ P, honeycomb.Adj e.1 e.2 :=
    fun e he => (planarHistory_reference φ hφ).isPerfectMatching.1 e (hΩ (hP he))
  rw [periodicPatternSupport_project n a b P hedges]
  constructor
  · intro hd
    apply Finset.disjoint_left.mpr
    intro q hqP hqA
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hqP
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hqA
    have huBall : periodDistance true (triangleCenter u) center ≤ r := by
      obtain ⟨e, heP, he⟩ := (mem_triangleSupport_iff P u).mp hu
      rcases he with rfl | rfl
      · exact (hb e (hP heP)).1
      · exact (hb e (hP heP)).2
    have hvu := quotientHex_injOn_centerBall center (r+1) hn
      (show periodDistance true (triangleCenter v) center ≤ r+1 by linarith [hA v hv])
      (show periodDistance true (triangleCenter u) center ≤ r+1 by linarith) he
    exact Finset.disjoint_left.mp hd hu (hvu ▸ hv)
  · intro hd
    apply Finset.disjoint_left.mpr
    intro v hvP hvA
    exact Finset.disjoint_left.mp hd (Finset.mem_image.mpr ⟨v,hvP,rfl⟩)
      (Finset.mem_image.mpr ⟨v,hvA,rfl⟩)

/-- A periodic history in the chart is the full quotient mark at its
embedded planar pattern index. -/
def sosChartPeriodicComponent (d : SosPeriodicLiftedWindowHistory B φ hφ Ω)
    (P : ↥d.1.val) : SosOverlapComponent B φ hφ :=
  ⟨P.val.image (projectPeriodicTile n a b), d.2 P⟩

/-- The geometric chart equivalence keeps the actual quotient decoration
at every embedded pattern. -/
theorem sosPhysicalRestrictedHistoryChartEquiv_family
    (d : SosPeriodicLiftedWindowHistory B φ hφ Ω) :
    (sosPhysicalRestrictedHistoryChartEquiv B φ hφ Ω hΩ center r hn hb d).val.val =
      (Finset.univ : Finset ↥d.1.val).image (sosChartPeriodicComponent B φ hφ Ω d) := by
  let ψ := planarHistory_reference φ hφ
  let e := sosChartProjectCollections (n := n) (a := a) (b := b) ψ Ω hΩ center r hn hb
  let f := sosChartProjectPresentPatterns ψ Ω hΩ center r hn hb d.1 (n := n) (a := a) (b := b)
  let α := SosOverlapComponentAt B φ hφ
  let p := Equiv.piCongrLeft (fun P : ↥(e d.1).val => α P.val) f
  let z : {x : SosPeriodicDecoratedCollection B φ hφ // ∀ P ∈ x.1.val,
      P ⊆ Ω.image (projectPeriodicTile n a b)} :=
    sosChartNaturalCollections B φ hφ (Ω.image (projectPeriodicTile n a b))
      ⟨e d.1, p d.2⟩
  change (decoratedOverlapFamily α z.val).val = _
  ext D
  change D ∈ (e d.1).val.attach.map _ ↔ D ∈ _
  have he (P : ↥d.1.val) :
      (⟨(f P).val, (p d.2) (f P)⟩ : SosOverlapComponent B φ hφ) =
        sosChartPeriodicComponent B φ hφ Ω d P := by
    have hh : (p d.2) (f P) = d.2 P := by
      simpa only [p, Equiv.piCongrLeft_symm_apply, Equiv.symm_apply_apply] using
        congrFun (p.symm_apply_apply d.2) P
    rw [hh]
    rfl
  constructor
  · intro hD
    obtain ⟨Q, _, hQ⟩ := Finset.mem_map.mp hD
    change (⟨Q.val, (p d.2) Q⟩ : SosOverlapComponent B φ hφ) = D at hQ
    obtain ⟨P, rfl⟩ := f.surjective Q
    exact Finset.mem_image.mpr ⟨P, Finset.mem_univ _, (he P).symm.trans hQ⟩
  · intro hD
    obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hD
    exact Finset.mem_map.mpr ⟨f P, Finset.mem_attach _ _, he P⟩

end Chart

end
end TiltedIsing.Impl.Transfer
end
