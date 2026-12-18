-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityLiftConfinement
public import TiltedIsing.Impl.Lozenge.GeometryMixedUnionConnectivity

/-! # The finite output chart for periodic locality

See the proof of Lemma 4.10 [`lem:periodic-locality`]: honeycomb paths inside an enlargement stay in one
period sheet. The chart uses the centroids of the triangles.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section

/-- The actual centroid belongs to the full closed elementary triangle. -/
theorem triangleCenter_mem_region (v : HexVertex) :
    triangleCenter v ∈ triangleRegion v := by
  apply (mem_triangleRegion_iff _ _).mpr
  rcases v with ⟨⟨a,b⟩,c⟩
  cases c <;> simp only [triangleCenter,latticePoint,Prod.fst_add,Prod.snd_add,
    Bool.false_eq_true,ite_false,ite_true] <;> (repeat' constructor) <;> linarith

/-- A single honeycomb edge has projected centroid distance at most one. -/
theorem honeycomb_triangleCenter_step {u v : HexVertex} (h : honeycomb.Adj u v) :
    periodDistance true (triangleCenter v) (triangleCenter u) ≤ 1 := by
  have hs : triangularDistanceSq (triangleCenter v) (triangleCenter u) = 2/9 := by
    rcases u with ⟨p,c⟩
    cases c
    · obtain ⟨i,rfl⟩ := (honeycomb_adj_white_iff p v).mp h
      fin_cases i <;> simp [triangularDistanceSq,triangleCenter,latticePoint,
        whiteVertex,blackVertex,honeycombWhiteNeighborCoord] <;> ring
    · obtain ⟨i,rfl⟩ := (honeycomb_adj_black_iff p v).mp h
      fin_cases i <;> simp [triangularDistanceSq,triangleCenter,latticePoint,
        whiteVertex,blackVertex,honeycombNeighborCoord] <;> ring
  change Real.sqrt (triangularDistanceSq _ _) ≤ 1
  rw [hs]
  exact (Real.sqrt_le_one).mpr (by norm_num)

/-- Equal quotient triangles have equal projected centroids. -/
theorem triangleCenter_projection_eq {n Θ₁ Θ₂ : ℕ+} {u v : HexVertex}
    (h : quotientHex (diagonalLattice n Θ₁ Θ₂) u =
      quotientHex (diagonalLattice n Θ₁ Θ₂) v) :
    flatTorusProjection n Θ₁ Θ₂ (triangleCenter u) =
      flatTorusProjection n Θ₁ Θ₂ (triangleCenter v) := by
  obtain ⟨hp,hc⟩ := (quotientHex_eq_iff _ _ _).mp h
  have he : triangleCenter u = triangleCenter v + realHex (u.1-v.1) := by
    simp only [triangleCenter,hc]
    ext <;> simp [latticePoint,realHex] <;> ring
  rw [he]
  exact flatTorusProjection_add_period n Θ₁ Θ₂ hp _

/-- Quotient projection is injective on triangles with their centroids
in a common embedded ball. The color is retained by the quotient. -/
theorem quotientHex_injOn_centerBall {n Θ₁ Θ₂ : ℕ+}
    (center : DiagonalPoint) (r : ℝ) (hr : 6*r < (n : ℕ)) :
    Set.InjOn (quotientHex (diagonalLattice n Θ₁ Θ₂))
      {v | periodDistance true (triangleCenter v) center ≤ r} := by
  intro u hu v hv h
  have he := flatTorus_injectiveOn_ball n Θ₁ Θ₂ center r hr hu hv
    (triangleCenter_projection_eq h)
  have hc := ((quotientHex_eq_iff _ _ _).mp h).2
  apply Prod.ext
  · have ha : latticePoint u.1 = latticePoint v.1 := by
      simpa only [triangleCenter,hc,add_left_inj] using he
    rcases u with ⟨⟨a,b⟩,c⟩
    rcases v with ⟨⟨d,e⟩,f⟩
    have h₁ := congrArg Prod.fst ha
    have h₂ := congrArg Prod.snd ha
    simp only [latticePoint] at h₁ h₂
    exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  · exact hc

/-- All triangles of a connected lifted pattern lie in the root's sheet.
The walk used to exclude a period jump stays inside its triangle support. -/
theorem connectedPattern_centers_confined {n Θ₁ Θ₂ : ℕ+}
    (T : Finset (HexVertex × HexVertex))
    (hconn : (honeycomb.induce (triangleSupport T : Set HexVertex)).Connected)
    (W : Set (FlatDiagonalTorus n Θ₁ Θ₂)) (center : DiagonalPoint) (D : ℝ)
    (hperiod : 6*(D+2) < (n : ℕ))
    (hW : ∀ v ∈ triangleSupport T,
      flatTorusProjection n Θ₁ Θ₂ (triangleCenter v) ∈ W)
    (hdiam : HasFlatDiameter n Θ₁ Θ₂ W D)
    (hcenter : flatTorusProjection n Θ₁ Θ₂ center ∈ W)
    (root : HexVertex) (hroot : root ∈ triangleSupport T)
    (hnear : periodDistance true (triangleCenter root) center ≤ D+1) :
    ∀ v ∈ triangleSupport T, periodDistance true (triangleCenter v) center ≤ D+1 :=
  connectedLift_confined honeycomb _ triangleCenter W center D hperiod hconn hW
    hdiam hcenter (fun _ _ _ _ h => honeycomb_triangleCenter_step h) root hroot hnear

/-- A centroid ball contains finitely many triangles. -/
theorem triangleCenterBall_finite (center : DiagonalPoint) (r : ℝ) :
    {v : HexVertex | periodDistance true (triangleCenter v) center ≤ r}.Finite := by
  let N : ℤ := ⌈3*r+|center.1|+|center.2|+2⌉
  apply ((Set.finite_Icc (-N,-N) (N,N)).prod (Set.finite_univ :
    (Set.univ : Set Bool).Finite)).subset
  intro v hv
  change periodDistance true (triangleCenter v) center ≤ r at hv
  have hc := (periodDistance_comparison true (triangleCenter v) center).1
  have hN : 3*r+|center.1|+|center.2|+2 ≤ (N : ℝ) := Int.le_ceil _
  have h₁ : |(triangleCenter v).1-center.1| ≤ 3*r := by
    dsimp [coordinateLength] at hc
    linarith [abs_nonneg ((triangleCenter v).2-center.2)]
  have h₂ : |(triangleCenter v).2-center.2| ≤ 3*r := by
    dsimp [coordinateLength] at hc
    linarith [abs_nonneg ((triangleCenter v).1-center.1)]
  have hb : -(N : ℝ) ≤ v.1.1 ∧ (v.1.1 : ℝ) ≤ N ∧
      -(N : ℝ) ≤ v.1.2 ∧ (v.1.2 : ℝ) ≤ N := by
    have h₁' := abs_le.mp h₁
    have h₂' := abs_le.mp h₂
    cases hh : v.2 <;>
      simp [triangleCenter,latticePoint,hh] at h₁' h₂' <;>
      (repeat' constructor) <;>
      linarith [le_abs_self center.1,neg_abs_le center.1,
        le_abs_self center.2,neg_abs_le center.2,abs_nonneg center.1,abs_nonneg center.2]
  exact ⟨⟨⟨by exact_mod_cast hb.1,by exact_mod_cast hb.2.2.1⟩,
    ⟨by exact_mod_cast hb.2.1,by exact_mod_cast hb.2.2.2⟩⟩,Set.mem_univ _⟩

/-- All reference lozenges over P whose two triangle centroids are in the
chosen ball. This is a finite geometric lift, with every retained tile
an actual face of the original reference surface (the proof of Lemma 4.10 [`lem:periodic-locality`]). -/
def physicalOutputLift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (center : DiagonalPoint) (r : ℝ) : Finset (HexVertex × HexVertex) := by
  classical
  exact ((triangleCenterBall_finite center r).prod
    (triangleCenterBall_finite center r)).toFinset.filter fun e =>
      e ∈ surfacePlaquetteImage φ.spin ∧ projectPeriodicTile n Θ₁ Θ₂ e ∈ P

/-- Exact membership in the output lift; no representative choices remain. -/
theorem mem_physicalOutputLift {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (center : DiagonalPoint) (r : ℝ) (e : HexVertex × HexVertex) :
    e ∈ physicalOutputLift φ P center r ↔
      periodDistance true (triangleCenter e.1) center ≤ r ∧
      periodDistance true (triangleCenter e.2) center ≤ r ∧
      e ∈ surfacePlaquetteImage φ.spin ∧ projectPeriodicTile n Θ₁ Θ₂ e ∈ P := by
  classical
  simp only [physicalOutputLift,Finset.mem_filter,Set.Finite.mem_toFinset,Set.mem_prod,
    Set.mem_setOf_eq,and_assoc]

/-- Projection cannot identify two actual output tiles in an embedded
ball, because each black triangle has a unique reference matching edge. -/
theorem physicalOutputLift_projection_injective {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (center : DiagonalPoint) (r : ℝ) (hr : 6*r < (n : ℕ)) :
    Set.InjOn (projectPeriodicTile n Θ₁ Θ₂)
      (physicalOutputLift φ P center r : Set _) := by
  intro e he f hf hef
  obtain ⟨he₁,he₂,heφ,heP⟩ := (mem_physicalOutputLift φ P center r e).mp he
  obtain ⟨hf₁,hf₂,hfφ,hfP⟩ := (mem_physicalOutputLift φ P center r f).mp hf
  let black (g : HexVertex × HexVertex) := if g.1.2 then g.1 else g.2
  have hb : black e = black f := by
    apply quotientHex_injOn_centerBall center r hr
    · dsimp [black]; split <;> assumption
    · dsimp [black]; split <;> assumption
    · exact congrArg Prod.fst hef
  obtain ⟨g,hg,hunique⟩ := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2.2 (black e)
  have he' : black e = e.1 ∨ black e = e.2 := by
    dsimp [black]; split <;> simp_all
  have hf' : black f = f.1 ∨ black f = f.2 := by
    dsimp [black]; split <;> simp_all
  exact (hunique e ⟨heφ,he'⟩).trans (hunique f ⟨hfφ,hb ▸ hf'⟩).symm

end
end TiltedIsing.Impl.RG

