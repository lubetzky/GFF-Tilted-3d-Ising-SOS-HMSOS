-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalPlanarParts
public import TiltedIsing.Impl.Lozenge.SurfaceToPeriodicMatching

/-! # Uniqueness of the small canonical planar lift

See the proof of Lemma 4.10 [`lem:periodic-locality`]. Connected lifts remain in a single
embedded sheet. All paths below stay inside the pattern's own support.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section
local instance canonicalLiftTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The linear action on integral translation vectors of the sorting
rotation, the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
def sortingTranslation (t : HexCoord) : HexCoord := (-t.2,t.1-t.2)

theorem sortingRotateHex_translate (t : HexCoord) (v : HexVertex) :
    sortingRotateHex (translateHex t v) =
      translateHex (sortingTranslation t) (sortingRotateHex v) := by
  rcases v with ⟨p,b⟩
  cases b <;> ext <;> simp [sortingRotateHex,translateHex,sortingTranslation] <;> omega

theorem honeycomb_translate_adj (t : HexCoord) {u v : HexVertex}
    (h : honeycomb.Adj u v) : honeycomb.Adj (translateHex t u) (translateHex t v) := by
  rcases u with ⟨p,b⟩
  cases b
  · obtain ⟨i,rfl⟩ := (honeycomb_adj_white_iff p v).mp h
    apply (honeycomb_adj_white_iff _ _).mpr
    refine ⟨i,?_⟩
    fin_cases i <;> ext <;>
      simp [translateHex,blackVertex,whiteVertex,honeycombWhiteNeighborCoord] <;> omega
  · obtain ⟨i,rfl⟩ := (honeycomb_adj_black_iff p v).mp h
    apply (honeycomb_adj_black_iff _ _).mpr
    refine ⟨i,?_⟩
    fin_cases i <;> ext <;>
      simp [translateHex,blackVertex,whiteVertex,honeycombNeighborCoord] <;> omega

/-- Sorting projection is unchanged by a translation whose rotated
vector is a diagonal period. -/
theorem sortedProjection_translate_period {n Θ₁ Θ₂ : ℕ+}
    (t : HexCoord) (ht : sortingTranslation t ∈ diagonalLattice n Θ₁ Θ₂)
    (e : HexVertex × HexVertex) :
    projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge (translatedEdge t e)) =
      projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e) := by
  have hrot : sortingRotateEdge (translatedEdge t e) =
      translatedEdge (sortingTranslation t) (sortingRotateEdge e) := by
    exact Prod.ext (sortingRotateHex_translate t e.1) (sortingRotateHex_translate t e.2)
  rw [hrot]
  apply Prod.ext
  · by_cases hb : (sortingRotateHex e.1).2 = true
    · simpa only [projectPeriodicTile,translatedEdge,sortingRotateEdge,translateHex,hb,Bool.false_eq_true,↓reduceIte] using
        quotientHex_translate_period ht (sortingRotateHex e.1)
    · simpa only [projectPeriodicTile,translatedEdge,sortingRotateEdge,translateHex,hb,Bool.false_eq_true,↓reduceIte] using
        quotientHex_translate_period ht (sortingRotateHex e.2)
  · exact edgeOrientation_translateSurfaceEdge _ _ _

/-- Every face in a planar reference is ordered black then white. -/
theorem planarReference_edge_black (φ : PlanarFootprintReference)
    {e : HexVertex × HexVertex} (he : e ∈ φ.tiling) : e.1.2 = true := by
  obtain ⟨q,rfl⟩ := he
  rcases q with ⟨⟨c,i⟩,hq⟩
  change (plaquetteEdge c i).1.2 = true
  fin_cases i <;> rfl

/-- The rooted lift is unique in an embedded sheet. The metric is read
after the fixed physical sorting rotation used by canonical coefficients. -/
theorem canonicalLift_eq_of_common_root {n Θ₁ Θ₂ : ℕ+}
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (U V : Finset (HexVertex × HexVertex))
    (hU : ∀ e ∈ U, honeycomb.Adj e.1 e.2 ∧ e.1.2 = true)
    (hV : ∀ e ∈ V, honeycomb.Adj e.1 e.2 ∧ e.1.2 = true)
    (hcU : (honeycomb.induce (triangleSupport U : Set HexVertex)).Connected)
    (hcV : (honeycomb.induce (triangleSupport V : Set HexVertex)).Connected)
    (hpU : U.image (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) = P)
    (hpV : V.image (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) = P)
    (D : ℝ) (hD : 0 ≤ D) (hperiod : 6*(D+2) < (n : ℕ))
    (hd : HasFlatDiameter n Θ₁ Θ₂
      (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) D)
    (root : HexVertex) (hrU : root ∈ triangleSupport U) (hrV : root ∈ triangleSupport V) :
    U = V := by
  let a := fun v => triangleCenter (sortingRotateHex v)
  let W := torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)
  have hmem (T : Finset (HexVertex × HexVertex))
      (hT : ∀ e ∈ T, honeycomb.Adj e.1 e.2 ∧ e.1.2 = true)
      (hp : T.image (fun e => projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e)) = P) :
      ∀ v ∈ triangleSupport T, flatTorusProjection n Θ₁ Θ₂ (a v) ∈ W := by
    intro v hv
    obtain ⟨e,he,hve⟩ := (mem_triangleSupport_iff _ _).mp hv
    have hep : projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e) ∈ P := by
      rw [← hp]
      exact Finset.mem_image.mpr ⟨e,he,rfl⟩
    exact selectedTile_centroid_mem_region P (sortingRotateEdge e)
      (sortingRotateHex_adj (hT e he).1) hep (sortingRotateHex v)
      (hve.elim (fun h => Or.inl (congrArg sortingRotateHex h))
        (fun h => Or.inr (congrArg sortingRotateHex h)))
  have hcenter := hmem U hU hpU root hrU
  have hstep (u : HexVertex) (v : HexVertex) (h : honeycomb.Adj u v) :
      periodDistance true (a v) (a u) ≤ 1 :=
    honeycomb_triangleCenter_step (sortingRotateHex_adj h)
  have hnear : periodDistance true (a root) (a root) ≤ D+1 := by
    simp only [periodDistance_eq_orthonormal_dist,dist_self]
    linarith
  have hboundU := connectedLift_confined honeycomb _ a W (a root) D hperiod hcU
    (hmem U hU hpU) hd hcenter (fun u _ v _ h => hstep u v h) root hrU hnear
  have hboundV := connectedLift_confined honeycomb _ a W (a root) D hperiod hcV
    (hmem V hV hpV) hd hcenter (fun u _ v _ h => hstep u v h) root hrV hnear
  have hunique (e : HexVertex × HexVertex) (he : e ∈ U)
      (f : HexVertex × HexVertex) (hf : f ∈ V)
      (hp : projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e) =
        projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge f)) : e = f := by
    have hb : sortingRotateHex e.1 = sortingRotateHex f.1 := by
      apply quotientHex_injOn_centerBall (a root) (D+1) (by linarith)
      · exact hboundU e.1 ((mem_triangleSupport_iff _ _).mpr ⟨e,he,Or.inl rfl⟩)
      · exact hboundV f.1 ((mem_triangleSupport_iff _ _).mpr ⟨f,hf,Or.inl rfl⟩)
      · have hh := congrArg Prod.fst hp
        simpa only [projectPeriodicTile,sortingRotateEdge,sortingRotateHex,
          (hU e he).2,(hV f hf).2,ite_true] using hh
    have ho := congrArg Prod.snd hp
    change edgeOrientation (sortingRotateHex e.1) (sortingRotateHex e.2) =
      edgeOrientation (sortingRotateHex f.1) (sortingRotateHex f.2) at ho
    rw [hb] at ho
    have he' := lozengeNeighbor_edgeOrientation (sortingRotateHex_adj (hU e he).1)
    have hf' := lozengeNeighbor_edgeOrientation (sortingRotateHex_adj (hV f hf).1)
    have hw : sortingRotateHex e.2 = sortingRotateHex f.2 := by
      rw [← he',← hf',hb]
      exact congrArg (lozengeNeighbor (sortingRotateHex f.1)) ho
    exact Prod.ext (sortingRotateHex_injective hb) (sortingRotateHex_injective hw)
  apply Finset.Subset.antisymm
  · intro e he
    have hp : projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge e) ∈ P := by
      rw [← hpU]; exact Finset.mem_image.mpr ⟨e,he,rfl⟩
    rw [← hpV] at hp
    obtain ⟨f,hf,hfe⟩ := Finset.mem_image.mp hp
    exact (hunique e he f hf hfe.symm) ▸ hf
  · intro f hf
    have hp : projectPeriodicTile n Θ₁ Θ₂ (sortingRotateEdge f) ∈ P := by
      rw [← hpV]; exact Finset.mem_image.mpr ⟨f,hf,rfl⟩
    rw [← hpU] at hp
    obtain ⟨e,he,hef⟩ := Finset.mem_image.mp hp
    exact (hunique e he f hf hef) ▸ he

end
end TiltedIsing.Impl.RG
