-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalLiftGeometry

/-! # Uniqueness of the actual physical connected planar lift

Lemma 4.13 [`lem:sos-small-locality`]. Connected physical lifts
are compared directly in the source diagonal chart, with their actual
black/white ordering and unchanged physical tile projection.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
local instance planarHistoryRawLiftTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Two connected physical lifts of the same small torus pattern agree
when rooted at the same actual triangle. -/
theorem planarHistory_rawLift_eq_of_common_root {n Θ₁ Θ₂ : ℕ+}
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (U V : Finset (HexVertex × HexVertex))
    (hU : ∀ e ∈ U, honeycomb.Adj e.1 e.2 ∧ e.1.2 = true)
    (hV : ∀ e ∈ V, honeycomb.Adj e.1 e.2 ∧ e.1.2 = true)
    (hcU : (honeycomb.induce (triangleSupport U : Set HexVertex)).Connected)
    (hcV : (honeycomb.induce (triangleSupport V : Set HexVertex)).Connected)
    (hpU : U.image (fun e => projectPeriodicTile n Θ₁ Θ₂ e) = P)
    (hpV : V.image (fun e => projectPeriodicTile n Θ₁ Θ₂ e) = P)
    (D : ℝ) (hD : 0 ≤ D) (hperiod : 6*(D+2) < (n : ℕ))
    (hd : HasFlatDiameter n Θ₁ Θ₂
      (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) D)
    (root : HexVertex) (hrU : root ∈ triangleSupport U) (hrV : root ∈ triangleSupport V) :
    U = V := by
  let a := fun v => triangleCenter v
  let W := torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)
  have hmem (T : Finset (HexVertex × HexVertex))
      (hT : ∀ e ∈ T, honeycomb.Adj e.1 e.2 ∧ e.1.2 = true)
      (hp : T.image (fun e => projectPeriodicTile n Θ₁ Θ₂ e) = P) :
      ∀ v ∈ triangleSupport T, flatTorusProjection n Θ₁ Θ₂ (a v) ∈ W := by
    intro v hv
    obtain ⟨e,he,hve⟩ := (mem_triangleSupport_iff _ _).mp hv
    have hep : projectPeriodicTile n Θ₁ Θ₂ e ∈ P := by
      rw [← hp]
      exact Finset.mem_image.mpr ⟨e,he,rfl⟩
    exact selectedTile_centroid_mem_region P e
      (hT e he).1 hep v
      hve
  have hcenter := hmem U hU hpU root hrU
  have hstep (u : HexVertex) (v : HexVertex) (h : honeycomb.Adj u v) :
      periodDistance true (a v) (a u) ≤ 1 :=
    honeycomb_triangleCenter_step h
  have hnear : periodDistance true (a root) (a root) ≤ D+1 := by
    simp only [periodDistance_eq_orthonormal_dist,dist_self]
    linarith
  have hboundU := connectedLift_confined honeycomb _ a W (a root) D hperiod hcU
    (hmem U hU hpU) hd hcenter (fun u _ v _ h => hstep u v h) root hrU hnear
  have hboundV := connectedLift_confined honeycomb _ a W (a root) D hperiod hcV
    (hmem V hV hpV) hd hcenter (fun u _ v _ h => hstep u v h) root hrV hnear
  have hunique (e : HexVertex × HexVertex) (he : e ∈ U)
      (f : HexVertex × HexVertex) (hf : f ∈ V)
      (hp : projectPeriodicTile n Θ₁ Θ₂ e =
        projectPeriodicTile n Θ₁ Θ₂ f) : e = f := by
    have hb : e.1 = f.1 := by
      apply quotientHex_injOn_centerBall (a root) (D+1) (by linarith)
      · exact hboundU e.1 ((mem_triangleSupport_iff _ _).mpr ⟨e,he,Or.inl rfl⟩)
      · exact hboundV f.1 ((mem_triangleSupport_iff _ _).mpr ⟨f,hf,Or.inl rfl⟩)
      · have hh := congrArg Prod.fst hp
        simpa only [projectPeriodicTile,
          (hU e he).2,(hV f hf).2,ite_true] using hh
    have ho := congrArg Prod.snd hp
    change edgeOrientation e.1 e.2 =
      edgeOrientation f.1 f.2 at ho
    rw [hb] at ho
    have he' := lozengeNeighbor_edgeOrientation (hU e he).1
    have hf' := lozengeNeighbor_edgeOrientation (hV f hf).1
    have hw : e.2 = f.2 := by
      rw [← he',← hf',hb]
      exact congrArg (lozengeNeighbor f.1) ho
    exact Prod.ext hb hw
  apply Finset.Subset.antisymm
  · intro e he
    have hp : projectPeriodicTile n Θ₁ Θ₂ e ∈ P := by
      rw [← hpU]; exact Finset.mem_image.mpr ⟨e,he,rfl⟩
    rw [← hpV] at hp
    obtain ⟨f,hf,hfe⟩ := Finset.mem_image.mp hp
    exact (hunique e he f hf hfe.symm) ▸ hf
  · intro f hf
    have hp : projectPeriodicTile n Θ₁ Θ₂ f ∈ P := by
      rw [← hpV]; exact Finset.mem_image.mpr ⟨f,hf,rfl⟩
    rw [← hpU] at hp
    obtain ⟨e,he,hef⟩ := Finset.mem_image.mp hp
    exact (hunique e he f hf hef) ▸ he

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryRawLiftGeometry

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_rawLift_eq_of_common_root`

```lean
theorem planarHistory_rawLift_eq_of_common_root {n Θ₁ Θ₂ : ℕ+}
 (P: Finset (PeriodicTile n Θ₁ Θ₂)) (U V: Finset (HexVertex × HexVertex))
 (hU: ∀ e ∈ U, honeycomb.Adj e.1 e.2 ∧ e.1.2 = true)
 (hV: ∀ e ∈ V, honeycomb.Adj e.1 e.2 ∧ e.1.2 = true)
 (hcU: (honeycomb.induce (triangleSupport U: Set HexVertex)).Connected)
 (hcV: (honeycomb.induce (triangleSupport V: Set HexVertex)).Connected)
 (hpU: U.image (fun e => projectPeriodicTile n Θ₁ Θ₂ e) = P)
 (hpV: V.image (fun e => projectPeriodicTile n Θ₁ Θ₂ e) = P)
 (D: ℝ) (hD: 0 ≤ D) (hperiod: 6*(D+2) < (n: ℕ))
 (hd: HasFlatDiameter n Θ₁ Θ₂
 (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P: Set _)) D)
 (root: HexVertex) (hrU: root ∈ triangleSupport U) (hrV: root ∈ triangleSupport V):
 U = V
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
