-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryWindowGas
public import TiltedIsing.Impl.Sos.PlanarHistoryTubeBounds
public import TiltedIsing.Impl.RG.PeriodicLocalityOutputConnected

/-! # The entire restricted pattern index embeds.
Subpatterns and their complete compatible collections
use one injective common-window projection; no seam connectivity is added. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance kernelProjectionQuotientEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _
local instance kernelProjectionTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- All natural periodic connected, triangle-disjoint collections in a window. -/
def sosPeriodicWindowCollections (n Θ₁ Θ₂ : ℕ+) (Ω : Finset (PeriodicTile n Θ₁ Θ₂)) :
    Finset (Finset (Finset (PeriodicTile n Θ₁ Θ₂))) :=
  Ω.powerset.powerset.filter fun F =>
    (∀ P ∈ F, ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) ∧
    (F : Set _).Pairwise fun P Q => Disjoint (periodicPatternSupport n Θ₁ Θ₂ P) (periodicPatternSupport n Θ₁ Θ₂ Q)

/-- The unique preimage of a periodic subpattern in an embedded window. -/
def sosKernelPatternPreimage (n Θ₁ Θ₂ : ℕ+) (Ω : Finset (HexVertex × HexVertex))
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : Finset (HexVertex × HexVertex) :=
  Ω.filter fun a => projectPeriodicTile n Θ₁ Θ₂ a ∈ P

section Projection
variable {n Θ₁ Θ₂ : ℕ+} (φ : PlanarFootprintReference)
    (Ω : Finset (HexVertex × HexVertex)) (hΩ : (Ω : Set _) ⊆ φ.tiling)
    (center : DiagonalPoint) (r : ℝ) (hn : 6*(r+1) < (n : ℝ))
    (hb : ∀ a ∈ Ω, periodDistance true (triangleCenter a.1) center ≤ r ∧
      periodDistance true (triangleCenter a.2) center ≤ r)

include hΩ hb hn in
/-- Projection is injective on the full window, not only on one component. -/
theorem sosKernelPatternProjection_injective : Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (Ω : Set _) :=
  planarHistory_tileProjection_injOn_centroidBall φ (Ω : Set _) hΩ center r (by linarith) hb

/-- A periodic subpattern in the projected window has an actual preimage. -/
theorem sosKernelPatternPreimage_image (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hP : P ⊆ Ω.image (projectPeriodicTile n Θ₁ Θ₂)) :
    (sosKernelPatternPreimage n Θ₁ Θ₂ Ω P).image (projectPeriodicTile n Θ₁ Θ₂) = P := by
  ext a
  simp only [sosKernelPatternPreimage, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨b, ⟨hb, hp⟩, rfl⟩
    exact hp
  · intro ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (hP ha)
    exact ⟨b, ⟨hb, ha⟩, rfl⟩

include hΩ hb hn in
/-- Taking the preimage recovers every planar subpattern exactly. -/
theorem sosKernelPatternPreimage_project (Q : Finset (HexVertex × HexVertex)) (hQ : Q ⊆ Ω) :
    sosKernelPatternPreimage n Θ₁ Θ₂ Ω (Q.image (projectPeriodicTile n Θ₁ Θ₂)) = Q := by
  ext a
  simp only [sosKernelPatternPreimage, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨ha, b, hbQ, he⟩
    exact (sosKernelPatternProjection_injective φ Ω hΩ center r hn hb (hQ hbQ) ha he) ▸ hbQ
  · intro ha
    exact ⟨hQ ha, a, ha, rfl⟩

include hΩ hb hn in
/-- Connectedness is exactly preserved for every subpattern in the window. -/
theorem sosKernelPatternProjection_connected (Q : Finset (HexVertex × HexVertex)) (hQ : Q ⊆ Ω) :
    (honeycomb.induce (triangleSupport Q : Set HexVertex)).Connected ↔
      ((honeycombTorus n Θ₁ Θ₂).induce
        (periodicPatternSupport n Θ₁ Θ₂ (Q.image (projectPeriodicTile n Θ₁ Θ₂)) : Set _)).Connected := by
  have hedges : ∀ e ∈ Q, honeycomb.Adj e.1 e.2 := fun e he => φ.isPerfectMatching.1 e (hΩ (hQ he))
  rw [periodicPatternSupport_project n Θ₁ Θ₂ Q hedges]
  constructor
  · intro hc
    let g : (honeycomb.induce (triangleSupport Q : Set HexVertex)) →g
        ((honeycombTorus n Θ₁ Θ₂).induce
          ((triangleSupport Q).image (quotientHex (diagonalLattice n Θ₁ Θ₂)) : Set _)) := {
      toFun := fun v => ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) v.1, Finset.mem_image.mpr ⟨v.1,v.2,rfl⟩⟩
      map_rel' := fun h => (quotientHoneycomb_adj_iff _ _ _).mpr ⟨_,_,rfl,rfl,h⟩ }
    apply hc.map g
    intro v
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp v.2
    exact ⟨⟨u,hu⟩,Subtype.ext he⟩
  · intro hc
    apply centerBall_support_connected (triangleSupport Q) center r hn _ hc
    intro v hv
    obtain ⟨e, he, hv⟩ := (mem_triangleSupport_iff Q v).mp hv
    rcases hv with rfl | rfl
    · exact (hb e (hQ he)).1
    · exact (hb e (hQ he)).2

include hΩ hb hn in
/-- Triangle-disjointness is exactly preserved for every pair of subpatterns. -/
theorem sosKernelPatternProjection_disjoint (P Q : Finset (HexVertex × HexVertex))
    (hP : P ⊆ Ω) (hQ : Q ⊆ Ω) :
    Disjoint (triangleSupport P) (triangleSupport Q) ↔
      Disjoint (periodicPatternSupport n Θ₁ Θ₂ (P.image (projectPeriodicTile n Θ₁ Θ₂)))
        (periodicPatternSupport n Θ₁ Θ₂ (Q.image (projectPeriodicTile n Θ₁ Θ₂))) := by
  have hedge (S : Finset (HexVertex × HexVertex)) (hS : S ⊆ Ω) : ∀ e ∈ S, honeycomb.Adj e.1 e.2 :=
    fun e he => φ.isPerfectMatching.1 e (hΩ (hS he))
  rw [periodicPatternSupport_project n Θ₁ Θ₂ P (hedge P hP),
    periodicPatternSupport_project n Θ₁ Θ₂ Q (hedge Q hQ)]
  have hb' (S : Finset (HexVertex × HexVertex)) (hS : S ⊆ Ω) (v : HexVertex) (hv : v ∈ triangleSupport S) :
      periodDistance true (triangleCenter v) center ≤ r := by
    obtain ⟨e, he, hv⟩ := (mem_triangleSupport_iff S v).mp hv
    rcases hv with rfl | rfl
    · exact (hb e (hS he)).1
    · exact (hb e (hS he)).2
  constructor
  · intro hd
    apply Finset.disjoint_left.mpr
    intro z hzP hzQ
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hzP
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hzQ
    have hvu := quotientHex_injOn_centerBall center (r+1) hn
      (show periodDistance true (triangleCenter v) center ≤ r+1 by linarith [hb' Q hQ v hv])
      (show periodDistance true (triangleCenter u) center ≤ r+1 by linarith [hb' P hP u hu]) he
    exact Finset.disjoint_left.mp hd hu (hvu ▸ hv)
  · intro hd
    apply Finset.disjoint_left.mpr
    intro v hvP hvQ
    exact Finset.disjoint_left.mp hd (Finset.mem_image.mpr ⟨v, hvP, rfl⟩) (Finset.mem_image.mpr ⟨v, hvQ, rfl⟩)

include hΩ hb hn in
/-- All natural periodic compatible collections occur, and only once,
as images of the planar restricted gas's finite pattern collections. -/
theorem sosKernelWindowCollectionProjection :
    Set.InjOn (fun F : Finset (Finset (HexVertex × HexVertex)) =>
      F.image (fun Q => Q.image (projectPeriodicTile n Θ₁ Θ₂))) (sosPlanarWindowCollections Ω : Set _) ∧
    (sosPlanarWindowCollections Ω).image (fun F => F.image (fun Q => Q.image (projectPeriodicTile n Θ₁ Θ₂))) =
      sosPeriodicWindowCollections n Θ₁ Θ₂ (Ω.image (projectPeriodicTile n Θ₁ Θ₂)) := by
  let f := fun Q : Finset (HexVertex × HexVertex) => Q.image (projectPeriodicTile n Θ₁ Θ₂)
  let g := sosKernelPatternPreimage n Θ₁ Θ₂ Ω
  have hgf (Q : Finset (HexVertex × HexVertex)) (hQ : Q ⊆ Ω) : g (f Q) = Q :=
    sosKernelPatternPreimage_project φ Ω hΩ center r hn hb Q hQ
  have hfg (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hP : P ⊆ f Ω) : f (g P) = P :=
    sosKernelPatternPreimage_image Ω P hP
  have hgsub (P : Finset (PeriodicTile n Θ₁ Θ₂)) : g P ⊆ Ω := Finset.filter_subset _ _
  have hsub (F : Finset (Finset (HexVertex × HexVertex))) (hF : F ∈ sosPlanarWindowCollections Ω)
      (Q : Finset (HexVertex × HexVertex)) (hQ : Q ∈ F) : Q ⊆ Ω :=
    (sosPlanarWindowCollection_member Ω ⟨F,hF⟩ ⟨Q,hQ⟩).1
  have hinverse (F : Finset (Finset (HexVertex × HexVertex))) (hF : F ∈ sosPlanarWindowCollections Ω) :
      (F.image f).image g = F := by
    rw [Finset.image_image]
    calc
      _ = F.image id := Finset.image_congr (fun Q hQ => hgf Q (hsub F hF Q hQ))
      _ = F := Finset.image_id
  refine ⟨?_, ?_⟩
  · intro F hF H hH he
    change F.image f = H.image f at he
    have hh := congrArg (fun S => S.image g) he
    rw [hinverse F hF, hinverse H hH] at hh
    exact hh
  · apply Finset.Subset.antisymm
    · intro H hH
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hH
      have ht := (Finset.mem_filter.mp hF).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
      · intro P hP
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
        exact Finset.mem_powerset.mpr (Finset.image_subset_image (hsub F hF Q hQ))
      · intro P hP
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
        exact (sosKernelPatternProjection_connected (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) φ Ω hΩ center r hn hb Q (hsub F hF Q hQ)).mp (ht.1 Q hQ)
      · intro P hP Q hQ hpq
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hP
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hQ
        apply (sosKernelPatternProjection_disjoint (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) φ Ω hΩ center r hn hb S T (hsub F hF S hS) (hsub F hF T hT)).mp
        exact ht.2 hS hT (fun he => hpq (congrArg f he))
    · intro H hH
      have ht := Finset.mem_filter.mp hH
      have hHsub (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hP : P ∈ H) : P ⊆ f Ω :=
        Finset.mem_powerset.mp ((Finset.mem_powerset.mp ht.1) hP)
      have himage : (H.image g).image f = H := by
        rw [Finset.image_image]
        calc
          _ = H.image id := Finset.image_congr (fun P hP => hfg P (hHsub P hP))
          _ = H := Finset.image_id
      apply Finset.mem_image.mpr
      refine ⟨H.image g, ?_, himage⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
      · intro Q hQ
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
        exact Finset.mem_powerset.mpr (hgsub P)
      · intro Q hQ
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
        apply (sosKernelPatternProjection_connected (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) φ Ω hΩ center r hn hb (g P) (hgsub P)).mpr
        change ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ (f (g P)) : Set _)).Connected
        rw [hfg P (hHsub P hP)]
        exact ht.2.1 P hP
      · intro Q hQ S hS hqs
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
        apply (sosKernelPatternProjection_disjoint (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) φ Ω hΩ center r hn hb (g P) (g T) (hgsub P) (hgsub T)).mpr
        change Disjoint (periodicPatternSupport n Θ₁ Θ₂ (f (g P))) (periodicPatternSupport n Θ₁ Θ₂ (f (g T)))
        rw [hfg P (hHsub P hP), hfg T (hHsub T hT)]
        exact ht.2.2 hP hT (fun he => hqs (congrArg g he))

end Projection
end
end TiltedIsing.Impl.Sos
end

/-!
## Remaining downstream

The statements below are verbatim in the enclosing namespace and section
context of this module. Definitions retain the literal bodies given above.
Construction helpers are not separately registered source nodes.

Section variables, verbatim:
```lean
variable {n Θ₁ Θ₂ : ℕ+} (φ : PlanarFootprintReference)
 (Ω : Finset (HexVertex × HexVertex)) (hΩ : (Ω : Set _) ⊆ φ.tiling)
 (center: DiagonalPoint) (r: ℝ) (hn: 6*(r+1) < (n: ℝ))
 (hb: ∀ a ∈ Ω, periodDistance true (triangleCenter a.1) center ≤ r ∧
 periodDistance true (triangleCenter a.2) center ≤ r)
```

### `sosPeriodicWindowCollections`

```lean
def sosPeriodicWindowCollections (n Θ₁ Θ₂ : ℕ+) (Ω : Finset (PeriodicTile n Θ₁ Θ₂)):
 Finset (Finset (Finset (PeriodicTile n Θ₁ Θ₂)))
```

### `sosKernelPatternPreimage`

```lean
def sosKernelPatternPreimage (n Θ₁ Θ₂ : ℕ+) (Ω : Finset (HexVertex × HexVertex))
 (P: Finset (PeriodicTile n Θ₁ Θ₂)): Finset (HexVertex × HexVertex)
```

### `sosKernelPatternProjection_injective`

```lean
theorem sosKernelPatternProjection_injective: Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (Ω : Set _)
```

### `sosKernelPatternPreimage_image`

```lean
theorem sosKernelPatternPreimage_image (P: Finset (PeriodicTile n Θ₁ Θ₂))
 (hP: P ⊆ Ω.image (projectPeriodicTile n Θ₁ Θ₂)):
 (sosKernelPatternPreimage n Θ₁ Θ₂ Ω P).image (projectPeriodicTile n Θ₁ Θ₂) = P
```

### `sosKernelPatternPreimage_project`

```lean
theorem sosKernelPatternPreimage_project (Q: Finset (HexVertex × HexVertex)) (hQ: Q ⊆ Ω):
 sosKernelPatternPreimage n Θ₁ Θ₂ Ω (Q.image (projectPeriodicTile n Θ₁ Θ₂)) = Q
```

### `sosKernelPatternProjection_connected`

```lean
theorem sosKernelPatternProjection_connected (Q: Finset (HexVertex × HexVertex)) (hQ: Q ⊆ Ω):
 (honeycomb.induce (triangleSupport Q: Set HexVertex)).Connected ↔
 ((honeycombTorus n Θ₁ Θ₂).induce
 (periodicPatternSupport n Θ₁ Θ₂ (Q.image (projectPeriodicTile n Θ₁ Θ₂)): Set _)).Connected
```

### `sosKernelPatternProjection_disjoint`

```lean
theorem sosKernelPatternProjection_disjoint (P Q: Finset (HexVertex × HexVertex))
 (hP: P ⊆ Ω) (hQ: Q ⊆ Ω):
 Disjoint (triangleSupport P) (triangleSupport Q) ↔
 Disjoint (periodicPatternSupport n Θ₁ Θ₂ (P.image (projectPeriodicTile n Θ₁ Θ₂)))
 (periodicPatternSupport n Θ₁ Θ₂ (Q.image (projectPeriodicTile n Θ₁ Θ₂)))
```

### `sosKernelWindowCollectionProjection`

```lean
theorem sosKernelWindowCollectionProjection:
 Set.InjOn (fun F: Finset (Finset (HexVertex × HexVertex)) =>
 F.image (fun Q => Q.image (projectPeriodicTile n Θ₁ Θ₂))) (sosPlanarWindowCollections Ω : Set _) ∧
 (sosPlanarWindowCollections Ω).image (fun F => F.image (fun Q => Q.image (projectPeriodicTile n Θ₁ Θ₂))) =
 sosPeriodicWindowCollections n Θ₁ Θ₂ (Ω.image (projectPeriodicTile n Θ₁ Θ₂))
```

* Source role and locations are in the module and declaration docstrings.
* Every hypothesis and quantified datum is the corresponding typed binder above; their displayed order is retained.
* Physical history carriers retain both stages, actual intermediate references, unordered defect families, energies and source tests. Windows and references never add a summation multiplicity.
* The final proposition or record fields give the conclusion clauses verbatim. Geometry premises on construction helpers are derived by the source-facing common-chart/realization nodes.
* Any `hMixed` binder is exactly `SosMixedEnvelopesStatement`; such a declaration remains a conditional helper. Only explicitly named frozen external input Props are additional external conditions.
-/
