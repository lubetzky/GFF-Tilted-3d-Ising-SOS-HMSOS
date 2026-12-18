-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodEmbedding
public import TiltedIsing.Impl.RG.PeriodicLocalityOutputConnected

/-! # Physical coordinate width of the actual connected pattern lift

Lemma 4.13 [`lem:sos-small-locality`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Use the existing actual
physical pattern lift in the common centroid ball. The stepped-surface
Lipschitz bound controls every physical cube coordinate uniformly over
all containing references, rather than the size of a chosen lattice path.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

/-- The actual midpoint of the complete physical reference face. -/
def planarHistory_faceCenter (q : OrientedReferenceFace) : Fin 3 → ℝ :=
  fun j => (cubeCoord q.1.1 j : ℝ) + if j = q.1.2 then 1 / 2 else 0

/-- The midpoint lies on its actual complete unit cube face. -/
theorem planarHistory_faceCenter_onFace (q : OrientedReferenceFace) :
    OnCubeFace q.1.1 q.1.2 (planarHistory_faceCenter q) := by
  constructor
  · simp [planarHistory_faceCenter]
  · intro j hj
    simp [planarHistory_faceCenter, hj]

/-- The physical midpoint projects exactly to the actual lozenge center. -/
theorem planarHistory_faceCenter_coordinates (q : OrientedReferenceFace) :
    diagonalCoordinates (planarHistory_faceCenter q) = lozengeCenter (SosFinitePlanarHistory.faceTile q) := by
  rcases q with ⟨⟨c, i⟩, b⟩
  fin_cases i <;> ext <;>
    simp [planarHistory_faceCenter, diagonalCoordinates, cubeCoord, SosFinitePlanarHistory.faceTile,
      lozengeCenter, triangleCenter, latticePoint, plaquetteEdge, diagProj, blackVertex, whiteVertex] <;> ring

/-- Every physical face midpoint is within one fixed lattice distance of
its first triangle centroid, in the source diagonal metric. -/
theorem planarHistory_faceCenter_centroid_distance (q : OrientedReferenceFace) :
    periodDistance true (diagonalCoordinates (planarHistory_faceCenter q))
      (triangleCenter (SosFinitePlanarHistory.faceTile q).1) ≤ 1 := by
  have he : triangularDistanceSq (diagonalCoordinates (planarHistory_faceCenter q))
      (triangleCenter (SosFinitePlanarHistory.faceTile q).1) = 1 / 18 := by
    rcases q with ⟨⟨c, i⟩, b⟩
    fin_cases i <;>
      simp [triangularDistanceSq, planarHistory_faceCenter, diagonalCoordinates, cubeCoord,
        SosFinitePlanarHistory.faceTile, triangleCenter, latticePoint, plaquetteEdge, diagProj,
        blackVertex, whiteVertex] <;> ring
  change Real.sqrt (triangularDistanceSq _ _) ≤ 1
  rw [he]
  exact Real.sqrt_le_one.mpr (by norm_num)

/-- The original stepped-surface Lipschitz bound controls every physical
cube coordinate by diagonal face-center distance, with a fixed endpoint error. -/
theorem planarHistory_faceCoordinate_distance (φ : PlanarFootprintReference)
    (q r : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces φ.spin) (hr : r ∈ orientedReferenceFaces φ.spin)
    (j : Fin 3) :
    |(cubeCoord q.1.1 j : ℝ) - (cubeCoord r.1.1 j : ℝ)| ≤
      15 * periodDistance true (diagonalCoordinates (planarHistory_faceCenter q))
        (diagonalCoordinates (planarHistory_faceCenter r)) + 1 := by
  let x := planarHistory_faceCenter q
  let y := planarHistory_faceCenter r
  have hx : OnSteppedSurface φ.spin x := ⟨q.1.1, q.1.2,
    (orientedReferenceFace_positive_of_monotone φ.spin (planarHistory_reference_orders φ) q hq).2,
    planarHistory_faceCenter_onFace q⟩
  have hy : OnSteppedSurface φ.spin y := ⟨r.1.1, r.1.2,
    (orientedReferenceFace_positive_of_monotone φ.spin (planarHistory_reference_orders φ) r hr).2,
    planarHistory_faceCenter_onFace r⟩
  have hlip := steppedSurface_lipschitz φ.monotone hx hy
  have hj : |x j - y j| ≤ ∑ k : Fin 3, |x k - y k| :=
    Finset.single_le_sum (fun k _ => abs_nonneg (x k - y k)) (Finset.mem_univ j)
  have hxb := (planarHistory_faceCenter_onFace q).bounds j
  have hyb := (planarHistory_faceCenter_onFace r).bounds j
  have hxa : |(cubeCoord q.1.1 j : ℝ) - x j| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith
  have hya : |y j - (cubeCoord r.1.1 j : ℝ)| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith
  have ht : |(cubeCoord q.1.1 j : ℝ) - (cubeCoord r.1.1 j : ℝ)| ≤
      |(cubeCoord q.1.1 j : ℝ) - x j| + |x j - y j| + |y j - (cubeCoord r.1.1 j : ℝ)| := by
    calc
      _ = |((cubeCoord q.1.1 j : ℝ) - x j) + (x j - y j) +
          (y j - (cubeCoord r.1.1 j : ℝ))| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
  linarith

/-- The actual physical lift in a centroid ball has uniform coordinate
width `30 r + 31`, before choosing any history or reference realization. -/
theorem planarHistory_liftFace_coordinate_width {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (center : DiagonalPoint) (r : ℝ)
    (q s : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces φ.1) (hs : s ∈ orientedReferenceFaces φ.1)
    (hqP : SosFinitePlanarHistory.faceTile q ∈ physicalOutputLift (physicalFootprintReference φ hφ) P center r)
    (hsP : SosFinitePlanarHistory.faceTile s ∈ physicalOutputLift (physicalFootprintReference φ hφ) P center r)
    (j : Fin 3) :
    |(cubeCoord q.1.1 j : ℝ) - (cubeCoord s.1.1 j : ℝ)| ≤ 30 * r + 31 := by
  have hq' := (mem_physicalOutputLift _ _ _ _ _).mp hqP
  have hs' := (mem_physicalOutputLift _ _ _ _ _).mp hsP
  have hqb : periodDistance true (diagonalCoordinates (planarHistory_faceCenter q)) center ≤ r + 1 := by
    have ht := periodDistance_diagonal_triangle (diagonalCoordinates (planarHistory_faceCenter q))
      (triangleCenter (SosFinitePlanarHistory.faceTile q).1) center
    linarith [planarHistory_faceCenter_centroid_distance q, hq'.1]
  have hsb : periodDistance true (diagonalCoordinates (planarHistory_faceCenter s)) center ≤ r + 1 := by
    have ht := periodDistance_diagonal_triangle (diagonalCoordinates (planarHistory_faceCenter s))
      (triangleCenter (SosFinitePlanarHistory.faceTile s).1) center
    linarith [planarHistory_faceCenter_centroid_distance s, hs'.1]
  have hd := periodDistance_diagonal_triangle (diagonalCoordinates (planarHistory_faceCenter q)) center
    (diagonalCoordinates (planarHistory_faceCenter s))
  have he : periodDistance true center (diagonalCoordinates (planarHistory_faceCenter s)) =
      periodDistance true (diagonalCoordinates (planarHistory_faceCenter s)) center := by
    unfold periodDistance
    congr 1
    simp only [Bool.true_eq, ite_true, triangularDistanceSq]
    ring
  rw [he] at hd
  have hc := planarHistory_faceCoordinate_distance (planarHistory_reference φ hφ) q s hq hs j
  linarith

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryLiftGeometry

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_faceCenter`

```lean
def planarHistory_faceCenter (q: OrientedReferenceFace): Fin 3 → ℝ
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_faceCenter_onFace`

```lean
theorem planarHistory_faceCenter_onFace (q: OrientedReferenceFace):
 OnCubeFace q.1.1 q.1.2 (planarHistory_faceCenter q)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_faceCenter_coordinates`

```lean
theorem planarHistory_faceCenter_coordinates (q: OrientedReferenceFace):
 diagonalCoordinates (planarHistory_faceCenter q) = lozengeCenter (SosFinitePlanarHistory.faceTile q)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_faceCenter_centroid_distance`

```lean
theorem planarHistory_faceCenter_centroid_distance (q: OrientedReferenceFace):
 periodDistance true (diagonalCoordinates (planarHistory_faceCenter q))
 (triangleCenter (SosFinitePlanarHistory.faceTile q).1) ≤ 1
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_faceCoordinate_distance`

```lean
theorem planarHistory_faceCoordinate_distance (φ : PlanarFootprintReference)
 (q r: OrientedReferenceFace)
 (hq: q ∈ orientedReferenceFaces φ.spin) (hr: r ∈ orientedReferenceFaces φ.spin)
 (j: Fin 3):
 |(cubeCoord q.1.1 j: ℝ) - (cubeCoord r.1.1 j: ℝ)| ≤
 15 * periodDistance true (diagonalCoordinates (planarHistory_faceCenter q))
 (diagonalCoordinates (planarHistory_faceCenter r)) + 1
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_liftFace_coordinate_width`

```lean
theorem planarHistory_liftFace_coordinate_width {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)) (center: DiagonalPoint) (r: ℝ)
 (q s: OrientedReferenceFace)
 (hq: q ∈ orientedReferenceFaces φ.1) (hs: s ∈ orientedReferenceFaces φ.1)
 (hqP: SosFinitePlanarHistory.faceTile q ∈ physicalOutputLift (physicalFootprintReference φ hφ) P center r)
 (hsP: SosFinitePlanarHistory.faceTile s ∈ physicalOutputLift (physicalFootprintReference φ hφ) P center r)
 (j: Fin 3):
 |(cubeCoord q.1.1 j: ℝ) - (cubeCoord s.1.1 j: ℝ)| ≤ 30 * r + 31
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
