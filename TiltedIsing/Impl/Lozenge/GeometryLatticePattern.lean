-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryLatticeEquivalence
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicClosure

/-!
# Translating the planar patterns

Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]: physical lattice translations project to ordinary
translations of both honeycomb endpoints, preserving Euclidean balls.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Translation on ordered lozenges, Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]. -/
def translatedEdge (t : HexCoord) (e : HexVertex × HexVertex) : HexVertex × HexVertex :=
  (translateHex t e.1, translateHex t e.2)

@[simp] theorem translatedEdge_inverse (t : HexCoord) (e : HexVertex × HexVertex) :
    translatedEdge (-t) (translatedEdge t e) = e := by
  rcases e with ⟨⟨⟨a,b⟩,c⟩,⟨⟨d,f⟩,g⟩⟩
  simp [translatedEdge, translateHex, Prod.add_def]

/-- Translation is a bijection of the existing edge carrier. -/
def edgeTranslationEquiv (t : HexCoord) : (HexVertex × HexVertex) ≃ (HexVertex × HexVertex) where
  toFun := translatedEdge t
  invFun := translatedEdge (-t)
  left_inv := translatedEdge_inverse t
  right_inv := by intro e; simpa using translatedEdge_inverse (-t) e

/-- Translation of a finite ordered pattern. -/
def translatedPattern (t : HexCoord) (P : Finset (HexVertex × HexVertex)) :
    Finset (HexVertex × HexVertex) := (edgeTranslationEquiv t).finsetCongr P

/-- The actual shifted monotone reference, Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]. -/
def latticeShiftReference (v : Cube) (φ : PlanarFootprintReference) : PlanarFootprintReference where
  spin := latticeShiftSpin v φ.spin
  monotone := by
    intro c i hc
    change φ.spin (c - TiltedIsing.unitVec i + v) = true
    simpa only [sub_add_eq_add_sub] using φ.monotone (c + v) i hc
  ends := by
    intro i c
    obtain ⟨⟨L,hL⟩,⟨R,hR⟩⟩ := φ.ends i (c + v)
    have he (z : ℤ) : setCubeCoord c i z + v =
        setCubeCoord (c + v) i (z + cubeCoord v i) := by
      fin_cases i <;> ext <;> simp [setCubeCoord, cubeCoord, Prod.add_def]
    exact ⟨⟨L - cubeCoord v i, fun z hz => by
      simpa only [fiber, latticeShiftSpin, he] using hL (z + cubeCoord v i) (by omega)⟩,
      ⟨R - cubeCoord v i, fun z hz => by
      simpa only [fiber, latticeShiftSpin, he] using hR (z + cubeCoord v i) (by omega)⟩⟩

theorem latticeShiftReference_column (v : Cube) (φ : PlanarFootprintReference) (x : Square) :
    TiltedIsing.columnHeight (latticeShiftReference v φ).spin x =
      TiltedIsing.columnHeight φ.spin (x + (v.1,v.2.1)) - v.2.2 := by
  change charge (column (latticeShiftSpin v φ.spin) x) =
    charge (column φ.spin (x + (v.1,v.2.1))) - v.2.2
  rw [latticeShiftSpin_column]
  have h := charge_shift (column φ.spin (x + (v.1,v.2.1)))
    (φ.ends 2 ((x + (v.1,v.2.1)).1, (x + (v.1,v.2.1)).2, 0)) (-v.2.2)
  simpa only [sub_neg_eq_add, neg_neg, sub_eq_add_neg] using h

theorem translatedEdge_plaquette (v c : Cube) (i : Fin 3) :
    plaquetteEdge (c - v) i = translatedEdge (-diagProj v) (plaquetteEdge c i) := by
  fin_cases i <;> ext <;> simp [translatedEdge, translateHex, plaquetteEdge,
    blackVertex, whiteVertex, honeycombNeighborCoord, diagProj, Prod.sub_def] <;> ring

theorem latticeShiftReference_tiling (v : Cube) (φ : PlanarFootprintReference)
    (e : HexVertex × HexVertex) :
    translatedEdge (-diagProj v) e ∈ (latticeShiftReference v φ).tiling ↔ e ∈ φ.tiling := by
  change (∃ q : SurfacePlaquette (latticeShiftSpin v φ.spin),
    surfacePlaquetteEdge _ q = translatedEdge (-diagProj v) e) ↔
    ∃ q : SurfacePlaquette φ.spin, surfacePlaquetteEdge _ q = e
  constructor
  · rintro ⟨⟨⟨c,i⟩,hc⟩,he⟩
    refine ⟨⟨(c+v,i), ?_⟩, ?_⟩
    · exact ⟨hc.1, by simpa [IsSurfacePlaquette, latticeShiftSpin, add_right_comm] using hc.2⟩
    · apply (edgeTranslationEquiv (-diagProj v)).injective
      change translatedEdge (-diagProj v) (plaquetteEdge (c+v) i) = _
      rw [← translatedEdge_plaquette, add_sub_cancel_right]
      exact he
  · rintro ⟨⟨⟨c,i⟩,hc⟩,he⟩
    refine ⟨⟨(c-v,i), ?_⟩, ?_⟩
    · constructor
      · simpa [latticeShiftSpin] using hc.1
      · change φ.spin (c - v + TiltedIsing.unitVec i + v) = false
        simpa only [show c - v + TiltedIsing.unitVec i + v = c + TiltedIsing.unitVec i by abel] using hc.2
    · change plaquetteEdge (c-v) i = _
      rw [translatedEdge_plaquette]
      exact congrArg (translatedEdge (-diagProj v)) he

/-- Translate the row's start, preserving its direction and length. -/
def translatedRow (t : HexCoord) (J : StraightRow) : StraightRow :=
  {J with start := J.start + t}

theorem translatedRow_tile (t : HexCoord) (J : StraightRow) (n : ℕ) :
    (translatedRow t J).tile n = translatedEdge t (J.tile n) := by
  have hi : J.orientation = 0 ∨ J.orientation = 1 ∨ J.orientation = 2 := by omega
  rcases hi with hi | hi | hi
  all_goals ext <;> simp [translatedRow, translatedEdge, StraightRow.tile, translateHex,
    hi,
    blackVertex, whiteVertex, honeycombNeighborCoord, Prod.add_def] <;> ring

theorem translatedRow_tiles (t : HexCoord) (J : StraightRow) :
    (translatedRow t J).tiles = translatedPattern t J.tiles := by
  simp only [StraightRow.tiles, translatedPattern, Equiv.finsetCongr_apply,
    Finset.map_eq_image, Finset.image_image]
  apply Finset.image_congr
  intro n _
  exact translatedRow_tile t J n

end
end TiltedIsing.Impl.Lozenge
