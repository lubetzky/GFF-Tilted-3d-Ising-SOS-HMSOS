-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.FootprintBase

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open TiltedIsing.Impl.Tetris

private theorem footprintPlaquetteAdj_symm {b b' : (Cube × Fin 3)}
    (h : TiltedIsing.PlaquetteAdj b b') : TiltedIsing.PlaquetteAdj b' b := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  exact ⟨hne.symm, c, i, j, hij, hb', hb⟩

private theorem footprintPatchReach_symm (φ : Cube → Bool) (S : Set Square)
    {q r : SurfacePlaquette φ}
    (h : Relation.ReflTransGen (FootprintPatchStep φ S) q r) :
    Relation.ReflTransGen (FootprintPatchStep φ S) r q := by
  have hs (a b : SurfacePlaquette φ) (hab : FootprintPatchStep φ S a b) :
      FootprintPatchStep φ S b a := ⟨hab.2.1, hab.1, footprintPlaquetteAdj_symm hab.2.2⟩
  induction h with
  | refl => exact .refl
  | @tail b c hab hbc ih => exact Relation.ReflTransGen.head (hs b c hbc) ih

private theorem footprintPlaquetteAdj_vertical {c : Cube} {i : Fin 3}
    (hi : i ≠ 2) :
    TiltedIsing.PlaquetteAdj (c, i) (c + TiltedIsing.unitVec 2, i) := by
  have hne : (c, i) ≠ (c + TiltedIsing.unitVec 2, i) := by
    intro h
    have hc := congrArg Prod.fst h
    have hz := congrArg (fun x : Cube => x.2.2) hc
    simp [TiltedIsing.unitVec] at hz
  exact ⟨hne, c, i, 2, hi, Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩

private theorem footprintPlaquetteAdj_sameCorner {c : Cube} {i j : Fin 3}
    (hij : i ≠ j) : TiltedIsing.PlaquetteAdj (c, i) (c, j) := by
  have hne : (c, i) ≠ (c, j) := by
    intro h
    exact hij (congrArg Prod.snd h)
  exact ⟨hne, c, i, j, hij, Or.inl rfl, Or.inr (Or.inl rfl)⟩

private theorem footprintPlaquetteAdj_horizontal {c : Cube} {i : Fin 3}
    (hi : i ≠ 2) : TiltedIsing.PlaquetteAdj (c, 2)
      (c + TiltedIsing.unitVec i, 2) := by
  have hne : (c, (2 : Fin 3)) ≠ (c + TiltedIsing.unitVec i, 2) := by
    intro h
    have hc := congrArg Prod.fst h
    fin_cases i
    · have hz := congrArg (fun x : Cube => x.1) hc
      simp [TiltedIsing.unitVec] at hz
    · have hz := congrArg (fun x : Cube => x.2.1) hc
      simp [TiltedIsing.unitVec] at hz
    · exact hi rfl
  exact ⟨hne, c, i, 2, hi, Or.inr (Or.inl rfl),
    Or.inr (Or.inr (Or.inr rfl))⟩

/-- The positive coordinate neighbor represented by a horizontal wall direction. -/
private def footprintPlaneNeighbor (x : Square) (d : Fin 2) : Square :=
  x + if d = 0 then (1, 0) else (0, 1)

/-- The three-dimensional bond axis for a horizontal wall direction. -/
private def footprintWallAxis (d : Fin 2) : Fin 3 := if d = 0 then 0 else 1

private theorem footprintWallCoord (x : Square) (d : Fin 2) (z : ℤ) :
    (x.1, x.2, z) + TiltedIsing.unitVec (footprintWallAxis d) =
      ((footprintPlaneNeighbor x d).1, (footprintPlaneNeighbor x d).2, z) := by
  fin_cases d <;> simp [footprintWallAxis, footprintPlaneNeighbor, TiltedIsing.unitVec]

/-- The reference dot at the top of a graph column. -/
private noncomputable def footprintDotFace (φ : Cube → Bool)
    (hgraph : IsGraphConfiguration φ) (x : Square) : SurfacePlaquette φ := by
  let z := TiltedIsing.columnHeight φ x - 1
  have hlow : z < TiltedIsing.columnHeight φ x := by dsimp [z]; omega
  refine ⟨((x.1, x.2, z), 2), ?_⟩
  constructor
  · rw [hgraph x z]
    simp [hlow]
  · have hcoord : (x.1, x.2, z) + TiltedIsing.unitVec 2 =
        (x.1, x.2, z + 1) := by simp [TiltedIsing.unitVec]
    rw [hcoord, hgraph x (z + 1)]
    have hz : ¬ z + 1 < TiltedIsing.columnHeight φ x := by dsimp [z]; omega
    simp [hz]

private theorem footprintDotFace_mem (φ : Cube → Bool) (hgraph : IsGraphConfiguration φ)
    {S : Set Square} {x : Square} (hx : x ∈ S) :
    footprintDotFace φ hgraph x ∈ footprintPlaquettes φ S := by
  change squareOfCube (footprintDotFace φ hgraph x).1.1 ∈ S
  simpa [footprintDotFace, squareOfCube] using hx

/-- A horizontal reference wall between adjacent graph columns at a height between their
column heights. Monotonicity makes it a surface plaquette. -/
private noncomputable def footprintWallFace (φ : Cube → Bool)
    (hgraph : IsGraphConfiguration φ) (x : Square) (d : Fin 2) (z : ℤ)
    (hlower : TiltedIsing.columnHeight φ (footprintPlaneNeighbor x d) ≤ z)
    (hupper : z < TiltedIsing.columnHeight φ x) : SurfacePlaquette φ := by
  let y := footprintPlaneNeighbor x d
  have hleft : φ (x.1, x.2, z) = true := by
    rw [hgraph x z]
    simp [hupper]
  have hright : φ (y.1, y.2, z) = false := by
    rw [hgraph y z]
    have hz : ¬ z < TiltedIsing.columnHeight φ y := not_lt.mpr hlower
    simp [hz]
  refine ⟨((x.1, x.2, z), footprintWallAxis d), ?_⟩
  exact ⟨hleft, by rw [footprintWallCoord x d z]; exact hright⟩

private theorem footprintWallFace_mem (φ : Cube → Bool) (hgraph : IsGraphConfiguration φ)
    {S : Set Square} {x : Square} {d : Fin 2} {z : ℤ}
    (hx : x ∈ S) (hy : footprintPlaneNeighbor x d ∈ S)
    (hlower : TiltedIsing.columnHeight φ (footprintPlaneNeighbor x d) ≤ z)
    (hupper : z < TiltedIsing.columnHeight φ x) :
    footprintWallFace φ hgraph x d z hlower hupper ∈ footprintPlaquettes φ S := by
  fin_cases d
  · change x ∈ S ∧ (x.1 + 1, x.2) ∈ S
    have hneighbor : footprintPlaneNeighbor x 0 = (x.1 + 1, x.2) := by
      cases x
      simp [footprintPlaneNeighbor, Prod.mk_add_mk]
    exact ⟨hx, hneighbor ▸ hy⟩
  · change x ∈ S ∧ (x.1, x.2 + 1) ∈ S
    have hneighbor : footprintPlaneNeighbor x 1 = (x.1, x.2 + 1) := by
      cases x
      simp [footprintPlaneNeighbor, Prod.mk_add_mk]
    exact ⟨hx, hneighbor ▸ hy⟩

private theorem footprintHeight_neighbor_le (φ : Cube → Bool)
    (hgraph : IsGraphConfiguration φ) (hmono : Monotone3 φ) (x : Square) (d : Fin 2) :
    TiltedIsing.columnHeight φ (footprintPlaneNeighbor x d) ≤
      TiltedIsing.columnHeight φ x := by
  let y := footprintPlaneNeighbor x d
  let i := footprintWallAxis d
  let z := TiltedIsing.columnHeight φ y - 1
  have hz : φ (y.1, y.2, z) = true := by
    rw [hgraph y z]
    simp [z]
  have hstep := hmono (y.1, y.2, z) i hz
  have hcoord : (y.1, y.2, z) - TiltedIsing.unitVec i = (x.1, x.2, z) := by
    fin_cases d <;> simp [i, y, footprintWallAxis, footprintPlaneNeighbor,
      TiltedIsing.unitVec, Prod.mk_add_mk] <;> ext <;> simp <;> omega
  have hleft : φ (x.1, x.2, z) = true := by
    rw [← hcoord]
    exact hstep
  have hdec : decide (z < TiltedIsing.columnHeight φ x) = true := by
    rw [← hgraph x z, hleft]
  have hlt := of_decide_eq_true hdec
  dsimp [z] at hlt
  change TiltedIsing.columnHeight φ y ≤ TiltedIsing.columnHeight φ x
  omega

private theorem footprintPlaquetteAdj_wallStep {φ : Cube → Bool}
    (x : Square) (d : Fin 2) (z : ℤ)
    (hgraph : IsGraphConfiguration φ)
    {hlo : TiltedIsing.columnHeight φ (footprintPlaneNeighbor x d) ≤ z}
    {hhi : z + 1 < TiltedIsing.columnHeight φ x} :
    TiltedIsing.PlaquetteAdj
      (footprintWallFace φ hgraph x d z hlo (by omega)).1
      (footprintWallFace φ hgraph x d (z + 1) (by omega) hhi).1 := by
  fin_cases d
  · simpa [footprintWallFace, footprintWallAxis, TiltedIsing.unitVec] using
      (footprintPlaquetteAdj_vertical (c := (x.1, x.2, z))
        (i := (0 : Fin 3)) (by decide))
  · simpa [footprintWallFace, footprintWallAxis, TiltedIsing.unitVec] using
      (footprintPlaquetteAdj_vertical (c := (x.1, x.2, z))
        (i := (1 : Fin 3)) (by decide))

private theorem footprintPlaquetteAdj_bottomWall_dot {c : Cube} {i : Fin 3}
    (hi : i ≠ 2) :
    TiltedIsing.PlaquetteAdj (c + TiltedIsing.unitVec 2, i)
      (c + TiltedIsing.unitVec i, 2) := by
  have hne : (c + TiltedIsing.unitVec 2, i) ≠ (c + TiltedIsing.unitVec i, 2) := by
    intro h
    exact hi (congrArg Prod.snd h)
  exact ⟨hne, c, i, 2, hi, Or.inr (Or.inr (Or.inl rfl)),
    Or.inr (Or.inr (Or.inr rfl))⟩

private theorem footprintWallReachDot (φ : Cube → Bool)
    (hgraph : IsGraphConfiguration φ) (S : Set Square) (x : Square) (d : Fin 2)
    (hx : x ∈ S) (hy : footprintPlaneNeighbor x d ∈ S) (z : ℤ)
    (hlower : TiltedIsing.columnHeight φ (footprintPlaneNeighbor x d) ≤ z)
    (hupper : z < TiltedIsing.columnHeight φ x) :
    Relation.ReflTransGen (FootprintPatchStep φ S)
      (footprintWallFace φ hgraph x d z hlower hupper)
      (footprintDotFace φ hgraph x) := by
  classical
  let lo := TiltedIsing.columnHeight φ (footprintPlaneNeighbor x d)
  let hi := TiltedIsing.columnHeight φ x
  let n := Int.toNat (hi - 1 - z)
  have hnonneg : 0 ≤ hi - 1 - z := by omega
  have hn : (n : ℤ) = hi - 1 - z := by
    dsimp [n]
    exact Int.toNat_of_nonneg hnonneg
  have htop : z + (n : ℤ) = hi - 1 := by omega
  let W := fun k (hlo : lo ≤ k) (hhi : k < hi) =>
    footprintWallFace φ hgraph x d k (by simpa [lo] using hlo) (by simpa [hi] using hhi)
  have hpath : ∀ k : ℕ, ∀ hk : (k : ℤ) ≤ (n : ℤ),
      Relation.ReflTransGen (FootprintPatchStep φ S)
        (W z (by simpa [lo] using hlower) (by simpa [hi] using hupper))
        (W (z + (k : ℤ)) (by omega) (by omega)) := by
    intro k hk
    induction k with
    | zero => simpa using (Relation.ReflTransGen.refl :
        Relation.ReflTransGen (FootprintPatchStep φ S)
          (W z (by simpa [lo] using hlower) (by simpa [hi] using hupper))
          (W z (by simpa [lo] using hlower) (by simpa [hi] using hupper)))
    | succ k ih =>
        have hk' : (k : ℤ) ≤ (n : ℤ) := by omega
        have hprev := ih hk'
        let w := z + (k : ℤ)
        have hwlo : lo ≤ w := by dsimp [w]; omega
        have hwhi : w < hi := by dsimp [w]; omega
        have hnextlo : lo ≤ w + 1 := by omega
        have hnexthi : w + 1 < hi := by
          have hk'' : ((k + 1 : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hk
          dsimp [w]
          omega
        have hstep : FootprintPatchStep φ S
            (W w (by simpa [lo] using hwlo) (by simpa [hi] using hwhi))
            (W (w + 1) (by simpa [lo] using hnextlo) (by simpa [hi] using hnexthi)) := by
          refine ⟨?_, ?_, ?_⟩
          · exact footprintWallFace_mem φ hgraph hx hy hwlo hwhi
          · exact footprintWallFace_mem φ hgraph hx hy hnextlo hnexthi
          · exact footprintPlaquetteAdj_wallStep x d w hgraph
              (hlo := by simpa [lo] using hwlo) (hhi := by simpa [hi] using hnexthi)
        have hindex : z + ((k + 1 : ℕ) : ℤ) = w + 1 := by
          omega
        have hW : W (z + ((k + 1 : ℕ) : ℤ)) (by omega) (by omega) =
            W (w + 1) (by omega) (by omega) := by
          apply Subtype.ext
          simp [W, footprintWallFace, w, Int.natCast_succ] <;> omega
        rw [hW]
        exact hprev.tail hstep
  have hlevels : Relation.ReflTransGen (FootprintPatchStep φ S)
      (W z (by simpa [lo] using hlower) (by simpa [hi] using hupper))
      (W (hi - 1) (by omega) (by omega)) := by
    have := hpath n (by omega)
    have hW : W (z + (n : ℤ)) (by omega) (by omega) =
        W (hi - 1) (by omega) (by omega) := by
      apply Subtype.ext
      simp [W, footprintWallFace, htop]
    rw [hW] at this
    exact this
  have haxis : footprintWallAxis d ≠ 2 := by fin_cases d <;> decide
  have hadj : TiltedIsing.PlaquetteAdj
      (W (hi - 1) (by omega) (by omega)).1
      (footprintDotFace φ hgraph x).1 := by
    simpa [W, hi, footprintWallFace, footprintWallAxis, footprintDotFace] using
      (footprintPlaquetteAdj_sameCorner (c := (x.1, x.2, hi - 1))
        (i := footprintWallAxis d) (j := 2) haxis)
  have htopStep : FootprintPatchStep φ S
      (W (hi - 1) (by omega) (by omega)) (footprintDotFace φ hgraph x) :=
    ⟨footprintWallFace_mem φ hgraph hx hy (by omega) (by omega),
      footprintDotFace_mem φ hgraph hx, hadj⟩
  exact hlevels.tail htopStep

private theorem footprintDotsNeighborReach (φ : Cube → Bool)
    (hgraph : IsGraphConfiguration φ) (hmono : Monotone3 φ) (S : Set Square)
    (x : Square) (d : Fin 2) (hx : x ∈ S)
    (hy : footprintPlaneNeighbor x d ∈ S) :
    Relation.ReflTransGen (FootprintPatchStep φ S)
      (footprintDotFace φ hgraph x)
      (footprintDotFace φ hgraph (footprintPlaneNeighbor x d)) := by
  classical
  let y := footprintPlaneNeighbor x d
  let hxHeight := TiltedIsing.columnHeight φ x
  let hyHeight := TiltedIsing.columnHeight φ y
  have hheight : hyHeight ≤ hxHeight := by
    simpa [hyHeight, y] using footprintHeight_neighbor_le φ hgraph hmono x d
  by_cases heq : hyHeight = hxHeight
  · have hadj : TiltedIsing.PlaquetteAdj
        (footprintDotFace φ hgraph x).1
        (footprintDotFace φ hgraph y).1 := by
      fin_cases d
      · have heq' : TiltedIsing.columnHeight φ (x + (1, 0)) = hxHeight := by
          simpa [hyHeight, y, footprintPlaneNeighbor] using heq
        simpa [footprintDotFace, footprintWallAxis, footprintPlaneNeighbor,
          hxHeight, hyHeight, y, heq', TiltedIsing.unitVec, Prod.mk_add_mk] using
          (footprintPlaquetteAdj_horizontal
            (c := (x.1, x.2, hxHeight - 1)) (i := (0 : Fin 3)) (by decide))
      · have heq' : TiltedIsing.columnHeight φ (x + (0, 1)) = hxHeight := by
          simpa [hyHeight, y, footprintPlaneNeighbor] using heq
        simpa [footprintDotFace, footprintWallAxis, footprintPlaneNeighbor,
          hxHeight, hyHeight, y, heq', TiltedIsing.unitVec, Prod.mk_add_mk] using
          (footprintPlaquetteAdj_horizontal
            (c := (x.1, x.2, hxHeight - 1)) (i := (1 : Fin 3)) (by decide))
    exact Relation.ReflTransGen.single ⟨
      footprintDotFace_mem φ hgraph hx,
      footprintDotFace_mem φ hgraph (by simpa [y] using hy), hadj⟩
  · have hstrict : hyHeight < hxHeight := by omega
    let w := footprintWallFace φ hgraph x d hyHeight (by rfl) (by simpa [hxHeight] using hstrict)
    have hwmem : w ∈ footprintPlaquettes φ S := by
      exact footprintWallFace_mem φ hgraph hx (by simpa [y] using hy) (by rfl)
        (by simpa [hxHeight] using hstrict)
    have hconnect := footprintWallReachDot φ hgraph S x d hx
      (by simpa [y] using hy) hyHeight (by rfl) (by simpa [hxHeight] using hstrict)
    have hadj : TiltedIsing.PlaquetteAdj w.1
        (footprintDotFace φ hgraph y).1 := by
      fin_cases d
      · simpa [w, footprintWallFace, footprintPlaneNeighbor, footprintWallAxis,
          footprintDotFace, y, hyHeight, TiltedIsing.unitVec] using
          (footprintPlaquetteAdj_bottomWall_dot
            (c := (x.1, x.2, hyHeight - 1)) (i := (0 : Fin 3)) (by decide))
      · simpa [w, footprintWallFace, footprintPlaneNeighbor, footprintWallAxis,
          footprintDotFace, y, hyHeight, TiltedIsing.unitVec] using
          (footprintPlaquetteAdj_bottomWall_dot
            (c := (x.1, x.2, hyHeight - 1)) (i := (1 : Fin 3)) (by decide))
    have hbottom : FootprintPatchStep φ S w (footprintDotFace φ hgraph y) :=
      ⟨hwmem, footprintDotFace_mem φ hgraph (by simpa [y] using hy), hadj⟩
    exact (footprintPatchReach_symm φ S hconnect).trans
      (Relation.ReflTransGen.single hbottom)

private theorem footprintPlaquette_reaches_dot (φ : Cube → Bool)
    (hgraph : IsGraphConfiguration φ) (S : Set Square) {q : SurfacePlaquette φ}
    (hq : q ∈ footprintPlaquettes φ S) :
    ∃ x ∈ S, Relation.ReflTransGen (FootprintPatchStep φ S) q
      (footprintDotFace φ hgraph x) := by
  classical
  let qOrig := q
  change ∃ x ∈ S, Relation.ReflTransGen (FootprintPatchStep φ S) qOrig
    (footprintDotFace φ hgraph x)
  rcases q with ⟨⟨c, i⟩, hface⟩
  simp only [footprintPlaquettes, Set.mem_setOf_eq] at hq
  fin_cases i
  · rcases hq with ⟨hx', hy'⟩
    let x := squareOfCube c
    have hx : x ∈ S := by simpa [x, squareOfCube] using hx'
    have hy : footprintPlaneNeighbor x 0 ∈ S := by
      simpa [x, squareOfCube, footprintPlaneNeighbor, Prod.mk_add_mk] using hy'
    have hupper : c.2.2 < TiltedIsing.columnHeight φ x := by
      have hdec : decide (c.2.2 < TiltedIsing.columnHeight φ x) = true := by
        rw [← hgraph x c.2.2]
        simpa [x, squareOfCube] using hface.1
      exact of_decide_eq_true hdec
    have hbase : c = (x.1, x.2, c.2.2) := by
      cases c with
      | mk a b => cases b with | mk b z => rfl
    have hcoord : c + TiltedIsing.unitVec 0 =
        ((footprintPlaneNeighbor x 0).1, (footprintPlaneNeighbor x 0).2, c.2.2) := by
      rw [hbase]
      exact footprintWallCoord x 0 c.2.2
    have hlow : TiltedIsing.columnHeight φ (footprintPlaneNeighbor x 0) ≤ c.2.2 := by
      have hdec : decide (c.2.2 <
          TiltedIsing.columnHeight φ (footprintPlaneNeighbor x 0)) = false := by
        rw [← hgraph (footprintPlaneNeighbor x 0) c.2.2]
        rw [← hcoord]
        exact hface.2
      exact le_of_not_gt (of_decide_eq_false hdec)
    let w := footprintWallFace φ hgraph x 0 c.2.2 hlow hupper
    have hqeq : qOrig = w := by
      apply Subtype.ext
      simpa [qOrig, w, footprintWallFace, footprintWallAxis] using
        congrArg (fun b : Cube => (b, (0 : Fin 3))) hbase
    refine ⟨x, hx, ?_⟩
    rw [hqeq]
    exact footprintWallReachDot φ hgraph S x 0 hx hy c.2.2 hlow hupper
  · rcases hq with ⟨hx', hy'⟩
    let x := squareOfCube c
    have hx : x ∈ S := by simpa [x, squareOfCube] using hx'
    have hy : footprintPlaneNeighbor x 1 ∈ S := by
      simpa [x, squareOfCube, footprintPlaneNeighbor, Prod.mk_add_mk] using hy'
    have hupper : c.2.2 < TiltedIsing.columnHeight φ x := by
      have hdec : decide (c.2.2 < TiltedIsing.columnHeight φ x) = true := by
        rw [← hgraph x c.2.2]
        simpa [x, squareOfCube] using hface.1
      exact of_decide_eq_true hdec
    have hbase : c = (x.1, x.2, c.2.2) := by
      cases c with
      | mk a b => cases b with | mk b z => rfl
    have hcoord : c + TiltedIsing.unitVec 1 =
        ((footprintPlaneNeighbor x 1).1, (footprintPlaneNeighbor x 1).2, c.2.2) := by
      rw [hbase]
      exact footprintWallCoord x 1 c.2.2
    have hlow : TiltedIsing.columnHeight φ (footprintPlaneNeighbor x 1) ≤ c.2.2 := by
      have hdec : decide (c.2.2 <
          TiltedIsing.columnHeight φ (footprintPlaneNeighbor x 1)) = false := by
        rw [← hgraph (footprintPlaneNeighbor x 1) c.2.2]
        rw [← hcoord]
        exact hface.2
      exact le_of_not_gt (of_decide_eq_false hdec)
    let w := footprintWallFace φ hgraph x 1 c.2.2 hlow hupper
    have hqeq : qOrig = w := by
      apply Subtype.ext
      simpa [qOrig, w, footprintWallFace, footprintWallAxis] using
        congrArg (fun b : Cube => (b, (1 : Fin 3))) hbase
    refine ⟨x, hx, ?_⟩
    rw [hqeq]
    exact footprintWallReachDot φ hgraph S x 1 hx hy c.2.2 hlow hupper
  · change squareOfCube c ∈ S at hq
    have hx : squareOfCube c ∈ S := hq
    let x := squareOfCube c
    have hupper : c.2.2 < TiltedIsing.columnHeight φ x := by
      have hdec : decide (c.2.2 < TiltedIsing.columnHeight φ x) = true := by
        rw [← hgraph x c.2.2]
        simpa [x, squareOfCube] using hface.1
      exact of_decide_eq_true hdec
    have hnot : ¬ c.2.2 + 1 < TiltedIsing.columnHeight φ x := by
      have hdec : decide (c.2.2 + 1 < TiltedIsing.columnHeight φ x) = false := by
        rw [← hgraph x (c.2.2 + 1)]
        have hcoord : c + TiltedIsing.unitVec 2 =
            (c.1, c.2.1, c.2.2 + 1) := by
          cases c with
          | mk a b => cases b with | mk b z => simp [TiltedIsing.unitVec]
        have hface2 : φ (c + TiltedIsing.unitVec 2) = false := hface.2
        rw [hcoord] at hface2
        simpa [x, squareOfCube] using hface2
      exact of_decide_eq_false hdec
    have hz : c.2.2 = TiltedIsing.columnHeight φ x - 1 := by omega
    have hbase : c = (x.1, x.2, TiltedIsing.columnHeight φ x - 1) := by
      have hproj : c = (x.1, x.2, c.2.2) := by
        cases c with
        | mk a b => cases b with | mk b z => rfl
      rw [hproj, hz]
    have hqeq : qOrig = footprintDotFace φ hgraph x := by
      apply Subtype.ext
      simpa [qOrig, footprintDotFace, x] using
        congrArg (fun b : Cube => (b, (2 : Fin 3))) hbase
    exact ⟨x, hx, by rw [hqeq]⟩

private theorem footprintSqAdj_neighbor_cases {x y : Square} (hxy : SqAdj x y) :
    y = footprintPlaneNeighbor x 0 ∨ y = footprintPlaneNeighbor x 1 ∨
      x = footprintPlaneNeighbor y 0 ∨ x = footprintPlaneNeighbor y 1 := by
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  unfold SqAdj at hxy
  simp only [footprintPlaneNeighbor, Fin.isValue, ite_true,
    show (1 : Fin 2) ≠ 0 by decide, ite_false, Prod.mk_add_mk,
    Prod.mk.injEq] at hxy ⊢
  omega

private theorem footprintDots_connected (φ : Cube → Bool)
    (hgraph : IsGraphConfiguration φ) (hmono : Monotone3 φ) (S : Set Square)
    (hSconn : SortingPlaneFaceConnected S) {x y : Square}
    (hx : x ∈ S) (hy : y ∈ S) :
    Relation.ReflTransGen (FootprintPatchStep φ S)
      (footprintDotFace φ hgraph x) (footprintDotFace φ hgraph y) := by
  have hplane := hSconn hx hy
  induction hplane with
  | refl => exact .refl
  | @tail b c hbcPath hbc ih =>
      have hstep : Relation.ReflTransGen (FootprintPatchStep φ S)
          (footprintDotFace φ hgraph b) (footprintDotFace φ hgraph c) := by
        have hcases := footprintSqAdj_neighbor_cases hbc.2.2
        rcases hcases with rfl | rfl | hreverse | hreverse
        · exact footprintDotsNeighborReach φ hgraph hmono S b 0 hbc.1 hbc.2.1
        · exact footprintDotsNeighborReach φ hgraph hmono S b 1 hbc.1 hbc.2.1
        · subst b
          exact footprintPatchReach_symm φ S
            (footprintDotsNeighborReach φ hgraph hmono S c 0 hbc.2.1 hbc.1)
        · subst b
          exact footprintPatchReach_symm φ S
            (footprintDotsNeighborReach φ hgraph hmono S c 1 hbc.2.1 hbc.1)
      exact (ih hbc.1).trans hstep

theorem footprintPlaquettes_connected (φ : Cube → Bool)
    (hgraph : IsGraphConfiguration φ) (hmono : Monotone3 φ)
    (D : Finset Square) (hDconn : SqStarConnected (D : Set Square)) :
    FootprintPlaquettesConnected φ (nbhd2 (D : Set Square)) := by
  intro q r hq hr
  obtain ⟨x, hx, hqx⟩ := footprintPlaquette_reaches_dot φ hgraph _ hq
  obtain ⟨y, hy, hry⟩ := footprintPlaquette_reaches_dot φ hgraph _ hr
  have hplane : SortingPlaneFaceConnected (nbhd2 (D : Set Square)) :=
    footprintNeighborhood_faceConnected D hDconn
  have hdots := footprintDots_connected φ hgraph hmono _ hplane hx hy
  exact hqx.trans (hdots.trans (footprintPatchReach_symm φ _ hry))

/-- The HMSOS reference footprint (Definition 3.1 [`def:footprint`]). `D` is a finite
sorting-plane defect support; φ is its monotone reference image. The patch contains the
reference dots over `D‡` and reference wall plaquettes on edges whose two endpoints lie in
`D‡`. Its projection is the corresponding set of lozenges and its covered diagonal region is
`Υ(Pφ(D))`. -/
noncomputable def hmsosFootprint (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : Cube → Bool) (hH : IsHMSOSSurface H)
    (hperiodic : H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (D : Finset Square) (hDconn : SqStarConnected (D : Set Square)) :
    ReferenceFootprint (t1SortingRelabel (tetris 0 H)) D := by
  classical
  let S := nbhd2 (D : Set Square)
  let φ := t1SortingRelabel (tetris 0 H)
  let T := footprintTileSet φ S
  have hprops := tetrisZero_hmsosImage_properties n Θ₁ Θ₂ M H hH hperiodic
  have hmono : Monotone3 φ := t1SortingRelabel_monotone _ hprops.1
  have hendsH := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M H hperiodic
  have hgraph : IsGraphConfiguration φ := t1SortingRelabel_tetris0_graph H (hendsH 0)
  have hends := t1SortingRelabel_hasFiberEnds (tetris 0 H)
    (hprops.2 0) (hprops.2 1) (hprops.2 2)
  have hpattern : ∃ L : LozengePattern, L.1 = T := by
    exact ⟨footprintPattern φ hmono hends S, rfl⟩
  have hcard := footprintPattern_cardinality φ hmono hends S
  refine ⟨footprintPlaquettes φ S, rfl, T, rfl, hpattern, ?_, coveredRegion T, rfl, ?_⟩
  · simpa [T, footprintPattern] using hcard
  · exact footprintPlaquettes_connected φ hgraph hmono D hDconn

/-- The HMSOS footprint contains the unique reference dot in every column of `D‡`, and its
vertical coordinate recovers that column's reference height. In particular this supplies all
columns of `D†` needed by the activity; subtracting two recovered heights gives their relative
height, unchanged by a common additive shift (§3.1 [`sec:hmsos`]). -/
theorem hmsosFootprint_columnDotRecovery (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : Cube → Bool) (hH : IsHMSOSSurface H)
    (hperiodic : H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (D : Finset Square) :
    ∀ x, x ∈ nbhd2 (D : Set Square) →
      ∃! q : SurfacePlaquette (t1SortingRelabel (tetris 0 H)),
        q ∈ footprintPlaquettes (t1SortingRelabel (tetris 0 H))
          (nbhd2 (D : Set Square)) ∧
          q.1.2 = 2 ∧ squareOfCube q.1.1 = x ∧
            q.1.1.2.2 + 1 =
              TiltedIsing.columnHeight (t1SortingRelabel (tetris 0 H)) x := by
  intro x hx
  have hends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ M H hperiodic
  have hgraph := t1SortingRelabel_tetris0_graph H (hends 0)
  exact footprintColumnDot_recovery
    (t1SortingRelabel (tetris 0 H)) hgraph D hx

/-- The dots in the footprint recover all relative heights on `D†`; differences are unchanged
by adding one common constant to the reference (§3.1 [`sec:hmsos`]). -/
theorem hmsosFootprint_relativeColumnRecovery (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : Cube → Bool) (hH : IsHMSOSSurface H)
    (hperiodic : H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (D : Finset Square) :
    ∀ x y, x ∈ nbhd1 (D : Set Square) → y ∈ nbhd1 (D : Set Square) →
      ∃ qx qy : SurfacePlaquette (t1SortingRelabel (tetris 0 H)),
        qx ∈ footprintPlaquettes (t1SortingRelabel (tetris 0 H))
          (nbhd2 (D : Set Square)) ∧
        qy ∈ footprintPlaquettes (t1SortingRelabel (tetris 0 H))
          (nbhd2 (D : Set Square)) ∧
        qx.1.2 = 2 ∧ qy.1.2 = 2 ∧
        squareOfCube qx.1.1 = x ∧ squareOfCube qy.1.1 = y ∧
        qx.1.1.2.2 - qy.1.1.2.2 =
          TiltedIsing.columnHeight (t1SortingRelabel (tetris 0 H)) x -
            TiltedIsing.columnHeight (t1SortingRelabel (tetris 0 H)) y ∧
        ∀ c : ℤ,
          (TiltedIsing.columnHeight (t1SortingRelabel (tetris 0 H)) x + c) -
              (TiltedIsing.columnHeight (t1SortingRelabel (tetris 0 H)) y + c) =
            TiltedIsing.columnHeight (t1SortingRelabel (tetris 0 H)) x -
              TiltedIsing.columnHeight (t1SortingRelabel (tetris 0 H)) y := by
  intro x y hx hy
  have hx2 : x ∈ nbhd2 (D : Set Square) := by
    change sqStarDistToSet x (D : Set Square) ≤ 2
    change sqStarDistToSet x (D : Set Square) ≤ 1 at hx
    exact le_trans hx (by norm_num)
  have hy2 : y ∈ nbhd2 (D : Set Square) := by
    change sqStarDistToSet y (D : Set Square) ≤ 2
    change sqStarDistToSet y (D : Set Square) ≤ 1 at hy
    exact le_trans hy (by norm_num)
  obtain ⟨qx, hqx, _⟩ := hmsosFootprint_columnDotRecovery
    n Θ₁ Θ₂ M H hH hperiodic D x hx2
  obtain ⟨qy, hqy, _⟩ := hmsosFootprint_columnDotRecovery
    n Θ₁ Θ₂ M H hH hperiodic D y hy2
  refine ⟨qx, qy, hqx.1, hqy.1, hqx.2.1, hqy.2.1,
    hqx.2.2.1, hqy.2.2.1, ?_, ?_⟩
  · have hqxHeight := hqx.2.2.2
    have hqyHeight := hqy.2.2.2
    omega
  · intro c
    omega

/-- The HMSOS footprint projects to a partial lozenge tiling. Monotonicity and fiber ends are
derived from the finite-volume sorting hypotheses (Definition 3.1 [`def:footprint`]). -/
theorem hmsosFootprint_pattern (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : Cube → Bool) (hH : IsHMSOSSurface H)
    (hperiodic : H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (D : Finset Square)
    (hDconn : SqStarConnected (D : Set Square)) :
    ∃ T : LozengePattern,
      T.1 = (hmsosFootprint n Θ₁ Θ₂ M H hH hperiodic D hDconn).pattern := by
  have hprops := tetrisZero_hmsosImage_properties n Θ₁ Θ₂ M H hH hperiodic
  have hmono : Monotone3 (t1SortingRelabel (tetris 0 H)) :=
    t1SortingRelabel_monotone _ hprops.1
  have hends := t1SortingRelabel_hasFiberEnds (tetris 0 H)
    (hprops.2 0) (hprops.2 1) (hprops.2 2)
  refine ⟨footprintPattern (t1SortingRelabel (tetris 0 H)) hmono hends
    (nbhd2 (D : Set Square)), ?_⟩
  simp [hmsosFootprint, footprintPattern]

/-- The projected footprint has one distinct lozenge for every selected reference plaquette
(Definition 3.1 [`def:footprint`]). -/
theorem hmsosFootprint_cardinality (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : Cube → Bool) (hH : IsHMSOSSurface H)
    (hperiodic : H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (D : Finset Square)
    (hDconn : SqStarConnected (D : Set Square)) :
    (hmsosFootprint n Θ₁ Θ₂ M H hH hperiodic D hDconn).pattern.ncard =
      (hmsosFootprint n Θ₁ Θ₂ M H hH hperiodic D hDconn).plaquettes.ncard := by
  have hprops := tetrisZero_hmsosImage_properties n Θ₁ Θ₂ M H hH hperiodic
  have hmono : Monotone3 (t1SortingRelabel (tetris 0 H)) :=
    t1SortingRelabel_monotone _ hprops.1
  have hends := t1SortingRelabel_hasFiberEnds (tetris 0 H)
    (hprops.2 0) (hprops.2 1) (hprops.2 2)
  have hcard := footprintPattern_cardinality
    (t1SortingRelabel (tetris 0 H)) hmono hends (nbhd2 (D : Set Square))
  simpa [hmsosFootprint, footprintPattern] using hcard

/-- Diagonal projection does not identify distinct reference plaquettes in the footprint
(Definition 3.1 [`def:footprint`]); the needed monotonicity and ends follow from periodic
sorting. -/
theorem hmsosFootprint_projection_injective (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : Cube → Bool) (hH : IsHMSOSSurface H)
    (hperiodic : H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M) (D : Finset Square)
    (_hDconn : SqStarConnected (D : Set Square)) :
    Set.InjOn (surfacePlaquetteEdge (t1SortingRelabel (tetris 0 H)))
      (footprintPlaquettes (t1SortingRelabel (tetris 0 H))
        (nbhd2 (D : Set Square))) := by
  intro q hq r hr heq
  have hprops := tetrisZero_hmsosImage_properties n Θ₁ Θ₂ M H hH hperiodic
  have hmono : Monotone3 (t1SortingRelabel (tetris 0 H)) :=
    t1SortingRelabel_monotone _ hprops.1
  have hends := t1SortingRelabel_hasFiberEnds (tetris 0 H)
    (hprops.2 0) (hprops.2 1) (hprops.2 2)
  exact (monotoneSurface_isPerfectMatching (t1SortingRelabel (tetris 0 H))
    hmono hends).1 heq

/-- A connected one-step polymer is allowed in `Λ` exactly when the diagonal projection of its
reference footprint lies in `Λ`, retaining support incompatibility
(Definition 3.1 [`def:footprint`]). -/
def allowedFootprintPolymer (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (H : Cube → Bool) (hH : IsHMSOSSurface H)
    (hperiodic : H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (Λ : Set DiagonalPoint) (D : Finset Square)
    (hDconn : SqStarConnected (D : Set Square)) : Prop :=
  (hmsosFootprint n Θ₁ Θ₂ M H hH hperiodic D hDconn).projectedRegion ⊆ Λ

end TiltedIsing.Impl.Lozenge

end
