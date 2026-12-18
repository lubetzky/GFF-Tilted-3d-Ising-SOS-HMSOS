-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.Excess
import Mathlib.Tactic

/-!
# Concrete admissibility witnesses for Tetris

The geometric witnesses here use the cube and bond conventions from
§2.2 [`sec:enumeration`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- The flat height-zero interface with one cube transferred from level `-1` to level `0` in
the column over `(0,0)` (§2.2 [`sec:enumeration`]). -/
def overhangSpin : Cube → Bool := fun c =>
  if (c.1, c.2.1) = (0, 0) then decide (c.2.2 < -1 ∨ c.2.2 = 0)
  else decide (c.2.2 < 0)

private theorem overhangSpin_center (z : ℤ) :
    overhangSpin (0, 0, z) = decide (z < -1 ∨ z = 0) := by
  simp [overhangSpin]

private theorem overhang_diff_flat_iff (z : ℤ) :
    (decide (z < -1 ∨ z = 0) ≠ decide (z < 0)) ↔ z = -1 ∨ z = 0 := by
  by_cases hzlt : z < -1
  · have hflat : z < 0 := by omega
    simp [hzlt, hflat]
    omega
  · by_cases hz0 : z = 0
    · subst z
      norm_num
    · by_cases hflat : z < 0
      · have hz : z = -1 := by omega
        subst z
        norm_num
      · have hpos : 0 < z := by omega
        simp [hzlt, hz0, hflat]
        omega

private theorem overhang_vertical_levels (z : ℤ)
    (hdis : decide (z < -1 ∨ z = 0) ≠ decide (z + 1 < -1 ∨ z + 1 = 0)) :
    z = -2 ∨ z = -1 ∨ z = 0 := by
  have hlo : -2 ≤ z := by
    by_contra hnot
    have hz : z < -2 := by omega
    have hp : z < -1 := by omega
    have hp' : z + 1 < -1 := by omega
    simp [hp, hp'] at hdis
  have hhi : z ≤ 0 := by
    by_contra hnot
    have hz : 1 ≤ z := by omega
    have hn : ¬ z < -1 := by omega
    have hne : z ≠ 0 := by omega
    have hn' : ¬ z + 1 < -1 := by omega
    have hne' : z + 1 ≠ 0 := by omega
    simp [hn, hne, hn', hne'] at hdis
  interval_cases z <;> simp_all

/-- The exceptional column of `overhangSpin` has three vertical disagreement levels. -/
theorem overhangSpin_dots_center : dots overhangSpin (0, 0) = 3 := by
  classical
  have hlevels : dotLevels overhangSpin (0, 0) = ({-2, -1, 0} : Set ℤ) := by
    ext z
    simp only [dotLevels, Set.mem_setOf_eq]
    constructor
    · intro hz
      have hz' : decide (z < -1 ∨ z = 0) ≠
          decide (z + 1 < -1 ∨ z + 1 = 0) := by
        simpa only [column, fiber, setCubeCoord, overhangSpin_center] using hz
      have hcases := overhang_vertical_levels z hz'
      simpa using hcases
    · intro hz
      have hcases : z = -2 ∨ z = -1 ∨ z = 0 := by simpa using hz
      rcases hcases with hz | hz | hz <;> subst z <;>
        simp [column, fiber, setCubeCoord, overhangSpin]
  rw [dots, hlevels]
  simp

private theorem overhangCharge_center :
    charge (fiber 2 overhangSpin (0, 0, 0)) = 0 := by
  classical
  have hpos : {z : ℤ | 0 ≤ z ∧ fiber 2 overhangSpin (0, 0, 0) z = true} =
      ({0} : Set ℤ) := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, hspin⟩
      have htrue : decide (z < -1 ∨ z = 0) = true := by
        simpa only [fiber, setCubeCoord, overhangSpin_center] using hspin
      have hp : z < -1 ∨ z = 0 := of_decide_eq_true htrue
      rcases hp with hp | hp
      · omega
      · exact hp
    · intro hz
      subst z
      simp [fiber, setCubeCoord, overhangSpin]
  have hneg : {z : ℤ | z < 0 ∧ fiber 2 overhangSpin (0, 0, 0) z = false} =
      ({-1} : Set ℤ) := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz, hspin⟩
      have hfalse : decide (z < -1 ∨ z = 0) = false := by
        simpa only [fiber, setCubeCoord, overhangSpin_center] using hspin
      have hp : ¬ (z < -1 ∨ z = 0) := of_decide_eq_false hfalse
      omega
    · intro hz
      subst z
      simp [fiber, setCubeCoord, overhangSpin]
  rw [charge, hpos, hneg]
  simp

private def surfaceStep (σ : Cube → Bool) (a b : Bond) : Prop :=
  a ∈ disagreementBonds σ ∧ b ∈ disagreementBonds σ ∧ TiltedIsing.PlaquetteAdj a b

private theorem plaquetteAdj_symm {a b : Bond} (h : TiltedIsing.PlaquetteAdj a b) :
    TiltedIsing.PlaquetteAdj b a := by
  rcases h with ⟨hne, c, i, j, hij, ha, hb⟩
  exact ⟨hne.symm, c, i, j, hij, hb, ha⟩

private theorem surfaceStep_symm {σ : Cube → Bool} {a b : Bond}
    (h : surfaceStep σ a b) : surfaceStep σ b a :=
  ⟨h.2.1, h.1, plaquetteAdj_symm h.2.2⟩

private theorem surfacePath_symm {σ : Cube → Bool} {a b : Bond}
    (h : Relation.ReflTransGen (surfaceStep σ) a b) :
    Relation.ReflTransGen (surfaceStep σ) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (surfaceStep_symm hab) ih

private def verticalFaceBond (h : Square → ℤ) (x : Square) : Bond :=
  ((x.1, x.2, h x - 1), 2)

private def axis3 (i : Fin 2) : Fin 3 := ⟨i.1, by omega⟩

private def squareStep (x : Square) (i : Fin 2) : Square :=
  if i = 0 then (x.1 + 1, x.2) else (x.1, x.2 + 1)

private def horizontalFaceBond (x : Square) (i : Fin 2) (z : ℤ) : Bond :=
  ((x.1, x.2, z), axis3 i)

private theorem cube_stepSquare (x : Square) (i : Fin 2) (z : ℤ) :
    (x.1, x.2, z) + TiltedIsing.unitVec (axis3 i) =
      ((squareStep x i).1, (squareStep x i).2, z) := by
  fin_cases i <;> simp [axis3, squareStep, TiltedIsing.unitVec]

private theorem plaquette_vertical_horizontal_same (c : Cube) (i : Fin 2) :
    TiltedIsing.PlaquetteAdj (c, 2) (c, axis3 i) := by
  have hi : axis3 i ≠ 2 := by
    intro h
    have := congrArg Fin.val h
    fin_cases i <;> norm_num [axis3] at this
  refine ⟨?_, c, 2, axis3 i, hi.symm, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  intro h
  have := congrArg Prod.snd h
  exact hi this.symm

private theorem plaquette_vertical_horizontal_upper (c : Cube) (i : Fin 2) :
    TiltedIsing.PlaquetteAdj (c + TiltedIsing.unitVec (axis3 i), 2) (c, axis3 i) := by
  have hi : axis3 i ≠ 2 := by
    intro h
    have := congrArg Fin.val h
    fin_cases i <;> norm_num [axis3] at this
  refine ⟨?_, c, 2, axis3 i, hi.symm, Or.inr (Or.inr (Or.inl rfl)),
    Or.inr (Or.inl rfl)⟩
  intro h
  have := congrArg Prod.snd h
  exact hi this.symm

private theorem plaquette_wall_succ (c : Cube) (i : Fin 2) :
    TiltedIsing.PlaquetteAdj (c, axis3 i)
      (c + TiltedIsing.unitVec 2, axis3 i) := by
  have hi : axis3 i ≠ 2 := by
    intro h
    have := congrArg Fin.val h
    fin_cases i <;> norm_num [axis3] at this
  refine ⟨?_, c, axis3 i, 2, hi, Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))⟩
  intro h
  have hz := congrArg (fun b : Bond => b.1.2.2) h
  fin_cases i <;> norm_num [axis3, TiltedIsing.unitVec] at hz

private theorem plaquette_vertical_neighbor (c : Cube) (i : Fin 2) :
    TiltedIsing.PlaquetteAdj (c, 2)
      (c + TiltedIsing.unitVec (axis3 i), 2) := by
  have hi : axis3 i ≠ 2 := by
    intro h
    have := congrArg Fin.val h
    fin_cases i <;> norm_num [axis3] at this
  refine ⟨?_, c, 2, axis3 i, hi.symm, Or.inl rfl,
    Or.inr (Or.inr (Or.inl rfl))⟩
  intro h
  have hx := congrArg (fun b : Bond => b.1.1) h
  have hy := congrArg (fun b : Bond => b.1.2.1) h
  fin_cases i <;> simp [axis3, TiltedIsing.unitVec] at hx hy

private theorem plaquette_vertical_wall_succ (c : Cube) (i : Fin 2) :
    TiltedIsing.PlaquetteAdj (c, 2)
      (c + TiltedIsing.unitVec 2, axis3 i) := by
  have hi : axis3 i ≠ 2 := by
    intro h
    have := congrArg Fin.val h
    fin_cases i <;> norm_num [axis3] at this
  refine ⟨?_, c, 2, axis3 i, hi.symm, Or.inl rfl,
    Or.inr (Or.inr (Or.inr rfl))⟩
  intro h
  have := congrArg Prod.snd h
  exact hi this.symm

private theorem plaquette_vertical_wall_opposite (c : Cube) (i : Fin 2) :
    TiltedIsing.PlaquetteAdj (c + TiltedIsing.unitVec (axis3 i), 2)
      (c + TiltedIsing.unitVec 2, axis3 i) := by
  have hi : axis3 i ≠ 2 := by
    intro h
    have := congrArg Fin.val h
    fin_cases i <;> norm_num [axis3] at this
  refine ⟨?_, c, axis3 i, 2, hi, Or.inr (Or.inr (Or.inr rfl)),
    Or.inr (Or.inr (Or.inl rfl))⟩
  intro h
  have hax := congrArg Prod.snd h
  exact hi hax.symm

private theorem verticalFace_mem (h : Square → ℤ) (x : Square) :
    verticalFaceBond h x ∈ disagreementBonds (sosSpin h) := by
  change sosSpin h (x.1, x.2, h x - 1) ≠
    sosSpin h ((x.1, x.2, h x - 1) + TiltedIsing.unitVec 2)
  have hbelow : h x - 1 < h x := by omega
  simp [sosSpin, TiltedIsing.unitVec, hbelow]

private theorem wallFace_mem (h : Square → ℤ) (x : Square) (i : Fin 2) (z : ℤ)
    (hzlo : min (h x) (h (squareStep x i)) ≤ z)
    (hzhi : z < max (h x) (h (squareStep x i))) :
    horizontalFaceBond x i z ∈ disagreementBonds (sosSpin h) := by
  change sosSpin h (x.1, x.2, z) ≠
    sosSpin h ((x.1, x.2, z) + TiltedIsing.unitVec (axis3 i))
  rw [cube_stepSquare]
  change decide (z < h x) ≠ decide (z < h (squareStep x i))
  by_cases hxy : h x < h (squareStep x i)
  · have hxz : ¬ z < h x := by omega
    have hyz : z < h (squareStep x i) := by omega
    simp [hxz, hyz]
  · have hyx : h (squareStep x i) < h x := by omega
    have hyz : ¬ z < h (squareStep x i) := by omega
    have hxz : z < h x := by omega
    simp [hxz, hyz]

private theorem wallSurfaceStep_succ (h : Square → ℤ) (x : Square) (i : Fin 2)
    (z : ℤ) (hzlo : min (h x) (h (squareStep x i)) ≤ z)
    (hzhi : z + 1 < max (h x) (h (squareStep x i))) :
    surfaceStep (sosSpin h) (horizontalFaceBond x i z)
      (horizontalFaceBond x i (z + 1)) := by
  refine ⟨wallFace_mem h x i z hzlo (by omega),
    wallFace_mem h x i (z + 1) (by omega) hzhi, ?_⟩
  simpa [horizontalFaceBond, TiltedIsing.unitVec] using
    plaquette_wall_succ (x.1, x.2, z) i

private theorem wallPath_low_to (h : Square → ℤ) (x : Square) (i : Fin 2)
    {z : ℤ} (hzlo : min (h x) (h (squareStep x i)) ≤ z)
    (hzhi : z < max (h x) (h (squareStep x i))) :
    Relation.ReflTransGen (surfaceStep (sosSpin h))
      (horizontalFaceBond x i (min (h x) (h (squareStep x i))))
      (horizontalFaceBond x i z) := by
  let lo := min (h x) (h (squareStep x i))
  let hi := max (h x) (h (squareStep x i))
  have hlohi : lo < hi := lt_of_le_of_lt hzlo hzhi
  dsimp [lo, hi] at *
  have hpath := Int.leInduction (m := min (h x) (h (squareStep x i)))
    (motive := fun n _ => n ≤ z →
      Relation.ReflTransGen (surfaceStep (sosSpin h))
        (horizontalFaceBond x i (min (h x) (h (squareStep x i))))
        (horizontalFaceBond x i n))
    (by intro _; exact .refl)
    (by
      intro n hln ih hnz
      have hstep := wallSurfaceStep_succ h x i n hln (by omega)
      exact Relation.ReflTransGen.tail (ih (by omega)) hstep)
    z hzlo
  exact hpath le_rfl

private theorem wallPath_low_to_high (h : Square → ℤ) (x : Square) (i : Fin 2)
    (hne : h x ≠ h (squareStep x i)) :
    Relation.ReflTransGen (surfaceStep (sosSpin h))
      (horizontalFaceBond x i (min (h x) (h (squareStep x i))))
      (horizontalFaceBond x i (max (h x) (h (squareStep x i)) - 1)) := by
  have hlt : min (h x) (h (squareStep x i)) < max (h x) (h (squareStep x i)) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [min_eq_left_of_lt hlt, max_eq_right_of_lt hlt]
      exact hlt
    · simp [min_eq_right_of_lt hgt, max_eq_left_of_lt hgt]
      exact hgt
  apply wallPath_low_to h x i (z := max (h x) (h (squareStep x i)) - 1)
  · omega
  · omega

private theorem surfaceStep_top_base_high (h : Square → ℤ) (x : Square) (i : Fin 2)
    (hhigh : h (squareStep x i) < h x) :
    surfaceStep (sosSpin h) (verticalFaceBond h x)
      (horizontalFaceBond x i (h x - 1)) := by
  have hw := wallFace_mem h x i (h x - 1) (by simp [hhigh]) (by omega)
  refine ⟨verticalFace_mem h x, hw, ?_⟩
  simpa [verticalFaceBond, horizontalFaceBond] using
    plaquette_vertical_horizontal_same (x.1, x.2, h x - 1) i

private theorem surfaceStep_top_base_low (h : Square → ℤ) (x : Square) (i : Fin 2)
    (hlow : h x < h (squareStep x i)) :
    surfaceStep (sosSpin h) (verticalFaceBond h x)
      (horizontalFaceBond x i (h x)) := by
  have hw := wallFace_mem h x i (h x) (by simp [hlow]) (by omega)
  refine ⟨verticalFace_mem h x, hw, ?_⟩
  have hcalc : h x - 1 + 1 = h x := by omega
  simpa [verticalFaceBond, horizontalFaceBond, TiltedIsing.unitVec, hcalc] using
    plaquette_vertical_wall_succ (x.1, x.2, h x - 1) i

private theorem surfaceStep_top_next_high (h : Square → ℤ) (x : Square) (i : Fin 2)
    (hhigh : h x < h (squareStep x i)) :
    surfaceStep (sosSpin h) (verticalFaceBond h (squareStep x i))
      (horizontalFaceBond x i (h (squareStep x i) - 1)) := by
  have hw := wallFace_mem h x i (h (squareStep x i) - 1) (by omega) (by simp [hhigh])
  refine ⟨verticalFace_mem h (squareStep x i), hw, ?_⟩
  have hp := plaquette_vertical_horizontal_upper (x.1, x.2, h (squareStep x i) - 1) i
  rw [cube_stepSquare] at hp
  simpa [verticalFaceBond, horizontalFaceBond] using hp

private theorem surfaceStep_top_next_low (h : Square → ℤ) (x : Square) (i : Fin 2)
    (hlow : h (squareStep x i) < h x) :
    surfaceStep (sosSpin h) (verticalFaceBond h (squareStep x i))
      (horizontalFaceBond x i (h (squareStep x i))) := by
  have hw := wallFace_mem h x i (h (squareStep x i)) (by simp [hlow]) (by omega)
  refine ⟨verticalFace_mem h (squareStep x i), hw, ?_⟩
  have hcalc : h (squareStep x i) - 1 + 1 = h (squareStep x i) := by omega
  have hp := plaquette_vertical_wall_opposite (x.1, x.2, h (squareStep x i) - 1) i
  rw [cube_stepSquare] at hp
  simpa [verticalFaceBond, horizontalFaceBond, TiltedIsing.unitVec, hcalc] using hp

private theorem topFaceNeighborPath (h : Square → ℤ) (x : Square) (i : Fin 2) :
    Relation.ReflTransGen (surfaceStep (sosSpin h))
      (verticalFaceBond h x) (verticalFaceBond h (squareStep x i)) := by
  by_cases heq : h x = h (squareStep x i)
  · have hs : surfaceStep (sosSpin h) (verticalFaceBond h x)
        (verticalFaceBond h (squareStep x i)) := by
      refine ⟨verticalFace_mem h x, verticalFace_mem h (squareStep x i), ?_⟩
      have hp := plaquette_vertical_neighbor (x.1, x.2, h x - 1) i
      rw [cube_stepSquare] at hp
      simpa [verticalFaceBond, squareStep, heq] using hp
    exact .single hs
  · rcases lt_or_gt_of_ne heq with hxy | hyx
    · have hlow := surfaceStep_top_base_low h x i hxy
      have hhigh := surfaceStep_top_next_high h x i hxy
      have hwall := wallPath_low_to_high h x i heq
      have hlow' : horizontalFaceBond x i (min (h x) (h (squareStep x i))) =
          horizontalFaceBond x i (h x) := by simp [min_eq_left_of_lt hxy]
      have hhigh' : horizontalFaceBond x i (max (h x) (h (squareStep x i)) - 1) =
          horizontalFaceBond x i (h (squareStep x i) - 1) := by
        simp [max_eq_right_of_lt hxy]
      rw [hlow'] at hwall
      rw [hhigh'] at hwall
      exact (Relation.ReflTransGen.single hlow).trans
        (hwall.trans (surfacePath_symm (Relation.ReflTransGen.single hhigh)))
    · have hhigh := surfaceStep_top_base_high h x i hyx
      have hlow := surfaceStep_top_next_low h x i hyx
      have hwall := wallPath_low_to_high h x i heq
      have hlow' : horizontalFaceBond x i (min (h x) (h (squareStep x i))) =
          horizontalFaceBond x i (h (squareStep x i)) := by simp [min_eq_right_of_lt hyx]
      have hhigh' : horizontalFaceBond x i (max (h x) (h (squareStep x i)) - 1) =
          horizontalFaceBond x i (h x - 1) := by
        simp [max_eq_left_of_lt hyx]
      rw [hlow'] at hwall
      rw [hhigh'] at hwall
      exact (Relation.ReflTransGen.single hhigh).trans
        ((surfacePath_symm hwall).trans
          (surfacePath_symm (Relation.ReflTransGen.single hlow)))

private theorem surfaceLinePathUp {α : Type} (R : α → α → Prop) (f : ℤ → α)
    (hstep : ∀ n, Relation.ReflTransGen R (f n) (f (n + 1)))
    (a b : ℤ) (hab : a ≤ b) :
    Relation.ReflTransGen R (f a) (f b) := by
  have hpath := Int.leInduction (m := a)
    (motive := fun n _ => n ≤ b → Relation.ReflTransGen R (f a) (f n))
    (by intro _; exact .refl)
    (by
      intro n han ih hnb
      exact (ih (by omega)).trans (hstep n))
    b hab
  exact hpath le_rfl

private theorem topFaceLineX (h : Square → ℤ) (x₁ y₁ x₂ : ℤ) :
    Relation.ReflTransGen (surfaceStep (sosSpin h))
      (verticalFaceBond h (x₁, x₂)) (verticalFaceBond h (y₁, x₂)) := by
  have hstep (k : ℤ) :
      Relation.ReflTransGen (surfaceStep (sosSpin h))
        (verticalFaceBond h (k, x₂)) (verticalFaceBond h (k + 1, x₂)) := by
    simpa [squareStep] using topFaceNeighborPath h (k, x₂) 0
  by_cases hxy : x₁ ≤ y₁
  · exact surfaceLinePathUp (surfaceStep (sosSpin h))
      (fun k => verticalFaceBond h (k, x₂)) hstep x₁ y₁ hxy
  · have hyx : y₁ ≤ x₁ := by omega
    exact surfacePath_symm (surfaceLinePathUp (surfaceStep (sosSpin h))
      (fun k => verticalFaceBond h (k, x₂)) hstep y₁ x₁ hyx)

private theorem topFaceLineY (h : Square → ℤ) (x₁ x₂ y₂ : ℤ) :
    Relation.ReflTransGen (surfaceStep (sosSpin h))
      (verticalFaceBond h (x₁, x₂)) (verticalFaceBond h (x₁, y₂)) := by
  have hstep (k : ℤ) :
      Relation.ReflTransGen (surfaceStep (sosSpin h))
        (verticalFaceBond h (x₁, k)) (verticalFaceBond h (x₁, k + 1)) := by
    simpa [squareStep] using topFaceNeighborPath h (x₁, k) 1
  by_cases hxy : x₂ ≤ y₂
  · exact surfaceLinePathUp (surfaceStep (sosSpin h))
      (fun k => verticalFaceBond h (x₁, k)) hstep x₂ y₂ hxy
  · have hyx : y₂ ≤ x₂ := by omega
    exact surfacePath_symm (surfaceLinePathUp (surfaceStep (sosSpin h))
      (fun k => verticalFaceBond h (x₁, k)) hstep y₂ x₂ hyx)

private theorem topFacePath (h : Square → ℤ) (x y : Square) :
    Relation.ReflTransGen (surfaceStep (sosSpin h))
      (verticalFaceBond h x) (verticalFaceBond h y) := by
  have hx := topFaceLineX h x.1 y.1 x.2
  have hy := topFaceLineY h y.1 x.2 y.2
  exact hx.trans hy

private theorem wallFace_to_top (h : Square → ℤ) (x : Square) (i : Fin 2) (z : ℤ)
    (hdis : decide (z < h x) ≠ decide (z < h (squareStep x i))) :
    ∃ y, Relation.ReflTransGen (surfaceStep (sosSpin h))
      (horizontalFaceBond x i z) (verticalFaceBond h y) := by
  let hx := h x
  let hy := h (squareStep x i)
  have hzlo : min hx hy ≤ z := by
    by_cases hxz : z < hx
    · by_cases hyz : z < hy
      · simp [hx, hy, hxz, hyz] at hdis
      · omega
    · by_cases hyz : z < hy
      · omega
      · simp [hx, hy, hxz, hyz] at hdis
  have hzhi : z < max hx hy := by
    by_cases hxz : z < hx
    · by_cases hyz : z < hy
      · simp [hx, hy, hxz, hyz] at hdis
      · omega
    · by_cases hyz : z < hy
      · omega
      · simp [hx, hy, hxz, hyz] at hdis
  have hne : hx ≠ hy := by
    intro heq
    rw [heq] at hzlo hzhi
    simp at hzlo hzhi
    omega
  have hlowToZ := wallPath_low_to h x i hzlo hzhi
  have hlowToHigh := wallPath_low_to_high h x i hne
  have hwallToHigh := (surfacePath_symm hlowToZ).trans hlowToHigh
  by_cases hxy : hx < hy
  · have hxy' : h x < h (squareStep x i) := by simpa [hx, hy] using hxy
    have hhigh := surfaceStep_top_next_high h x i hxy'
    have hwallEq : horizontalFaceBond x i (max hx hy - 1) =
        horizontalFaceBond x i (hy - 1) := by simp [max_eq_right_of_lt hxy]
    rw [hwallEq] at hwallToHigh
    refine ⟨squareStep x i, ?_⟩
    exact hwallToHigh.trans (surfacePath_symm (Relation.ReflTransGen.single hhigh))
  · have hyx : hy < hx := by dsimp [hx, hy] at *; omega
    have hyx' : h (squareStep x i) < h x := by simpa [hx, hy] using hyx
    have hhigh := surfaceStep_top_base_high h x i hyx'
    have hwallEq : horizontalFaceBond x i (max hx hy - 1) =
        horizontalFaceBond x i (hx - 1) := by simp [max_eq_left_of_lt hyx]
    rw [hwallEq] at hwallToHigh
    refine ⟨x, ?_⟩
    exact hwallToHigh.trans (surfacePath_symm (Relation.ReflTransGen.single hhigh))

private theorem surfaceBond_to_top (h : Square → ℤ) (b : Bond)
    (hb : b ∈ disagreementBonds (sosSpin h)) :
    ∃ x, Relation.ReflTransGen (surfaceStep (sosSpin h)) b (verticalFaceBond h x) := by
  rcases b with ⟨c, i⟩
  rcases c with ⟨a, d, z⟩
  fin_cases i
  · have hdis : decide (z < h (a, d)) ≠
        decide (z < h (squareStep (a, d) 0)) := by
      simpa [disagreementBonds, sosSpin, TiltedIsing.unitVec, squareStep] using hb
    obtain ⟨x, hpath⟩ := wallFace_to_top h (a, d) 0 z hdis
    exact ⟨x, by simpa [horizontalFaceBond, axis3] using hpath⟩
  · have hdis : decide (z < h (a, d)) ≠
        decide (z < h (squareStep (a, d) 1)) := by
      simpa [disagreementBonds, sosSpin, TiltedIsing.unitVec, squareStep] using hb
    obtain ⟨x, hpath⟩ := wallFace_to_top h (a, d) 1 z hdis
    exact ⟨x, by simpa [horizontalFaceBond, axis3] using hpath⟩
  · have hdis : decide (z < h (a, d)) ≠ decide (z + 1 < h (a, d)) := by
      simpa [disagreementBonds, sosSpin, TiltedIsing.unitVec] using hb
    have hz : z = h (a, d) - 1 := by
      by_cases hz₀ : z < h (a, d)
      · by_cases hz₁ : z + 1 < h (a, d)
        · simp [hz₀, hz₁] at hdis
        · omega
      · by_cases hz₁ : z + 1 < h (a, d)
        · omega
        · simp [hz₀, hz₁] at hdis
    subst z
    exact ⟨(a, d), by rfl⟩

/-- Every SOS graph configuration satisfies the plane one-step admissibility conditions
(§2.2 [`sec:enumeration`]). -/
theorem admissibleOneStep_sosSpin (h : Square → ℤ) :
    AdmissibleOneStep (sosSpin h) := by
  refine ⟨sosSpin_hasVerticalEnds h, ?_, ?_, ?_⟩
  · intro c hc
    rcases c with ⟨x, y, z⟩
    have hz : z < h (x, y) := of_decide_eq_true (by simpa [sosSpin] using hc)
    refine ⟨(x, y, z), Relation.ReflTransGen.refl, ?_⟩
    refine ⟨(x, y), h (x, y), rfl, rfl, hz, ?_⟩
    intro k hk
    simp [sosSpin, hk]
  · intro c hc
    rcases c with ⟨x, y, z⟩
    have hnot : ¬ z < h (x, y) := of_decide_eq_false (by simpa [sosSpin] using hc)
    have hz : h (x, y) ≤ z := by omega
    refine ⟨(x, y, z), Relation.ReflTransGen.refl, ?_⟩
    refine ⟨(x, y), h (x, y), rfl, rfl, hz, ?_⟩
    intro k hk
    simp [sosSpin, not_lt.mpr hk]
  · intro b b' hb hb'
    obtain ⟨x, hbx⟩ := surfaceBond_to_top h b hb
    obtain ⟨y, hby⟩ := surfaceBond_to_top h b' hb'
    exact hbx.trans ((topFacePath h x y).trans (surfacePath_symm hby))

/-- The SOS spin is an admissible preimage of its height (§2.2 [`sec:enumeration`]). -/
theorem isAdmissiblePreimage_sosSpin (h : Square → ℤ) :
    IsAdmissiblePreimage (sosSpin h) h := by
  refine ⟨admissibleOneStep_sosSpin h, ?_⟩
  intro x
  have hcolumn : fiber 2 (sosSpin h) (x.1, x.2, 0) =
      fun z => decide (z < h x) := by
    funext z
    rfl
  rw [hcolumn]
  exact charge_graphColumn (h x)

private theorem overhangSpin_flat (c : Cube)
    (hc : (c.1, c.2.1) ≠ (0, 0)) :
    overhangSpin c = decide (c.2.2 < 0) := by
  simp [overhangSpin, hc]

private def overhangTopBond (x : Square) : Bond := ((x.1, x.2, -1), 2)

private theorem overhangTop_mem (x : Square) :
    overhangTopBond x ∈ disagreementBonds overhangSpin := by
  change overhangSpin (x.1, x.2, -1) ≠
    overhangSpin ((x.1, x.2, -1) + TiltedIsing.unitVec 2)
  have hnext : (x.1, x.2, -1) + TiltedIsing.unitVec 2 = (x.1, x.2, 0) := by
    simp [TiltedIsing.unitVec]
  rw [hnext]
  by_cases hx : x = (0, 0)
  · have hx' : (x.1, x.2) = (0, 0) := by simpa using hx
    rcases x with ⟨a, b⟩
    simp at hx'
    rcases hx' with ⟨rfl, rfl⟩
    norm_num [overhangSpin, TiltedIsing.unitVec]
  · have hxpair : (x.1, x.2) ≠ (0, 0) := by simpa using hx
    rw [overhangSpin_flat (x.1, x.2, -1) hxpair,
      overhangSpin_flat (x.1, x.2, 0) hxpair]
    norm_num

private theorem overhangTopNeighborPath (x : Square) (i : Fin 2) :
    Relation.ReflTransGen (surfaceStep overhangSpin)
      (overhangTopBond x) (overhangTopBond (squareStep x i)) := by
  have hs : surfaceStep overhangSpin (overhangTopBond x)
      (overhangTopBond (squareStep x i)) := by
    refine ⟨overhangTop_mem x, overhangTop_mem (squareStep x i), ?_⟩
    have hp := plaquette_vertical_neighbor (x.1, x.2, -1) i
    rw [cube_stepSquare] at hp
    simpa [overhangTopBond] using hp
  exact .single hs

private theorem overhangTopPathX (x₁ y₁ x₂ : ℤ) :
    Relation.ReflTransGen (surfaceStep overhangSpin)
      (overhangTopBond (x₁, x₂)) (overhangTopBond (y₁, x₂)) := by
  have hstep (k : ℤ) : Relation.ReflTransGen (surfaceStep overhangSpin)
      (overhangTopBond (k, x₂)) (overhangTopBond (k + 1, x₂)) := by
    simpa [squareStep] using overhangTopNeighborPath (k, x₂) 0
  by_cases hxy : x₁ ≤ y₁
  · exact surfaceLinePathUp (surfaceStep overhangSpin)
      (fun k => overhangTopBond (k, x₂)) hstep x₁ y₁ hxy
  · have hyx : y₁ ≤ x₁ := by omega
    exact surfacePath_symm (surfaceLinePathUp (surfaceStep overhangSpin)
      (fun k => overhangTopBond (k, x₂)) hstep y₁ x₁ hyx)

private theorem overhangTopPathY (x₁ x₂ y₂ : ℤ) :
    Relation.ReflTransGen (surfaceStep overhangSpin)
      (overhangTopBond (x₁, x₂)) (overhangTopBond (x₁, y₂)) := by
  have hstep (k : ℤ) : Relation.ReflTransGen (surfaceStep overhangSpin)
      (overhangTopBond (x₁, k)) (overhangTopBond (x₁, k + 1)) := by
    simpa [squareStep] using overhangTopNeighborPath (x₁, k) 1
  by_cases hxy : x₂ ≤ y₂
  · exact surfaceLinePathUp (surfaceStep overhangSpin)
      (fun k => overhangTopBond (x₁, k)) hstep x₂ y₂ hxy
  · have hyx : y₂ ≤ x₂ := by omega
    exact surfacePath_symm (surfaceLinePathUp (surfaceStep overhangSpin)
      (fun k => overhangTopBond (x₁, k)) hstep y₂ x₂ hyx)

private theorem overhangTopPath (x y : Square) :
    Relation.ReflTransGen (surfaceStep overhangSpin) (overhangTopBond x) (overhangTopBond y) := by
  exact (overhangTopPathX x.1 y.1 x.2).trans (overhangTopPathY y.1 x.2 y.2)

private theorem overhangWall_center_mem (i : Fin 2) (z : ℤ)
    (hz : z = -1 ∨ z = 0) :
    horizontalFaceBond (0, 0) i z ∈ disagreementBonds overhangSpin := by
  rcases hz with hz | hz
  · subst z
    fin_cases i <;>
      norm_num [disagreementBonds, horizontalFaceBond, axis3, squareStep,
        overhangSpin, TiltedIsing.unitVec]
  · subst z
    fin_cases i <;>
      norm_num [disagreementBonds, horizontalFaceBond, axis3, squareStep,
        overhangSpin, TiltedIsing.unitVec]

private theorem overhangHorizontal_classify (q : Square) (i : Fin 2) (z : ℤ)
    (hb : horizontalFaceBond q i z ∈ disagreementBonds overhangSpin) :
    (q = (0, 0) ∨ squareStep q i = (0, 0)) ∧ (z = -1 ∨ z = 0) := by
  rcases q with ⟨a, b⟩
  fin_cases i
  · have hdis : overhangSpin (a, b, z) ≠ overhangSpin (a + 1, b, z) := by
      simpa [disagreementBonds, horizontalFaceBond, axis3, TiltedIsing.unitVec] using hb
    by_cases hleft : (a, b) = (0, 0)
    · have hcoords : a = 0 ∧ b = 0 := by simpa using hleft
      rcases hcoords with ⟨ha0, hb0⟩
      have hright : (a + 1, b) ≠ (0, 0) := by
        intro he
        have hx := congrArg Prod.fst he
        have hy := congrArg Prod.snd he
        simp at hx hy
        omega
      have hprofile : decide (z < -1 ∨ z = 0) ≠ decide (z < 0) := by
        simpa [overhangSpin, hleft, hright] using hdis
      exact ⟨Or.inl (by simpa using hleft), (overhang_diff_flat_iff z).mp hprofile⟩
    · by_cases hright : (a + 1, b) = (0, 0)
      · have hprofile : decide (z < -1 ∨ z = 0) ≠ decide (z < 0) := by
          simpa [overhangSpin, hleft, hright] using hdis.symm
        exact ⟨Or.inr (by simpa [squareStep] using hright),
          (overhang_diff_flat_iff z).mp hprofile⟩
      · have hleftFlat := overhangSpin_flat (a, b, z) hleft
        have hrightFlat := overhangSpin_flat (a + 1, b, z) hright
        exact False.elim (hdis (hleftFlat.trans hrightFlat.symm))
  · have hdis : overhangSpin (a, b, z) ≠ overhangSpin (a, b + 1, z) := by
      simpa [disagreementBonds, horizontalFaceBond, axis3, TiltedIsing.unitVec] using hb
    by_cases hleft : (a, b) = (0, 0)
    · have hcoords : a = 0 ∧ b = 0 := by simpa using hleft
      rcases hcoords with ⟨ha0, hb0⟩
      have hright : (a, b + 1) ≠ (0, 0) := by
        intro he
        have hx := congrArg Prod.fst he
        have hy := congrArg Prod.snd he
        simp at hx hy
        omega
      have hprofile : decide (z < -1 ∨ z = 0) ≠ decide (z < 0) := by
        simpa [overhangSpin, hleft, hright] using hdis
      exact ⟨Or.inl (by simpa using hleft), (overhang_diff_flat_iff z).mp hprofile⟩
    · by_cases hright : (a, b + 1) = (0, 0)
      · have hprofile : decide (z < -1 ∨ z = 0) ≠ decide (z < 0) := by
          simpa [overhangSpin, hleft, hright] using hdis.symm
        exact ⟨Or.inr (by simpa [squareStep] using hright),
          (overhang_diff_flat_iff z).mp hprofile⟩
      · have hleftFlat := overhangSpin_flat (a, b, z) hleft
        have hrightFlat := overhangSpin_flat (a, b + 1, z) hright
        exact False.elim (hdis (hleftFlat.trans hrightFlat.symm))

private theorem overhangWall_to_central (q : Square) (i : Fin 2) (z : ℤ)
    (htouch : q = (0, 0) ∨ squareStep q i = (0, 0))
    (hz : z = -1 ∨ z = 0)
    (hb : horizontalFaceBond q i z ∈ disagreementBonds overhangSpin) :
    Relation.ReflTransGen (surfaceStep overhangSpin)
      (horizontalFaceBond q i z) (overhangTopBond (0, 0)) := by
  rcases htouch with hq | hnext
  · rcases q with ⟨a, b⟩
    have hq' : (a, b) = (0, 0) := by simpa using hq
    have ha : a = 0 := by have h := congrArg Prod.fst hq'; simpa using h
    have hbcoord : b = 0 := by have h := congrArg Prod.snd hq'; simpa using h
    subst a
    subst b
    rcases hz with hz | hz
    · subst z
      have hs : surfaceStep overhangSpin (overhangTopBond (0, 0))
          (horizontalFaceBond (0, 0) i (-1)) := by
        refine ⟨overhangTop_mem (0, 0), hb, ?_⟩
        simpa [overhangTopBond, horizontalFaceBond] using
          plaquette_vertical_horizontal_same (0, 0, -1) i
      exact surfacePath_symm (Relation.ReflTransGen.single hs)
    · subst z
      have hs : surfaceStep overhangSpin (overhangTopBond (0, 0))
          (horizontalFaceBond (0, 0) i 0) := by
        refine ⟨overhangTop_mem (0, 0), hb, ?_⟩
        simpa [overhangTopBond, horizontalFaceBond, TiltedIsing.unitVec] using
          plaquette_vertical_wall_succ (0, 0, -1) i
      exact surfacePath_symm (Relation.ReflTransGen.single hs)
  · rcases q with ⟨a, b⟩
    fin_cases i
    · have hnext' : (a + 1, b) = (0, 0) := by simpa [squareStep] using hnext
      have ha : a = -1 := by have h := congrArg Prod.fst hnext'; simp at h; omega
      have hbcoord : b = 0 := by have h := congrArg Prod.snd hnext'; simp at h; omega
      subst a
      subst b
      rcases hz with hz | hz
      · subst z
        have hs : surfaceStep overhangSpin (overhangTopBond (0, 0))
            (horizontalFaceBond (-1, 0) 0 (-1)) := by
          refine ⟨overhangTop_mem (0, 0), hb, ?_⟩
          simpa [overhangTopBond, horizontalFaceBond, axis3,
            TiltedIsing.unitVec] using
            plaquette_vertical_horizontal_upper (-1, 0, -1) 0
        exact surfacePath_symm (Relation.ReflTransGen.single hs)
      · subst z
        have hs : surfaceStep overhangSpin (overhangTopBond (0, 0))
            (horizontalFaceBond (-1, 0) 0 0) := by
          refine ⟨overhangTop_mem (0, 0), hb, ?_⟩
          simpa [overhangTopBond, horizontalFaceBond, axis3,
            TiltedIsing.unitVec] using
            plaquette_vertical_wall_opposite (-1, 0, -1) 0
        exact surfacePath_symm (Relation.ReflTransGen.single hs)
    · have hnext' : (a, b + 1) = (0, 0) := by simpa [squareStep] using hnext
      have ha : a = 0 := by have h := congrArg Prod.fst hnext'; simp at h; omega
      have hbcoord : b = -1 := by have h := congrArg Prod.snd hnext'; simp at h; omega
      subst a
      subst b
      rcases hz with hz | hz
      · subst z
        have hs : surfaceStep overhangSpin (overhangTopBond (0, 0))
            (horizontalFaceBond (0, -1) 1 (-1)) := by
          refine ⟨overhangTop_mem (0, 0), hb, ?_⟩
          simpa [overhangTopBond, horizontalFaceBond, axis3,
            TiltedIsing.unitVec] using
            plaquette_vertical_horizontal_upper (0, -1, -1) 1
        exact surfacePath_symm (Relation.ReflTransGen.single hs)
      · subst z
        have hs : surfaceStep overhangSpin (overhangTopBond (0, 0))
            (horizontalFaceBond (0, -1) 1 0) := by
          refine ⟨overhangTop_mem (0, 0), hb, ?_⟩
          simpa [overhangTopBond, horizontalFaceBond, axis3,
            TiltedIsing.unitVec] using
            plaquette_vertical_wall_opposite (0, -1, -1) 1
        exact surfacePath_symm (Relation.ReflTransGen.single hs)

private theorem flatVerticalLevel (z : ℤ)
    (hdis : decide (z < 0) ≠ decide (z + 1 < 0)) : z = -1 := by
  by_cases hz : z < 0
  · by_cases hz' : z + 1 < 0
    · simp [hz, hz'] at hdis
    · omega
  · by_cases hz' : z + 1 < 0
    · omega
    · simp [hz, hz'] at hdis

private theorem overhangCenterVertical_to_central (z : ℤ)
    (hz : z = -2 ∨ z = -1 ∨ z = 0)
    (hb : ((0, 0, z), 2) ∈ disagreementBonds overhangSpin) :
    Relation.ReflTransGen (surfaceStep overhangSpin)
      ((0, 0, z), 2) (overhangTopBond (0, 0)) := by
  rcases hz with hz | hz | hz
  · subst z
    have hwall := overhangWall_center_mem 0 (-1) (Or.inl rfl)
    have hs₁ : surfaceStep overhangSpin ((0, 0, -2), 2)
        (horizontalFaceBond (0, 0) 0 (-1)) := by
      refine ⟨hb, hwall, ?_⟩
      simpa [horizontalFaceBond, axis3, TiltedIsing.unitVec] using
        plaquette_vertical_wall_succ (0, 0, -2) 0
    have hs₂ : surfaceStep overhangSpin (overhangTopBond (0, 0))
        (horizontalFaceBond (0, 0) 0 (-1)) := by
      refine ⟨overhangTop_mem (0, 0), hwall, ?_⟩
      simpa [overhangTopBond, horizontalFaceBond] using
        plaquette_vertical_horizontal_same (0, 0, -1) 0
    exact (Relation.ReflTransGen.single hs₁).trans
      (surfacePath_symm (Relation.ReflTransGen.single hs₂))
  · subst z
    rfl
  · subst z
    have hwall := overhangWall_center_mem 0 0 (Or.inr rfl)
    have hs₁ : surfaceStep overhangSpin ((0, 0, 0), 2)
        (horizontalFaceBond (0, 0) 0 0) := by
      refine ⟨hb, hwall, ?_⟩
      simpa [horizontalFaceBond] using
        plaquette_vertical_horizontal_same (0, 0, 0) 0
    have hs₂ : surfaceStep overhangSpin (overhangTopBond (0, 0))
        (horizontalFaceBond (0, 0) 0 0) := by
      refine ⟨overhangTop_mem (0, 0), hwall, ?_⟩
      simpa [overhangTopBond, horizontalFaceBond, TiltedIsing.unitVec] using
        plaquette_vertical_wall_succ (0, 0, -1) 0
    exact (Relation.ReflTransGen.single hs₁).trans
      (surfacePath_symm (Relation.ReflTransGen.single hs₂))

private theorem overhangSurfaceBond_to_central (b : Bond)
    (hb : b ∈ disagreementBonds overhangSpin) :
    Relation.ReflTransGen (surfaceStep overhangSpin) b (overhangTopBond (0, 0)) := by
  rcases b with ⟨c, i⟩
  rcases c with ⟨a, d, z⟩
  fin_cases i
  · have hwall : horizontalFaceBond (a, d) 0 z ∈ disagreementBonds overhangSpin := by
      simpa [horizontalFaceBond, axis3] using hb
    obtain ⟨htouch, hlevel⟩ := overhangHorizontal_classify (a, d) 0 z hwall
    simpa [horizontalFaceBond, axis3] using
      overhangWall_to_central (a, d) 0 z htouch hlevel hwall
  · have hwall : horizontalFaceBond (a, d) 1 z ∈ disagreementBonds overhangSpin := by
      simpa [horizontalFaceBond, axis3] using hb
    obtain ⟨htouch, hlevel⟩ := overhangHorizontal_classify (a, d) 1 z hwall
    simpa [horizontalFaceBond, axis3] using
      overhangWall_to_central (a, d) 1 z htouch hlevel hwall
  · have hdis : overhangSpin (a, d, z) ≠ overhangSpin (a, d, z + 1) := by
      simpa [disagreementBonds, TiltedIsing.unitVec] using hb
    by_cases hcenter : (a, d) = (0, 0)
    · have ha : a = 0 := by have h := congrArg Prod.fst hcenter; simpa using h
      have hd : d = 0 := by have h := congrArg Prod.snd hcenter; simpa using h
      subst a
      subst d
      have hlevels : decide (z < -1 ∨ z = 0) ≠
          decide (z + 1 < -1 ∨ z + 1 = 0) := by
        simpa [overhangSpin] using hdis
      exact overhangCenterVertical_to_central z
        (overhang_vertical_levels z hlevels) (by simpa using hb)
    · have hflat : decide (z < 0) ≠ decide (z + 1 < 0) := by
        rw [overhangSpin_flat (a, d, z) hcenter,
          overhangSpin_flat (a, d, z + 1) hcenter] at hdis
        exact hdis
      have hz : z = -1 := flatVerticalLevel z hflat
      subst z
      simpa [overhangTopBond] using overhangTopPath (a, d) (0, 0)

private theorem overhangSpin_hasVerticalEnds : HasVerticalEnds overhangSpin := by
  intro x
  rcases x with ⟨a, b⟩
  by_cases hc : (a, b) = (0, 0)
  · have ha : a = 0 := by have h := congrArg Prod.fst hc; simpa using h
    have hb : b = 0 := by have h := congrArg Prod.snd hc; simpa using h
    subst a
    subst b
    change HasEnds (fun z => decide (z < -1 ∨ z = 0))
    constructor
    · refine ⟨-1, ?_⟩
      intro z hz
      simp [hz]
    · refine ⟨1, ?_⟩
      intro z hz
      have hlt : ¬ z < -1 := by omega
      have hzero : z ≠ 0 := by omega
      simp [hlt, hzero]
  · have hcol : column overhangSpin (a, b) = fun z => decide (z < 0) := by
      funext z
      simp [column, fiber, setCubeCoord, overhangSpin_flat (a, b, z) hc]
    rw [hcol]
    constructor
    · refine ⟨0, ?_⟩
      intro z hz
      simp [hz]
    · refine ⟨0, ?_⟩
      intro z hz
      simp [not_lt.mpr hz]

/-- The explicit overhang configuration satisfies the plane one-step admissibility conditions. -/
theorem admissibleOneStep_overhangSpin : AdmissibleOneStep overhangSpin := by
  refine ⟨overhangSpin_hasVerticalEnds, ?_, ?_, ?_⟩
  · intro c hc
    rcases c with ⟨x, y, z⟩
    by_cases hcenter : (x, y) = (0, 0)
    · have hx : x = 0 := by have h := congrArg Prod.fst hcenter; simpa using h
      have hy : y = 0 := by have h := congrArg Prod.snd hcenter; simpa using h
      subst x
      subst y
      have hprof : z < -1 ∨ z = 0 := of_decide_eq_true (by
        simpa [overhangSpin] using hc)
      rcases hprof with hz | hz
      · refine ⟨(0, 0, z), Relation.ReflTransGen.refl, ?_⟩
        refine ⟨(0, 0), -1, rfl, rfl, hz, ?_⟩
        intro k hk
        simp [overhangSpin, hk]
      · subst z
        refine ⟨(1, 0, -1), ?_, ?_⟩
        · apply Relation.ReflTransGen.single
          refine ⟨by norm_num [overhangSpin], by norm_num [overhangSpin], ?_⟩
          norm_num [TiltedIsing.StarAdj]
        · refine ⟨(1, 0), 0, rfl, rfl, by norm_num, ?_⟩
          intro k hk
          simp [overhangSpin, hk]
    · have hflat := overhangSpin_flat (x, y, z) hcenter
      have hz : z < 0 := of_decide_eq_true (by simpa [hflat] using hc)
      refine ⟨(x, y, z), Relation.ReflTransGen.refl, ?_⟩
      refine ⟨(x, y), 0, rfl, rfl, hz, ?_⟩
      intro k hk
      simp [overhangSpin_flat (x, y, k) hcenter, hk]
  · intro c hc
    rcases c with ⟨x, y, z⟩
    by_cases hcenter : (x, y) = (0, 0)
    · have hx : x = 0 := by have h := congrArg Prod.fst hcenter; simpa using h
      have hy : y = 0 := by have h := congrArg Prod.snd hcenter; simpa using h
      subst x
      subst y
      have hprof : ¬ (z < -1 ∨ z = 0) := of_decide_eq_false (by
        simpa [overhangSpin] using hc)
      have hcases : z = -1 ∨ 1 ≤ z := by omega
      rcases hcases with hz | hz
      · subst z
        refine ⟨(1, 0, 0), ?_, ?_⟩
        · apply Relation.ReflTransGen.single
          refine ⟨by norm_num [overhangSpin], by norm_num [overhangSpin], ?_⟩
          norm_num [TiltedIsing.StarAdj]
        · refine ⟨(1, 0), 0, rfl, rfl, by norm_num, ?_⟩
          intro k hk
          simp [overhangSpin, hk]
      · refine ⟨(0, 0, z), Relation.ReflTransGen.refl, ?_⟩
        refine ⟨(0, 0), 1, rfl, rfl, hz, ?_⟩
        intro k hk
        simp [overhangSpin] <;> omega
    · have hflat := overhangSpin_flat (x, y, z) hcenter
      have hz : 0 ≤ z := by
        have hdec : decide (z < 0) = false := by simpa [hflat] using hc
        exact le_of_not_gt (of_decide_eq_false hdec)
      refine ⟨(x, y, z), Relation.ReflTransGen.refl, ?_⟩
      refine ⟨(x, y), 0, rfl, rfl, hz, ?_⟩
      intro k hk
      simp [overhangSpin_flat (x, y, k) hcenter, not_lt.mpr hk]
  · intro b b' hb hb'
    exact (overhangSurfaceBond_to_central b hb).trans
      (surfacePath_symm (overhangSurfaceBond_to_central b' hb'))

/-- The overhang configuration is an admissible preimage of the flat height zero. -/
theorem isAdmissiblePreimage_overhangSpin :
    IsAdmissiblePreimage overhangSpin (fun _ : Square => 0) := by
  refine ⟨admissibleOneStep_overhangSpin, ?_⟩
  intro x
  by_cases hc : x = (0, 0)
  · have hx : x.1 = 0 := by have h := congrArg Prod.fst hc; simpa using h
    have hy : x.2 = 0 := by have h := congrArg Prod.snd hc; simpa using h
    rcases x with ⟨a, b⟩
    simp at hx hy
    subst a
    subst b
    exact overhangCharge_center
  · have hcol : column overhangSpin x = fun z => decide (z < 0) := by
      funext z
      simp [column, fiber, setCubeCoord, overhangSpin_flat (x.1, x.2, z) hc]
    change charge (column overhangSpin x) = 0
    rw [hcol]
    exact charge_graphColumn 0

/-- The overhang has three dots in its exceptional column, so its defect support is nonempty. -/
theorem overhangSpin_defectSupport_nonempty :
    (defectSupport overhangSpin).Nonempty := by
  refine ⟨(0, 0), ?_⟩
  change 1 < dots overhangSpin (0, 0)
  rw [overhangSpin_dots_center]
  norm_num

end TiltedIsing.Impl.Tetris

end
