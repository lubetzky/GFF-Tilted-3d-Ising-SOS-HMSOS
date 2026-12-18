-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityPlanarChart

/-! # A nonempty lozenge has a uniformly positive flat diameter

The proof of Lemma 4.10 [`lem:periodic-locality`] uses whole closed lozenges. Their positive width absorbs
fixed support collars under the small-diameter hypothesis, without adding
a lower bound on the periods. We use a length-1/20 segment of a unit face.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section

/-- A short nontrivial pair cannot be shortened by a physical diagonal
period, even on the smallest positive-period torus. -/
theorem flatWithin_shortPair_lower {n Θ₁ Θ₂ : ℕ+}
    (p q : DiagonalPoint) (D : ℝ)
    (hlo : 1/40 ≤ periodDistance true q p)
    (hhi : periodDistance true q p ≤ 1/10)
    (hD : FlatWithin n Θ₁ Θ₂
      (flatTorusProjection n Θ₁ Θ₂ q) (flatTorusProjection n Θ₁ Θ₂ p) D) :
    1/40 ≤ D := by
  by_contra hnot
  have hsmall : D < 1/40 := lt_of_not_ge hnot
  obtain ⟨u, hu, hud⟩ := flatWithin_representative n Θ₁ Θ₂ p hD
  have hn : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  have hinj := flatTorus_injectiveOn_ball n Θ₁ Θ₂ p (1/10) (by linarith)
  have he : u = q := hinj (by dsimp; linarith) hhi hu
  subst u
  linarith

/-- A short tangential segment of every closed unit face has diagonal
length between 1/40 and 1/10, uniformly over its position and normal. -/
theorem cubeFace_exists_shortPair (c : Cube) (i : Fin 3) :
    ∃ x y : Fin 3 → ℝ, OnCubeFace c i x ∧ OnCubeFace c i y ∧
      1/40 ≤ periodDistance true (diagonalCoordinates y) (diagonalCoordinates x) ∧
      periodDistance true (diagonalCoordinates y) (diagonalCoordinates x) ≤ 1/10 := by
  let j : Fin 3 := if i = 0 then 1 else 0
  have hji : j ≠ i := by fin_cases i <;> norm_num [j]
  let x : Fin 3 → ℝ := fun k => (cubeCoord c k : ℝ) + if k = i then 1/2 else 0
  let y : Fin 3 → ℝ := fun k => x k + if k = j then 1/20 else 0
  have hx : OnCubeFace c i x := by
    constructor
    · simp [x]
    · intro k hk
      simp [x, hk]
  have hy : OnCubeFace c i y := by
    constructor
    · simp [y, x, Ne.symm hji]
    · intro k hk
      dsimp [y, x]
      rw [if_neg hk]
      split_ifs <;> norm_num
  have hd : periodDistance true (diagonalCoordinates y) (diagonalCoordinates x) =
      Real.sqrt (1/600) := by
    unfold periodDistance triangularDistanceSq diagonalCoordinates
    congr 1
    fin_cases i <;> norm_num [x,y,j]
  refine ⟨x,y,hx,hy,?_,?_⟩ <;> rw [hd]
  · have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1/600 by norm_num)
    have hn := Real.sqrt_nonneg (1/600 : ℝ)
    nlinarith
  · have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1/600 by norm_num)
    have hn := Real.sqrt_nonneg (1/600 : ℝ)
    nlinarith

/-- The flat diameter of a nonempty source pattern controls a fixed unit
width. Nonemptiness here means a point in its covered whole-face region. -/
theorem torusSurfacePatternRegion_diameter_lower {n Θ₁ Θ₂ : ℕ+}
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (P : TorusSurfacePattern M) (D : ℝ)
    (hP : (torusSurfacePatternRegion M P).Nonempty)
    (hD : HasFlatDiameter n Θ₁ Θ₂ (torusSurfacePatternRegion M P) D) :
    1/40 ≤ D := by
  obtain ⟨z,p,w,ht,_,_⟩ := hP
  obtain ⟨x,y,hx,hy,hlo,hhi⟩ := cubeFace_exists_shortPair
    (matchingFaceCube M p) (M.val (blackVertex p))
  have hxP : surfaceTorusProjection n Θ₁ Θ₂ x ∈ torusSurfacePatternRegion M P :=
    ⟨p,x,ht,hx,rfl⟩
  have hyP : surfaceTorusProjection n Θ₁ Θ₂ y ∈ torusSurfacePatternRegion M P :=
    ⟨p,y,ht,hy,rfl⟩
  exact flatWithin_shortPair_lower _ _ D hlo hhi (hD _ hyP _ hxP)

end
end TiltedIsing.Impl.RG

