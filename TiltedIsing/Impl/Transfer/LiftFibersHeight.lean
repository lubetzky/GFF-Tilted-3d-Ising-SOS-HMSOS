-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LiftMeanSlope
public import TiltedIsing.Impl.Tetris.SortingPeriodic
public import TiltedIsing.Impl.Lozenge.PlaneFlip

import Mathlib.Tactic

/-!
# Deterministic fiber conclusions from a sublinear lift

Conditional deterministic helpers for the proof of Lemma 6.5 [`lem:positive-density-proper-lift`]. The probabilistic sublinear-growth step is not proved
here. The pathwise estimate is written in the equivalent `Cε + ε |t|` form, using the max norm
on the difference-coordinate chart.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris

/-- Radius in the difference-coordinate chart, using the equivalent max norm. -/
def diagonalRadius (t : DiagonalPoint) : ℝ := max |t.1| |t.2|

/-- Remainder after subtracting the source mean slope `(-ρ₁,-ρ₂)`. -/
def diagonalLiftRemainder (f : DiagonalPoint → ℝ) (ρ₁ ρ₂ : ℝ)
    (t : DiagonalPoint) : ℝ := f t + ρ₁ * t.1 + ρ₂ * t.2

/-- Pathwise uniform sublinearity on max-norm balls, the source's `sup_{|t|≤R} |f(t)-m⋅t|=o(R)`
hypothesis written with explicit quantifiers. -/
def LiftHasSublinearRemainder (f : DiagonalPoint → ℝ) (ρ₁ ρ₂ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
    ∀ R : ℝ, R₀ ≤ R → ∀ t, diagonalRadius t ≤ R →
      |diagonalLiftRemainder f ρ₁ ρ₂ t| ≤ ε * R

private theorem liftSublinear_globalBound (f : DiagonalPoint → ℝ) (ρ₁ ρ₂ : ℝ)
    (hsub : LiftHasSublinearRemainder f ρ₁ ρ₂) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t, |diagonalLiftRemainder f ρ₁ ρ₂ t| ≤ C + ε * diagonalRadius t := by
  obtain ⟨R₀, hR₀, huniform⟩ := hsub ε hε
  refine ⟨ε * R₀, mul_nonneg hε.le (by linarith), ?_⟩
  intro t
  let R := max R₀ (diagonalRadius t)
  have hR₀R : R₀ ≤ R := le_max_left _ _
  have hradR : diagonalRadius t ≤ R := le_max_right _ _
  have hrad : 0 ≤ diagonalRadius t := by
    unfold diagonalRadius
    positivity
  have hsum : R ≤ R₀ + diagonalRadius t := by
    dsimp [R]
    apply max_le <;> linarith
  calc
    |diagonalLiftRemainder f ρ₁ ρ₂ t| ≤ ε * R := huniform R hR₀R t hradR
    _ ≤ ε * (R₀ + diagonalRadius t) :=
      mul_le_mul_of_nonneg_left hsum hε.le
    _ = ε * R₀ + ε * diagonalRadius t := by ring

private def realDiagonalOfCube (c : ℤ × ℤ × ℤ) : DiagonalPoint :=
  (((c.1 - c.2.2 : ℤ) : ℝ), ((c.2.1 - c.2.2 : ℤ) : ℝ))

private def lineCube (c : ℤ × ℤ × ℤ) (i : Fin 3) (z : ℤ) : ℤ × ℤ × ℤ :=
  setCubeCoord c i z

private def cubeRadius (c : ℤ × ℤ × ℤ) : ℝ :=
  max (max |(c.1 : ℝ)| |(c.2.1 : ℝ)|) |(c.2.2 : ℝ)|

private def linearLiftPlane (ρ : Fin 3 → ℝ) (c : ℤ × ℤ × ℤ) : ℝ :=
  ∑ i : Fin 3, ρ i * (cubeCoord c i : ℝ)

private def signedLiftHeight (f : DiagonalPoint → ℝ) (c : ℤ × ℤ × ℤ) : ℝ :=
  (c.2.2 : ℝ) - f (realDiagonalOfCube c)

private theorem abs_sub_le_of_abs_le {x y a b : ℝ}
    (hx : |x| ≤ a) (hy : |y| ≤ b) : |x - y| ≤ a + b := by
  rw [abs_le]
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  constructor <;> linarith

private theorem realInt_sub_abs_le (a b : ℤ) :
    |((a - b : ℤ) : ℝ)| ≤ |(a : ℝ)| + |(b : ℝ)| := by
  rw [Int.cast_sub]
  calc
    |(a : ℝ) - (b : ℝ)| = |(a : ℝ) + (-(b : ℝ))| := by ring_nf
    _ ≤ |(a : ℝ)| + |-(b : ℝ)| := abs_add_le _ _
    _ = |(a : ℝ)| + |(b : ℝ)| := by rw [abs_neg]

private theorem cubeRadius_line_le (c : ℤ × ℤ × ℤ) (i : Fin 3) (z : ℤ) :
    cubeRadius (lineCube c i z) ≤ |(z : ℝ)| +
      max (max |(c.1 : ℝ)| |(c.2.1 : ℝ)|) |(c.2.2 : ℝ)| := by
  have hB : 0 ≤ cubeRadius c := by unfold cubeRadius; positivity
  have hZ : 0 ≤ |(z : ℝ)| := abs_nonneg _
  have h1 : |(c.1 : ℝ)| ≤ cubeRadius c := by
    unfold cubeRadius
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : |(c.2.1 : ℝ)| ≤ cubeRadius c := by
    unfold cubeRadius
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : |(c.2.2 : ℝ)| ≤ cubeRadius c := by
    unfold cubeRadius
    exact le_max_right _ _
  fin_cases i
  · change max (max |(z : ℝ)| |(c.2.1 : ℝ)|) |(c.2.2 : ℝ)| ≤ _
    apply max_le
    · apply max_le
      · exact le_add_of_nonneg_right hB
      · exact h2.trans (le_add_of_nonneg_left hZ)
    · exact h3.trans (le_add_of_nonneg_left hZ)
  · change max (max |(c.1 : ℝ)| |(z : ℝ)|) |(c.2.2 : ℝ)| ≤ _
    apply max_le
    · apply max_le
      · exact h1.trans (le_add_of_nonneg_left hZ)
      · exact le_add_of_nonneg_right hB
    · exact h3.trans (le_add_of_nonneg_left hZ)
  · change max (max |(c.1 : ℝ)| |(c.2.1 : ℝ)|) |(z : ℝ)| ≤ _
    apply max_le
    · apply max_le
      · exact h1.trans (le_add_of_nonneg_left hZ)
      · exact h2.trans (le_add_of_nonneg_left hZ)
    · exact le_add_of_nonneg_right hB

private theorem diagonalRadius_cube_le (c : ℤ × ℤ × ℤ) :
    diagonalRadius (realDiagonalOfCube c) ≤ 2 * cubeRadius c := by
  unfold diagonalRadius realDiagonalOfCube cubeRadius
  apply max_le
  · have h := realInt_sub_abs_le c.1 c.2.2
    have h1 : |(c.1 : ℝ)| ≤ max (max |(c.1 : ℝ)| |(c.2.1 : ℝ)|) |(c.2.2 : ℝ)| := by
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    have h3 : |(c.2.2 : ℝ)| ≤ max (max |(c.1 : ℝ)| |(c.2.1 : ℝ)|) |(c.2.2 : ℝ)| := by
      exact le_max_right _ _
    nlinarith
  · have h := realInt_sub_abs_le c.2.1 c.2.2
    have h2 : |(c.2.1 : ℝ)| ≤ max (max |(c.1 : ℝ)| |(c.2.1 : ℝ)|) |(c.2.2 : ℝ)| := by
      exact le_trans (le_max_right _ _) (le_max_left _ _)
    have h3 : |(c.2.2 : ℝ)| ≤ max (max |(c.1 : ℝ)| |(c.2.1 : ℝ)|) |(c.2.2 : ℝ)| := by
      exact le_max_right _ _
    nlinarith

private theorem linearLiftPlane_line (ρ : Fin 3 → ℝ) (c : ℤ × ℤ × ℤ)
    (i : Fin 3) (z : ℤ) :
    linearLiftPlane ρ (lineCube c i z) =
      ρ i * (z : ℝ) + (linearLiftPlane ρ c - ρ i * (cubeCoord c i : ℝ)) := by
  fin_cases i <;>
    simp [linearLiftPlane, lineCube, setCubeCoord, cubeCoord,
      Fin.sum_univ_succ] <;> ring

private theorem signedLiftHeight_eq_plane_sub_remainder
    (f : DiagonalPoint → ℝ) (ρ : Fin 3 → ℝ)
    (hρ : ∑ i : Fin 3, ρ i = 1) (c : ℤ × ℤ × ℤ) :
    signedLiftHeight f c = linearLiftPlane ρ c -
      diagonalLiftRemainder f (ρ 0) (ρ 1) (realDiagonalOfCube c) := by
  have hs : ρ 0 + ρ 1 + ρ 2 = 1 := by
    calc
      ρ 0 + ρ 1 + ρ 2 = ρ 0 + (ρ 1 + ρ 2) := by ring
      _ = 1 := by
        have hρ' : ρ 0 + (ρ 1 + ρ 2) = 1 := by
          simpa [Fin.sum_univ_succ] using hρ
        exact hρ'
  change (c.2.2 : ℝ) - f (realDiagonalOfCube c) = _
  unfold realDiagonalOfCube diagonalLiftRemainder linearLiftPlane
  simp only [Fin.sum_univ_succ]
  dsimp [cubeCoord]
  rw [show ρ 2 = 1 - ρ 0 - ρ 1 by linarith [hs]]
  push_cast
  ring_nf

private theorem signedPlaneError_of_sublinear
    (M : PlaneHoneycombMatching) (ρ : Fin 3 → ℝ)
    (hρsum : ∑ i : Fin 3, ρ i = 1)
    (hsub : LiftHasSublinearRemainder (diagonalLiftHeight M) (ρ 0) (ρ 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ c, |signedLiftHeight (diagonalLiftHeight M) c - linearLiftPlane ρ c| ≤
        C + ε * cubeRadius c := by
  intro ε hε
  obtain ⟨C, hC, hdev⟩ := liftSublinear_globalBound
    (diagonalLiftHeight M) (ρ 0) (ρ 1) hsub
    (ε / 2) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro c
  have hId := signedLiftHeight_eq_plane_sub_remainder
    (diagonalLiftHeight M) ρ hρsum c
  have hrem := hdev (realDiagonalOfCube c)
  have hrad := diagonalRadius_cube_le c
  have hdiff : signedLiftHeight (diagonalLiftHeight M) c - linearLiftPlane ρ c =
      -diagonalLiftRemainder (diagonalLiftHeight M) (ρ 0) (ρ 1)
        (realDiagonalOfCube c) := by rw [hId]; ring
  rw [hdiff, abs_neg]
  have hmul := mul_le_mul_of_nonneg_left hrad (by positivity : 0 ≤ ε / 2)
  nlinarith

private theorem planeError_on_line
    (M : PlaneHoneycombMatching) (ρ : Fin 3 → ℝ)
    (hρsum : ∑ i : Fin 3, ρ i = 1)
    (hsub : LiftHasSublinearRemainder (diagonalLiftHeight M) (ρ 0) (ρ 1))
    (ε : ℝ) (hε : 0 < ε) (c : ℤ × ℤ × ℤ) (i : Fin 3) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℤ,
      |signedLiftHeight (diagonalLiftHeight M) (lineCube c i z) - ρ i * (z : ℝ)| ≤
        A + ε * |(z : ℝ)| := by
  obtain ⟨C, hC, hbound⟩ := signedPlaneError_of_sublinear M ρ hρsum hsub ε hε
  let B := cubeRadius c
  let K := linearLiftPlane ρ c - ρ i * (cubeCoord c i : ℝ)
  let A := |K| + C + ε * B
  have hA : 0 ≤ A := by
    have hB : 0 ≤ B := by dsimp [B, cubeRadius]; positivity
    dsimp [A]
    nlinarith [abs_nonneg K, mul_nonneg hε.le hB]
  refine ⟨A, hA, ?_⟩
  intro z
  have herror := hbound (lineCube c i z)
  have hrad := cubeRadius_line_le c i z
  have hlin := linearLiftPlane_line ρ c i z
  have htriangle :
      |signedLiftHeight (diagonalLiftHeight M) (lineCube c i z) - ρ i * (z : ℝ)| ≤
        |signedLiftHeight (diagonalLiftHeight M) (lineCube c i z) -
          linearLiftPlane ρ (lineCube c i z)| +
        |linearLiftPlane ρ (lineCube c i z) - ρ i * (z : ℝ)| := by
    calc
      |signedLiftHeight (diagonalLiftHeight M) (lineCube c i z) - ρ i * (z : ℝ)| =
          |(signedLiftHeight (diagonalLiftHeight M) (lineCube c i z) -
              linearLiftPlane ρ (lineCube c i z)) +
            (linearLiftPlane ρ (lineCube c i z) - ρ i * (z : ℝ))| := by congr 1 <;> ring
      _ ≤ _ := abs_add_le _ _
  have hrad' : cubeRadius (lineCube c i z) ≤ |(z : ℝ)| + B := by
    simpa [cubeRadius, B] using hrad
  have hmul := mul_le_mul_of_nonneg_left hrad' (le_of_lt hε)
  have hK : |linearLiftPlane ρ (lineCube c i z) - ρ i * (z : ℝ)| ≤ |K| := by
    calc
      |linearLiftPlane ρ (lineCube c i z) - ρ i * (z : ℝ)| = |K| := by
        rw [hlin]
        congr 1
        dsimp [K]
        ring
      _ ≤ |K| := le_rfl
  have hbound' :
      |signedLiftHeight (diagonalLiftHeight M) (lineCube c i z) -
          linearLiftPlane ρ (lineCube c i z)| ≤ C + ε * (|(z : ℝ)| + B) := by
    nlinarith [herror, hmul]
  calc
    |signedLiftHeight (diagonalLiftHeight M) (lineCube c i z) - ρ i * (z : ℝ)| ≤
        |signedLiftHeight (diagonalLiftHeight M) (lineCube c i z) -
          linearLiftPlane ρ (lineCube c i z)| +
        |linearLiftPlane ρ (lineCube c i z) - ρ i * (z : ℝ)| := htriangle
    _ ≤ C + ε * (|(z : ℝ)| + B) + |K| := add_le_add hbound' hK
    _ = A + ε * |(z : ℝ)| := by dsimp [A, B]; ring

private theorem signedLiftHeight_has_opposite_tails
    (M : PlaneHoneycombMatching) (ρ : Fin 3 → ℝ)
    (hρsum : ∑ i : Fin 3, ρ i = 1) (hρpos : ∀ i, 0 < ρ i)
    (hsub : LiftHasSublinearRemainder (diagonalLiftHeight M) (ρ 0) (ρ 1))
    (c : ℤ × ℤ × ℤ) (i : Fin 3) :
    ∃ L R : ℤ, (∀ z < L, signedLiftHeight (diagonalLiftHeight M)
        (lineCube c i z) < 0) ∧
      (∀ z ≥ R, 0 < signedLiftHeight (diagonalLiftHeight M) (lineCube c i z)) := by
  let ε := ρ i / 2
  have hε : 0 < ε := by dsimp [ε]; linarith [hρpos i]
  obtain ⟨A, hA, herr⟩ := planeError_on_line M ρ hρsum hsub ε hε c i
  have hε' : 0 < ρ i / 2 := by linarith [hρpos i]
  obtain ⟨N, hN⟩ := exists_nat_gt (A / (ρ i / 2) + 1)
  have hNcast : A / (ρ i / 2) + 1 < (N : ℝ) := by exact_mod_cast hN
  have hlargeN : A < (ρ i / 2) * (N : ℝ) := by
    have hdiv : A / (ρ i / 2) < (N : ℝ) := by linarith [hNcast]
    have hmul := (div_lt_iff₀ hε').mp hdiv
    nlinarith [hmul]
  have hpos : ∀ z : ℤ, (N : ℤ) ≤ z →
      0 < signedLiftHeight (diagonalLiftHeight M) (lineCube c i z) := by
    intro z hz
    have hzR : (N : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have hz0 : 0 ≤ (z : ℝ) := by linarith
    have hzabs : |(z : ℝ)| = (z : ℝ) := abs_of_nonneg hz0
    have he := abs_le.mp (herr z)
    have hEps : ε = ρ i / 2 := rfl
    rw [hEps, hzabs] at he
    have hmul := mul_le_mul_of_nonneg_left hzR (le_of_lt hε')
    have hlarge : A < (ρ i / 2) * (z : ℝ) := lt_of_lt_of_le hlargeN hmul
    nlinarith [he.1, hlarge]
  have hneg : ∀ z : ℤ, z ≤ -(N : ℤ) →
      signedLiftHeight (diagonalLiftHeight M) (lineCube c i z) < 0 := by
    intro z hz
    have hzR : (z : ℝ) ≤ -(N : ℝ) := by exact_mod_cast hz
    have hz0 : (z : ℝ) ≤ 0 := by linarith
    have hzabs : |(z : ℝ)| = -(z : ℝ) := abs_of_nonpos hz0
    have he := abs_le.mp (herr z)
    have hEps : ε = ρ i / 2 := rfl
    rw [hEps, hzabs] at he
    have hnegN : (N : ℝ) ≤ -(z : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hnegN (le_of_lt hε')
    have hlarge : A < (ρ i / 2) * (-(z : ℝ)) := lt_of_lt_of_le hlargeN hmul
    nlinarith [he.2, hlarge]
  refine ⟨-(N : ℤ), N, ?_, ?_⟩
  · intro z hz
    exact hneg z (by omega)
  · intro z hz
    exact hpos z hz

private theorem matchingSurface_true_iff_signed
    (M : PlaneHoneycombMatching) (c : ℤ × ℤ × ℤ) :
    matchingSurface M c = true ↔
      signedLiftHeight (diagonalLiftHeight M) c ≤ 0 := by
  change decide (c.2.2 ≤ matchingHeight M (diagProj c)) = true ↔ _
  rw [decide_eq_true_eq]
  have hi := diagonalLiftHeight_integer M (diagProj c)
  have hc : diagonalPointOfHexCoord (diagProj c) = realDiagonalOfCube c := by
    ext <;> simp [diagonalPointOfHexCoord, realDiagonalOfCube, diagProj] <;>
      push_cast <;> ring
  have hcast : (c.2.2 : ℤ) ≤ matchingHeight M (diagProj c) ↔
      (c.2.2 : ℝ) ≤ diagonalLiftHeight M (realDiagonalOfCube c) := by
    calc
      (c.2.2 : ℤ) ≤ matchingHeight M (diagProj c) ↔
          (c.2.2 : ℝ) ≤ (matchingHeight M (diagProj c) : ℝ) := by exact_mod_cast Iff.rfl
      _ ↔ (c.2.2 : ℝ) ≤ diagonalLiftHeight M
          (diagonalPointOfHexCoord (diagProj c)) := by rw [hi]
      _ ↔ (c.2.2 : ℝ) ≤ diagonalLiftHeight M (realDiagonalOfCube c) := by rw [hc]
  rw [hcast]
  simp only [signedLiftHeight]
  constructor <;> intro h <;> linarith

private theorem matchingSurface_antitoneIn
    (M : PlaneHoneycombMatching) (i : Fin 3) :
    AntitoneIn i (matchingSurface M) := by
  intro c
  have hmono := matchingSurface_monotone M
  by_cases htop : matchingSurface M (stepCube c i) = true
  · have hdown := hmono (stepCube c i) i (by simpa using htop)
    have hcoord : stepCube c i - TiltedIsing.unitVec i = c := by
      rcases c with ⟨x, y, z⟩
      fin_cases i <;>
        simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec,
          Prod.mk_sub_mk]
    rw [hcoord] at hdown
    simp [htop, hdown]
  · cases hval : matchingSurface M (stepCube c i) with
    | false => simp
    | true => exact False.elim (htop hval)

private theorem fiber_antitone_of_antitoneIn
    (σ : ℤ × ℤ × ℤ → Bool) (i : Fin 3) (c : ℤ × ℤ × ℤ)
    (h : AntitoneIn i σ) : Antitone (fiber i σ c) := by
  apply antitone_int_of_succ_le
  intro z
  have hz := h (setCubeCoord c i z)
  fin_cases i <;>
    simpa [fiber, setCubeCoord, cubeCoord, stepCube, AntitoneIn] using hz

private theorem graph_of_vertical_order
    (σ : ℤ × ℤ × ℤ → Bool) (he : HasFiberEnds 2 σ)
    (hm : AntitoneIn 2 σ) : IsGraphConfiguration σ := by
  intro x z
  let ω := fiber 2 σ (x.1, x.2, 0)
  have hω : HasEnds ω := he _
  have ha : Antitone ω := antitone_int_of_succ_le (f := ω) (by
    intro k
    exact hm (x.1, x.2, k))
  have h := congrFun (sorted_unique ω hω ω hω ha rfl) z
  have hc : charge ω = TiltedIsing.columnHeight σ x :=
    charge_column_eq_columnHeight σ x
  simpa [ω, fiber, setCubeCoord, sorted, hc] using h

/-- All coordinate fibers have a single threshold transition when their configuration is
antitone. The ends hypothesis is exactly the conditional conclusion supplied above. -/
theorem matchingSurface_singleTransition_of_fiberEnds
    (M : PlaneHoneycombMatching) (hends : ∀ i, HasFiberEnds i (matchingSurface M)) :
    ∀ i c, ∃ h : ℤ, ∀ z : ℤ,
      fiber i (matchingSurface M) c z = decide (z < h) := by
  intro i c
  let ω := fiber i (matchingSurface M) c
  have hω : HasEnds ω := hends i c
  have ha : Antitone ω := by
    simpa [ω] using fiber_antitone_of_antitoneIn (matchingSurface M) i c
      (matchingSurface_antitoneIn M i)
  refine ⟨charge ω, ?_⟩
  intro z
  have heq := congrFun (sorted_unique ω hω ω hω ha rfl) z
  simpa [ω, sorted] using heq

/-- Every coordinate fiber of the matching surface has occupied and vacant ends, conditional on
the pathwise sublinear lift estimate. This is a deterministic helper for the fibers-height step;
it is conditional on the `#sublinear-growth` statement. -/
theorem positive_density_proper_lift_fibers_height_of_sublinear
    (M : PlaneHoneycombMatching) (ρ : Fin 3 → ℝ)
    (hρpos : ∀ i, 0 < ρ i) (hρsum : ∑ i : Fin 3, ρ i = 1)
    (hsub : LiftHasSublinearRemainder (diagonalLiftHeight M) (ρ 0) (ρ 1)) :
    (∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) ∧
      (∀ i c, ∃ h : ℤ, ∀ z : ℤ,
        fiber i (matchingSurface M) c z = decide (z < h)) ∧
      IsGraphConfiguration (matchingSurface M) := by
  have hends : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M) := by
    intro i c
    obtain ⟨L, R, hL, hR⟩ :=
      signedLiftHeight_has_opposite_tails M ρ hρsum hρpos hsub c i
    refine ⟨⟨L, ?_⟩, ⟨R, ?_⟩⟩
    · intro z hz
      change matchingSurface M (lineCube c i z) = true
      exact (matchingSurface_true_iff_signed M (lineCube c i z)).mpr (hL z hz).le
    · intro z hz
      have hs := hR z hz
      have hnot : ¬ signedLiftHeight (diagonalLiftHeight M)
          (lineCube c i z) ≤ 0 := by linarith
      have hfalse : matchingSurface M (lineCube c i z) = false := by
        cases hv : matchingSurface M (lineCube c i z) with
        | false => rfl
        | true => exact False.elim (hnot ((matchingSurface_true_iff_signed M
            (lineCube c i z)).mp hv))
      simpa [fiber, lineCube] using hfalse
  refine ⟨hends, matchingSurface_singleTransition_of_fiberEnds M hends, ?_⟩
  exact graph_of_vertical_order (matchingSurface M) (hends 2)
    (matchingSurface_antitoneIn M 2)

/-- The horizontal face over a physical base square comes from a diagonal matching anchor whose
coordinates are the base coordinates minus its graph height (the proof of Lemma 6.5 [`lem:positive-density-proper-lift`]).
-/
theorem horizontalFace_diagonalAnchor
    (M : PlaneHoneycombMatching)
    (hgraph : IsGraphConfiguration (matchingSurface M)) (z : ℤ × ℤ) :
    ∃ p : HexCoord,
      M.val (blackVertex p) = 2 ∧
      matchingHeight M p = TiltedIsing.columnHeight (matchingSurface M) z - 1 ∧
      p.1 = z.1 - TiltedIsing.columnHeight (matchingSurface M) z ∧
      p.2 = z.2 - TiltedIsing.columnHeight (matchingSurface M) z := by
  let H := TiltedIsing.columnHeight (matchingSurface M) z
  let c : ℤ × ℤ × ℤ := (z.1, z.2, H - 1)
  have hbelow : matchingSurface M c = true := by
    have h := hgraph z (H - 1)
    simpa [c, H, IsGraphConfiguration] using h
  have habove : matchingSurface M (c + TiltedIsing.unitVec 2) = false := by
    have h := hgraph z H
    simpa [c, H, IsGraphConfiguration, TiltedIsing.unitVec] using h
  have hsurf : IsSurfacePlaquette (matchingSurface M) c 2 := by
    exact ⟨hbelow, habove⟩
  obtain ⟨p, hp, hc⟩ := matchingSurface_face M c 2 hsurf
  have hp0 : M.val (blackVertex p) ≠ 0 := by omega
  have hp1 : M.val (blackVertex p) ≠ 1 := by omega
  have hc' := hc
  simp [c, H, matchingFaceCube, hp0, hp1, matchingCube,
    TiltedIsing.unitVec] at hc'
  rcases hc' with ⟨hc₁, hc₂, hc₃⟩
  refine ⟨p, hp, ?_, ?_, ?_⟩ <;> omega

/-- The signed plane error evaluated at each horizontal face is the lift remainder plus a bounded
unit-cell offset. This is the quantitative bridge from the pathwise lift estimate to physical
column heights. -/
private theorem physicalPlaneError_at_height
    (M : PlaneHoneycombMatching) (ρ : Fin 3 → ℝ)
    (hρsum : ∑ i : Fin 3, ρ i = 1)
    (hgraph : IsGraphConfiguration (matchingSurface M))
    (z : ℤ × ℤ) :
    ∃ p : HexCoord,
      |ρ 0 * (z.1 : ℝ) + ρ 1 * (z.2 : ℝ) +
          ρ 2 * (TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| =
        |diagonalLiftRemainder (diagonalLiftHeight M) (ρ 0) (ρ 1)
            (diagonalPointOfHexCoord p) + 1| ∧
      (p.1 = z.1 - TiltedIsing.columnHeight (matchingSurface M) z) ∧
      (p.2 = z.2 - TiltedIsing.columnHeight (matchingSurface M) z) := by
  obtain ⟨p, hp, hh, hp1, hp2⟩ := horizontalFace_diagonalAnchor M hgraph z
  have hfi := diagonalLiftHeight_integer M p
  have hsum : ρ 0 + ρ 1 + ρ 2 = 1 := by
    have hsum' : ρ 0 + (ρ 1 + ρ 2) = 1 := by
      simpa [Fin.sum_univ_succ] using hρsum
    linarith
  refine ⟨p, ?_, hp1, hp2⟩
  have hlin :
      ρ 0 * (z.1 : ℝ) + ρ 1 * (z.2 : ℝ) +
          ρ 2 * (TiltedIsing.columnHeight (matchingSurface M) z : ℝ) =
        diagonalLiftRemainder (diagonalLiftHeight M) (ρ 0) (ρ 1)
          (diagonalPointOfHexCoord p) + 1 := by
    unfold diagonalLiftRemainder diagonalPointOfHexCoord
    have hfi' : diagonalLiftHeight M ((p.1 : ℝ), (p.2 : ℝ)) =
        (matchingHeight M p : ℝ) := by
      simpa [diagonalPointOfHexCoord] using hfi
    rw [hfi', hh, hp1, hp2]
    rw [show ρ 2 = 1 - ρ 0 - ρ 1 by linarith [hsum]]
    push_cast
    ring
  rw [hlin]

/-- A pathwise sublinear remainder forces the physical graph height to grow at most linearly.
This is conditional on the pathwise hypothesis replacing the almost-sure
`#sublinear-growth` step (the proof of Lemma 6.5 [`lem:positive-density-proper-lift`]). The norm on base squares is the
max norm, equivalent to the source's choice of norm. -/
theorem positive_density_proper_lift_height_linear_bound_of_sublinear
    (M : PlaneHoneycombMatching) (ρ : Fin 3 → ℝ)
    (hρpos : ∀ i, 0 < ρ i) (hρsum : ∑ i : Fin 3, ρ i = 1)
    (hsub : LiftHasSublinearRemainder (diagonalLiftHeight M) (ρ 0) (ρ 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℤ × ℤ,
      |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| ≤
        K * (1 + max |(z.1 : ℝ)| |(z.2 : ℝ)|) := by
  obtain ⟨_, _, hgraph⟩ :=
    positive_density_proper_lift_fibers_height_of_sublinear M ρ hρpos hρsum hsub
  let η := ρ 2 / 2
  have hη : 0 < η := by dsimp [η]; linarith [hρpos 2]
  obtain ⟨C, hC, hrem⟩ := liftSublinear_globalBound
    (diagonalLiftHeight M) (ρ 0) (ρ 1) hsub η hη
  let K := (2 / ρ 2) * (C + 1 + ρ 0 + ρ 1 + η)
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity [hρpos 0, hρpos 1, hρpos 2, hC]
  refine ⟨K, hK, ?_⟩
  intro z
  obtain ⟨p, hplane, hp1, hp2⟩ := physicalPlaneError_at_height M ρ hρsum hgraph z
  have hremz := hrem (diagonalPointOfHexCoord p)
  have hremcast : diagonalRadius (diagonalPointOfHexCoord p) =
      max |(p.1 : ℝ)| |(p.2 : ℝ)| := by
    rfl
  have hrad : max |(p.1 : ℝ)| |(p.2 : ℝ)| ≤
      max |(z.1 : ℝ)| |(z.2 : ℝ)| +
        |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| := by
    rw [hp1, hp2]
    apply max_le
    · calc
        |((z.1 - TiltedIsing.columnHeight (matchingSurface M) z : ℤ) : ℝ)| =
            |(z.1 : ℝ) -
              (TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| := by simp
        _ ≤ |(z.1 : ℝ)| +
              |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| := by
          simpa only [Int.cast_sub] using
            realInt_sub_abs_le z.1 (TiltedIsing.columnHeight (matchingSurface M) z)
        _ ≤ max |(z.1 : ℝ)| |(z.2 : ℝ)| +
              |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| := by
          nlinarith [le_max_left |(z.1 : ℝ)| |(z.2 : ℝ)|]
    · calc
        |((z.2 - TiltedIsing.columnHeight (matchingSurface M) z : ℤ) : ℝ)| =
            |(z.2 : ℝ) -
              (TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| := by simp
        _ ≤ |(z.2 : ℝ)| +
              |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| := by
          simpa only [Int.cast_sub] using
            realInt_sub_abs_le z.2 (TiltedIsing.columnHeight (matchingSurface M) z)
        _ ≤ max |(z.1 : ℝ)| |(z.2 : ℝ)| +
              |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| := by
          nlinarith [le_max_right |(z.1 : ℝ)| |(z.2 : ℝ)|]
  have hdev :
      |ρ 0 * (z.1 : ℝ) + ρ 1 * (z.2 : ℝ) +
        ρ 2 * (TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| ≤
        C + 1 + η * (max |(z.1 : ℝ)| |(z.2 : ℝ)| +
          |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)|) := by
    rw [hplane]
    have hbound :
        |diagonalLiftRemainder (diagonalLiftHeight M) (ρ 0) (ρ 1)
          (diagonalPointOfHexCoord p)| ≤
          C + η * (max |(z.1 : ℝ)| |(z.2 : ℝ)| +
            |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)|) := by
      calc
        |diagonalLiftRemainder (diagonalLiftHeight M) (ρ 0) (ρ 1)
            (diagonalPointOfHexCoord p)| ≤ C + η *
              diagonalRadius (diagonalPointOfHexCoord p) := hremz
        _ = C + η * max |(p.1 : ℝ)| |(p.2 : ℝ)| := by rw [hremcast]
        _ ≤ _ := by
          have hmul := mul_le_mul_of_nonneg_left hrad hη.le
          nlinarith
    have htri := abs_add_le
      (diagonalLiftRemainder (diagonalLiftHeight M) (ρ 0) (ρ 1)
        (diagonalPointOfHexCoord p)) 1
    have htri' :
        |diagonalLiftRemainder (diagonalLiftHeight M) (ρ 0) (ρ 1)
          (diagonalPointOfHexCoord p) + 1| ≤
          |diagonalLiftRemainder (diagonalLiftHeight M) (ρ 0) (ρ 1)
            (diagonalPointOfHexCoord p)| + 1 := by simpa using htri
    nlinarith [hbound, htri']
  have htriangle :
      ρ 2 * |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| ≤
        |ρ 0 * (z.1 : ℝ) + ρ 1 * (z.2 : ℝ) +
          ρ 2 * (TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| +
          (ρ 0 + ρ 1) * max |(z.1 : ℝ)| |(z.2 : ℝ)| := by
    have hp0 : 0 < ρ 0 := hρpos 0
    have hp1' : 0 < ρ 1 := hρpos 1
    have hp2 : 0 < ρ 2 := hρpos 2
    have habs := abs_add_le (ρ 0 * (z.1 : ℝ)) (ρ 1 * (z.2 : ℝ))
    have hmax0 : |(z.1 : ℝ)| ≤ max |(z.1 : ℝ)| |(z.2 : ℝ)| := le_max_left _ _
    have hmax1 : |(z.2 : ℝ)| ≤ max |(z.1 : ℝ)| |(z.2 : ℝ)| := le_max_right _ _
    have habs0 : |ρ 0 * (z.1 : ℝ)| = ρ 0 * |(z.1 : ℝ)| := by rw [abs_mul, abs_of_pos hp0]
    have habs1 : |ρ 1 * (z.2 : ℝ)| = ρ 1 * |(z.2 : ℝ)| := by rw [abs_mul, abs_of_pos hp1']
    have hxy : |ρ 0 * (z.1 : ℝ) + ρ 1 * (z.2 : ℝ)| ≤
        (ρ 0 + ρ 1) * max |(z.1 : ℝ)| |(z.2 : ℝ)| := by
      calc
        |ρ 0 * (z.1 : ℝ) + ρ 1 * (z.2 : ℝ)| ≤
            |ρ 0 * (z.1 : ℝ)| + |ρ 1 * (z.2 : ℝ)| := abs_add_le _ _
        _ = ρ 0 * |(z.1 : ℝ)| + ρ 1 * |(z.2 : ℝ)| := by
          rw [abs_mul, abs_of_pos hp0, abs_mul, abs_of_pos hp1']
        _ ≤ ρ 0 * max |(z.1 : ℝ)| |(z.2 : ℝ)| +
            ρ 1 * max |(z.1 : ℝ)| |(z.2 : ℝ)| := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left hmax0 hp0.le)
            (mul_le_mul_of_nonneg_left hmax1 hp1'.le)
        _ = (ρ 0 + ρ 1) * max |(z.1 : ℝ)| |(z.2 : ℝ)| := by ring
    have hscale : |ρ 2 * (TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| =
        ρ 2 * |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| := by
      rw [abs_mul, abs_of_pos hp2]
    calc
      ρ 2 * |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| =
          |ρ 2 * (TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| := hscale.symm
      _ = |(ρ 0 * (z.1 : ℝ) + ρ 1 * (z.2 : ℝ) +
          ρ 2 * (TiltedIsing.columnHeight (matchingSurface M) z : ℝ)) -
          (ρ 0 * (z.1 : ℝ) + ρ 1 * (z.2 : ℝ))| := by congr 1 <;> ring
      _ ≤ |ρ 0 * (z.1 : ℝ) + ρ 1 * (z.2 : ℝ) +
          ρ 2 * (TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| +
          |ρ 0 * (z.1 : ℝ) + ρ 1 * (z.2 : ℝ)| := by
        have h := abs_add_le
          (ρ 0 * (z.1 : ℝ) + ρ 1 * (z.2 : ℝ) +
            ρ 2 * (TiltedIsing.columnHeight (matchingSurface M) z : ℝ))
          (-(ρ 0 * (z.1 : ℝ) + ρ 1 * (z.2 : ℝ)))
        have hneg : |-(ρ 0 * (z.1 : ℝ) + ρ 1 * (z.2 : ℝ))| =
            |ρ 0 * (z.1 : ℝ) + ρ 1 * (z.2 : ℝ)| := abs_neg _
        rw [hneg] at h
        rw [sub_eq_add_neg]
        exact h
      _ ≤ _ := by nlinarith [hxy]
  have hbase :
      (ρ 2 - η) * |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| ≤
        C + 1 + (η + ρ 0 + ρ 1) * max |(z.1 : ℝ)| |(z.2 : ℝ)| := by
    nlinarith [hdev, htriangle]
  have hρ2 : 0 < ρ 2 := hρpos 2
  have hηeq : ρ 2 - η = ρ 2 / 2 := by dsimp [η]; ring
  rw [hηeq] at hbase
  have hbase'' : (ρ 2 / 2) *
      |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| ≤
      C + 1 + (η + ρ 0 + ρ 1) * max |(z.1 : ℝ)| |(z.2 : ℝ)| := by
    exact hbase
  have hmul := mul_le_mul_of_nonneg_left hbase'' (by positivity : 0 ≤ 2 / ρ 2)
  have hcoef : (2 / ρ 2) * (ρ 2 / 2) = 1 := by field_simp [ne_of_gt hρ2]
  have hB : 0 ≤ max |(z.1 : ℝ)| |(z.2 : ℝ)| := by positivity
  have hA : 0 ≤ C + 1 := by linarith
  have hD : 0 ≤ η + ρ 0 + ρ 1 := by positivity [hη, hρpos 0, hρpos 1]
  have hinner : C + 1 + (η + ρ 0 + ρ 1) *
        max |(z.1 : ℝ)| |(z.2 : ℝ)| ≤
      (C + 1 + ρ 0 + ρ 1 + η) *
        (1 + max |(z.1 : ℝ)| |(z.2 : ℝ)|) := by
    nlinarith [mul_nonneg hA hB]
  calc
    |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| =
        1 * |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| := by ring
    _ = (2 / ρ 2) * ((ρ 2 / 2) *
        |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)|) := by
      rw [← mul_assoc, hcoef, one_mul]
    _ ≤ (2 / ρ 2) * (C + 1 +
        (η + ρ 0 + ρ 1) * max |(z.1 : ℝ)| |(z.2 : ℝ)|) := hmul
    _ ≤ K * (1 + max |(z.1 : ℝ)| |(z.2 : ℝ)|) := by
      dsimp [K]
      have hfac : 0 ≤ 2 / ρ 2 := by positivity [hρ2]
      calc
        (2 / ρ 2) * (C + 1 + (η + ρ 0 + ρ 1) *
            max |(z.1 : ℝ)| |(z.2 : ℝ)|) ≤
            (2 / ρ 2) * ((C + 1 + ρ 0 + ρ 1 + η) *
              (1 + max |(z.1 : ℝ)| |(z.2 : ℝ)|)) :=
          mul_le_mul_of_nonneg_left hinner hfac
        _ = (2 / ρ 2) * (C + 1 + ρ 0 + ρ 1 + η) *
            (1 + max |(z.1 : ℝ)| |(z.2 : ℝ)|) := by ring

/-- Error from the physical reference plane in `eq:physical-reference-plane`, using the max norm
on base squares. -/
noncomputable def physicalReferencePlaneDeviation (ρ : Fin 3 → ℝ)
    (φ : ℤ × ℤ → ℤ) (z : ℤ × ℤ) : ℝ :=
  (φ z : ℝ) + ρ 0 / ρ 2 * (z.1 : ℝ) + ρ 1 / ρ 2 * (z.2 : ℝ)

/-- Conditional uniform-on-balls version of `eq:physical-reference-plane`. The pathwise estimate
is the only probabilistic input; this helper does not by itself prove the almost-sure
`#sublinear-growth` step (the proof of Lemma 6.5 [`lem:positive-density-proper-lift`]). -/
theorem positive_density_proper_lift_reference_plane_uniform_of_sublinear
    (M : PlaneHoneycombMatching) (ρ : Fin 3 → ℝ)
    (hρpos : ∀ i, 0 < ρ i) (hρsum : ∑ i : Fin 3, ρ i = 1)
    (hsub : LiftHasSublinearRemainder (diagonalLiftHeight M) (ρ 0) (ρ 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ z : ℤ × ℤ,
        max |(z.1 : ℝ)| |(z.2 : ℝ)| ≤ R →
          |physicalReferencePlaneDeviation ρ
            (TiltedIsing.columnHeight (matchingSurface M)) z| ≤ ε * R := by
  obtain ⟨K, hK, hheight⟩ :=
    positive_density_proper_lift_height_linear_bound_of_sublinear M ρ hρpos hρsum hsub
  have hconclusion :=
    positive_density_proper_lift_fibers_height_of_sublinear M ρ hρpos hρsum hsub
  have hgraph : IsGraphConfiguration (matchingSurface M) := hconclusion.2.2
  intro ε hε
  let η := ε * ρ 2 / (2 * (1 + 2 * K))
  have hη : 0 < η := by
    dsimp [η]
    positivity [hε, hρpos 2, hK]
  obtain ⟨C, hC, hrem⟩ := liftSublinear_globalBound
    (diagonalLiftHeight M) (ρ 0) (ρ 1) hsub η hη
  let R₀ := max 1 (2 * (C + 1) / (ε * ρ 2))
  have hR₀ : 1 ≤ R₀ := le_max_left _ _
  have hRratio : 2 * (C + 1) / (ε * ρ 2) ≤ R₀ := le_max_right _ _
  refine ⟨R₀, hR₀, ?_⟩
  intro R hR z hball
  obtain ⟨p, hplane, hp1, hp2⟩ :=
    physicalPlaneError_at_height M ρ hρsum hgraph z
  have hφ := hheight z
  have hrad₀ : max |(p.1 : ℝ)| |(p.2 : ℝ)| ≤
      max |(z.1 : ℝ)| |(z.2 : ℝ)| +
        |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| := by
    rw [hp1, hp2]
    apply max_le
    · calc
        |((z.1 - TiltedIsing.columnHeight (matchingSurface M) z : ℤ) : ℝ)| =
            |(z.1 : ℝ) -
              (TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| := by simp
        _ ≤ |(z.1 : ℝ)| +
              |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| := by
          simpa only [Int.cast_sub] using
            realInt_sub_abs_le z.1 (TiltedIsing.columnHeight (matchingSurface M) z)
        _ ≤ max |(z.1 : ℝ)| |(z.2 : ℝ)| +
              |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| := by
          nlinarith [le_max_left |(z.1 : ℝ)| |(z.2 : ℝ)|]
    · calc
        |((z.2 - TiltedIsing.columnHeight (matchingSurface M) z : ℤ) : ℝ)| =
            |(z.2 : ℝ) -
              (TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| := by simp
        _ ≤ |(z.2 : ℝ)| +
              |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| := by
          simpa only [Int.cast_sub] using
            realInt_sub_abs_le z.2 (TiltedIsing.columnHeight (matchingSurface M) z)
        _ ≤ max |(z.1 : ℝ)| |(z.2 : ℝ)| +
              |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| := by
          nlinarith [le_max_right |(z.1 : ℝ)| |(z.2 : ℝ)|]
  have hRone : 1 ≤ R := le_trans hR₀ hR
  have hrad : max |(p.1 : ℝ)| |(p.2 : ℝ)| ≤ (1 + 2 * K) * R := by
    calc
      max |(p.1 : ℝ)| |(p.2 : ℝ)| ≤
          max |(z.1 : ℝ)| |(z.2 : ℝ)| +
            |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| := hrad₀
      _ ≤ R + K * (1 + R) := by nlinarith [hball, hφ]
      _ ≤ (1 + 2 * K) * R := by
        have hprod : 0 ≤ K * (R - 1) := mul_nonneg hK (sub_nonneg.mpr hRone)
        nlinarith
  have hremp := hrem (diagonalPointOfHexCoord p)
  have hremcast : diagonalRadius (diagonalPointOfHexCoord p) =
      max |(p.1 : ℝ)| |(p.2 : ℝ)| := rfl
  have hradp : diagonalRadius (diagonalPointOfHexCoord p) ≤ (1 + 2 * K) * R := by
    simpa [hremcast] using hrad
  have hdev :
      |ρ 0 * (z.1 : ℝ) + ρ 1 * (z.2 : ℝ) +
        ρ 2 * (TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| ≤
        C + 1 + η * ((1 + 2 * K) * R) := by
    rw [hplane]
    have hremp' :
        |diagonalLiftRemainder (diagonalLiftHeight M) (ρ 0) (ρ 1)
          (diagonalPointOfHexCoord p)| ≤ C + η * ((1 + 2 * K) * R) := by
      calc
        |diagonalLiftRemainder (diagonalLiftHeight M) (ρ 0) (ρ 1)
            (diagonalPointOfHexCoord p)| ≤ C + η *
              diagonalRadius (diagonalPointOfHexCoord p) := hremp
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hradp hη.le]
    have htri := abs_add_le
      (diagonalLiftRemainder (diagonalLiftHeight M) (ρ 0) (ρ 1)
        (diagonalPointOfHexCoord p)) 1
    have htri' :
        |diagonalLiftRemainder (diagonalLiftHeight M) (ρ 0) (ρ 1)
          (diagonalPointOfHexCoord p) + 1| ≤
          |diagonalLiftRemainder (diagonalLiftHeight M) (ρ 0) (ρ 1)
            (diagonalPointOfHexCoord p)| + 1 := by simpa using htri
    nlinarith [hremp', htri']
  have hcoef : η * (1 + 2 * K) = ε * ρ 2 / 2 := by
    dsimp [η]
    have hden : 0 < 2 * (1 + 2 * K) := by positivity
    field_simp [ne_of_gt hden]
  have hden : 0 < ε * ρ 2 := mul_pos hε (hρpos 2)
  have hRlarge : C + 1 ≤ ε * ρ 2 / 2 * R := by
    have hmul := (div_le_iff₀ hden).mp hRratio
    have hmul' : 2 * (C + 1) ≤ ε * ρ 2 * R := by
      nlinarith [mul_le_mul_of_nonneg_left hR (le_of_lt hden)]
    nlinarith
  have hdot :
      |ρ 0 * (z.1 : ℝ) + ρ 1 * (z.2 : ℝ) +
        ρ 2 * (TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| ≤
        ε * ρ 2 * R := by
    rw [← mul_assoc, hcoef] at hdev
    nlinarith [hdev, hRlarge]
  have hρ3 : 0 < ρ 2 := hρpos 2
  have hdeveq :
      physicalReferencePlaneDeviation ρ
          (TiltedIsing.columnHeight (matchingSurface M)) z =
        (ρ 0 * (z.1 : ℝ) + ρ 1 * (z.2 : ℝ) +
          ρ 2 * (TiltedIsing.columnHeight (matchingSurface M) z : ℝ)) / ρ 2 := by
    unfold physicalReferencePlaneDeviation
    field_simp [ne_of_gt hρ3]
    ring
  rw [hdeveq, abs_div, abs_of_pos hρ3]
  apply (div_le_iff₀ hρ3).2
  nlinarith [hdot]

/-- The deterministic fibers-height conclusions together: proper coordinate fibers, a finite
vertical graph height, its linear bound, and the uniform-on-balls reference-plane asymptotic.
This is conditional on the pathwise form of the `#sublinear-growth` input, not the
stationary-law statement itself (the proof of Lemma 6.5 [`lem:positive-density-proper-lift`]). -/
theorem positive_density_proper_lift_fibers_height_all_of_sublinear
    (M : PlaneHoneycombMatching) (ρ : Fin 3 → ℝ)
    (hρpos : ∀ i, 0 < ρ i) (hρsum : ∑ i : Fin 3, ρ i = 1)
    (hsub : LiftHasSublinearRemainder (diagonalLiftHeight M) (ρ 0) (ρ 1)) :
    (∀ i : Fin 3, HasFiberEnds i (matchingSurface M)) ∧
      (∀ i c, ∃ h : ℤ, ∀ z : ℤ,
        fiber i (matchingSurface M) c z = decide (z < h)) ∧
      IsGraphConfiguration (matchingSurface M) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℤ × ℤ,
        |(TiltedIsing.columnHeight (matchingSurface M) z : ℝ)| ≤
          K * (1 + max |(z.1 : ℝ)| |(z.2 : ℝ)|)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 1 ≤ R₀ ∧
        ∀ R : ℝ, R₀ ≤ R → ∀ z : ℤ × ℤ,
          max |(z.1 : ℝ)| |(z.2 : ℝ)| ≤ R →
            |physicalReferencePlaneDeviation ρ
              (TiltedIsing.columnHeight (matchingSurface M)) z| ≤ ε * R) := by
  have hfiber :=
    positive_density_proper_lift_fibers_height_of_sublinear M ρ hρpos hρsum hsub
  have hlinear :=
    positive_density_proper_lift_height_linear_bound_of_sublinear M ρ hρpos hρsum hsub
  have hplane :=
    positive_density_proper_lift_reference_plane_uniform_of_sublinear M ρ hρpos hρsum hsub
  exact ⟨hfiber.1, hfiber.2.1, hfiber.2.2, hlinear, hplane⟩

end TiltedIsing.Impl.Transfer

end
