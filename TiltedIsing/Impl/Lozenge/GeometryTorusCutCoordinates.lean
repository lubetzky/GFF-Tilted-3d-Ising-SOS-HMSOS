-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsAdmissible
public import TiltedIsing.Impl.Lozenge.TorusSetting
public import TiltedIsing.Impl.Lozenge.GeometryTorusCutAverage
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic

/-! # Period coordinates of translated cuts

The parallelogram and its translates in the proof of Lemma 5.14 [`lem:torus-entropy-patches`] use the period
basis of `def:rg-admissible`. Distances use the diagonal metric.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG
open Set Metric
noncomputable section

/-- Inverse period coordinates of a covering-plane point, the proof of Lemma 5.14 [`lem:torus-entropy-patches`]. -/
def torusCutCoordinates (B : RGPeriodBasis) (x : DiagonalPoint) : ℝ × ℝ :=
  (B.i₁₁*x.1 + B.i₁₂*x.2, B.i₂₁*x.1 + B.i₂₂*x.2)

/-- Coordinates modulo the period lattice. -/
def torusCutPointPhase (B : RGPeriodBasis) (x : DiagonalPoint) : TorusCutPhase :=
  ((torusCutCoordinates B x).1, (torusCutCoordinates B x).2)

/-- All period translates of the boundary of the cut parallelogram.
Equality modulo one describes the two families of boundary lines exactly. -/
def torusCutBoundary (B : RGPeriodBasis) (τ : TorusCutPhase) : Set DiagonalPoint :=
  {x | (torusCutPointPhase B x).1 = τ.1 ∨ (torusCutPointPhase B x).2 = τ.2}

/-- The L-neighborhood of the periodically repeated cut boundary. This is
independent of the covering-plane representative of a torus point. -/
def torusCutBoundaryLayer (B : RGPeriodBasis) (τ : TorusCutPhase) (L : ℝ) :
    Set DiagonalPoint :=
  {x | ∃ y ∈ torusCutBoundary B τ, periodDistance true x y ≤ L}

theorem abs_le_rgMatrixFrobenius (a b c d : ℝ) :
    |a| ≤ rgMatrixFrobenius a b c d ∧
    |b| ≤ rgMatrixFrobenius a b c d ∧
    |c| ≤ rgMatrixFrobenius a b c d ∧
    |d| ≤ rgMatrixFrobenius a b c d := by
  have hs := Real.sq_sqrt (show 0 ≤ a^2+b^2+c^2+d^2 by positivity)
  have hn := Real.sqrt_nonneg (a^2+b^2+c^2+d^2)
  dsimp [rgMatrixFrobenius]
  constructor
  · nlinarith [sq_abs a, sq_nonneg b, sq_nonneg c, sq_nonneg d, abs_nonneg a]
  constructor
  · nlinarith [sq_abs b, sq_nonneg a, sq_nonneg c, sq_nonneg d, abs_nonneg b]
  constructor
  · nlinarith [sq_abs c, sq_nonneg a, sq_nonneg b, sq_nonneg d, abs_nonneg c]
  · nlinarith [sq_abs d, sq_nonneg a, sq_nonneg b, sq_nonneg c, abs_nonneg d]

/-- Bounded shape bounds every inverse-basis entry by H/n. -/
theorem torusCut_inverse_bounds (T : RGTorusShape) (H : ℝ)
    (hshape : rgTorusShapeNorm T ≤ H) :
    |T.basis.i₁₁| ≤ H/(T.scale:ℝ) ∧ |T.basis.i₁₂| ≤ H/(T.scale:ℝ) ∧
    |T.basis.i₂₁| ≤ H/(T.scale:ℝ) ∧ |T.basis.i₂₂| ≤ H/(T.scale:ℝ) := by
  have hn : 0 < (T.scale:ℝ) := by exact_mod_cast T.scale.pos
  have hs : rgMatrixFrobenius ((T.scale:ℝ)*T.basis.i₁₁)
      ((T.scale:ℝ)*T.basis.i₁₂) ((T.scale:ℝ)*T.basis.i₂₁)
      ((T.scale:ℝ)*T.basis.i₂₂) ≤ H := by
    have hnon := Real.sqrt_nonneg
      (((T.basis.a:ℝ)/(T.scale:ℝ))^2 + ((T.basis.b:ℝ)/(T.scale:ℝ))^2 +
        ((T.basis.c:ℝ)/(T.scale:ℝ))^2 + ((T.basis.d:ℝ)/(T.scale:ℝ))^2)
    dsimp [rgTorusShapeNorm, rgMatrixFrobenius] at hshape ⊢
    linarith
  obtain ⟨h₁,h₂,h₃,h₄⟩ := abs_le_rgMatrixFrobenius
    ((T.scale:ℝ)*T.basis.i₁₁) ((T.scale:ℝ)*T.basis.i₁₂)
    ((T.scale:ℝ)*T.basis.i₂₁) ((T.scale:ℝ)*T.basis.i₂₂)
  have hentry (a : ℝ) (ha : |(T.scale:ℝ)*a| ≤ H) : |a| ≤ H/(T.scale:ℝ) := by
    apply (le_div_iff₀ hn).mpr
    simpa only [abs_mul, abs_of_pos hn, mul_comm] using ha
  exact ⟨hentry _ (h₁.trans hs),hentry _ (h₂.trans hs),
    hentry _ (h₃.trans hs),hentry _ (h₄.trans hs)⟩

theorem torusCut_linear_bound (a b K : ℝ) (hK : 0 ≤ K)
    (ha : |a| ≤ K) (hb : |b| ≤ K) (x y : DiagonalPoint) :
    |(a*x.1+b*x.2) - (a*y.1+b*y.2)| ≤ 3*K*periodDistance true x y := by
  have hd := (periodDistance_comparison true x y).1
  change (|x.1-y.1| + |x.2-y.2|)/3 ≤ _ at hd
  calc
    _ = |a*(x.1-y.1) + b*(x.2-y.2)| := by congr 1; ring
    _ ≤ |a| * |x.1-y.1| + |b| * |x.2-y.2| := by
      simpa only [abs_mul] using abs_add_le (a*(x.1-y.1)) (b*(x.2-y.2))
    _ ≤ K*(|x.1-y.1| + |x.2-y.2|) := by
      nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg (x.1-y.1)),
        mul_le_mul_of_nonneg_right hb (abs_nonneg (x.2-y.2))]
    _ ≤ _ := by nlinarith

/-- The circle projection does not increase distance. -/
theorem torusCut_circle_dist_le (a b : ℝ) :
    dist (a : UnitAddCircle) (b : UnitAddCircle) ≤ |a-b| := by
  simpa only [dist_eq_norm, ← QuotientAddGroup.mk_sub, Real.norm_eq_abs] using
    (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1:ℝ))
      (m := a-b))

/-- The actual Euclidean boundary neighborhood lies in the circular strips. -/
theorem torusCutBoundaryLayer_subset_strips (T : RGTorusShape) (H L : ℝ)
    (hH : 0 ≤ H) (hshape : rgTorusShapeNorm T ≤ H)
    (τ : TorusCutPhase) (x : DiagonalPoint)
    (hx : x ∈ torusCutBoundaryLayer T.basis τ L) :
    τ ∈ torusCutStrips (torusCutPointPhase T.basis x) (3*H*L/(T.scale:ℝ)) := by
  obtain ⟨y,hy,hxy⟩ := hx
  obtain ⟨h₁,h₂,h₃,h₄⟩ := torusCut_inverse_bounds T H hshape
  have hK : 0 ≤ H/(T.scale:ℝ) := by positivity
  have hr : 3*(H/(T.scale:ℝ))*periodDistance true x y ≤
      3*H*L/(T.scale:ℝ) := by
    calc
      _ ≤ 3*(H/(T.scale:ℝ))*L := mul_le_mul_of_nonneg_left hxy (by positivity)
      _ = _ := by ring
  have hfirst : dist (torusCutPointPhase T.basis x).1
      (torusCutPointPhase T.basis y).1 ≤ 3*H*L/(T.scale:ℝ) :=
    (torusCut_circle_dist_le _ _).trans
      ((torusCut_linear_bound _ _ _ hK h₁ h₂ x y).trans hr)
  have hsecond : dist (torusCutPointPhase T.basis x).2
      (torusCutPointPhase T.basis y).2 ≤ 3*H*L/(T.scale:ℝ) :=
    (torusCut_circle_dist_le _ _).trans
      ((torusCut_linear_bound _ _ _ hK h₃ h₄ x y).trans hr)
  rcases hy with hy | hy
  · exact Or.inl ⟨by simpa only [mem_closedBall, dist_comm, hy] using hfirst, mem_univ _⟩
  · exact Or.inr ⟨mem_univ _, by simpa only [mem_closedBall, dist_comm, hy] using hsecond⟩

end
end TiltedIsing.Impl.Lozenge
