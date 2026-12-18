-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFatTransformationCutLift
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # Ball containment inside a cut-open torus chart

The cut-open inverse chart is defined by the translated period cell. A planar
ball whose centre is farther from the periodically repeated cut boundary than
its radius cannot cross to another cell (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge

/-- The straight segment from `q` to `p` in diagonal coordinates. -/
private def rgTorusCutSegment (q p : DiagonalPoint) (t : ℝ) : DiagonalPoint :=
  q + t • (p - q)

/-- Inverse-period coordinates are affine along a straight segment. -/
private theorem rgTorusCutCoordinates_segment (B : RGPeriodBasis)
    (q p : DiagonalPoint) (t : ℝ) :
    torusCutCoordinates B (rgTorusCutSegment q p t) =
      torusCutCoordinates B q + t •
        (torusCutCoordinates B p - torusCutCoordinates B q) := by
  apply Prod.ext <;> simp [rgTorusCutSegment, torusCutCoordinates, smul_eq_mul] <;> ring

/-- The distance from the start of a segment scales linearly with its
parameter in the diagonal Euclidean metric. -/
private theorem rgTorusCutSegment_distance (q p : DiagonalPoint) (t : ℝ)
    (ht : 0 ≤ t) :
    periodDistance true (rgTorusCutSegment q p t) q =
      t * periodDistance true p q := by
  rw [periodDistance_eq_orthonormal_dist]
  have hmap : diagonalEuclideanEquiv (rgTorusCutSegment q p t) =
      diagonalEuclideanEquiv q + t •
        (diagonalEuclideanEquiv p - diagonalEuclideanEquiv q) := by
    change diagonalEuclideanEquiv (q + t • (p - q)) = _
    rw [map_add, map_smul, map_sub]
  rw [hmap]
  calc
    dist (diagonalEuclideanEquiv q + t •
        (diagonalEuclideanEquiv p - diagonalEuclideanEquiv q))
        (diagonalEuclideanEquiv q) =
      ‖t • (diagonalEuclideanEquiv p - diagonalEuclideanEquiv q)‖ := by
        rw [dist_eq_norm]
        congr 1
        abel
    _ = t * ‖diagonalEuclideanEquiv p - diagonalEuclideanEquiv q‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    _ = t * dist (diagonalEuclideanEquiv p) (diagonalEuclideanEquiv q) := by
      rw [dist_eq_norm]
    _ = t * periodDistance true p q := by
      rw [periodDistance_eq_orthonormal_dist]

/-- A continuous coordinate that starts inside an open unit interval and
ends outside it meets one of the two interval boundaries. -/
private theorem rgTorusCutSegment_coordinate_hits_boundary
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    (a : ℝ) (hstart : a < f 0 ∧ f 0 < a + 1)
    (hend : ¬ (a < f 1 ∧ f 1 < a + 1)) :
    ∃ t ∈ Set.Icc 0 1, f t = a ∨ f t = a + 1 := by
  by_cases hlow : f 1 ≤ a
  · have hmem : a ∈ Set.Icc (f 1) (f 0) := ⟨hlow, hstart.1.le⟩
    obtain ⟨t, ht, hval⟩ :=
      (intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hf) hmem
    exact ⟨t, ht, Or.inl hval⟩
  · have hhigh : a + 1 ≤ f 1 := by
      by_contra hn
      have hgt : a < f 1 := lt_of_not_ge hlow
      have hlt : f 1 < a + 1 := lt_of_not_ge hn
      exact hend ⟨hgt, hlt⟩
    have hmem : a + 1 ∈ Set.Icc (f 0) (f 1) := ⟨hstart.2.le, hhigh⟩
    obtain ⟨t, ht, hval⟩ :=
      (intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hf) hmem
    exact ⟨t, ht, Or.inr hval⟩

/-- If the centre is outside the radius-`r` neighborhood of the selected
cut boundary, its planar radius-`r` ball stays inside that cut's open cell
(the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem rgTorusCutOpenCell_ball_subset_of_not_boundaryLayer
    (T : RGTorusShape) (τ : TorusCutPhase) (a b r : ℝ) (hr : 0 < r)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2)
    (q : DiagonalPoint)
    (hq : q ∈ rgTorusOpenCutCell T a b)
    (hfar : q ∉ torusCutBoundaryLayer T.basis τ r) :
    triangularBall q r ⊆ rgTorusOpenCutCell T a b := by
  intro p hp
  rcases hp with ⟨hr', hdistSq⟩
  have hnonneg : 0 ≤ triangularDistanceSq p q := by
    dsimp [triangularDistanceSq]
    nlinarith [sq_nonneg ((p.1 - q.1) - (p.2 - q.2))]
  have hdist : periodDistance true p q < r := by
    have hs := Real.sq_sqrt hnonneg
    have hsqrt : 0 ≤ Real.sqrt (triangularDistanceSq p q) := Real.sqrt_nonneg _
    have hroot : Real.sqrt (triangularDistanceSq p q) < r := by
      nlinarith
    simpa [periodDistance] using hroot
  by_contra hpCell
  let f₁ : ℝ → ℝ := fun t =>
    (torusCutCoordinates T.basis (rgTorusCutSegment q p t)).1
  let f₂ : ℝ → ℝ := fun t =>
    (torusCutCoordinates T.basis (rgTorusCutSegment q p t)).2
  change a < (torusCutCoordinates T.basis q).1 ∧
    (torusCutCoordinates T.basis q).1 < a + 1 ∧
    b < (torusCutCoordinates T.basis q).2 ∧
    (torusCutCoordinates T.basis q).2 < b + 1 at hq
  have hstart₁ : a < f₁ 0 ∧ f₁ 0 < a + 1 := by
    simpa [f₁, rgTorusCutSegment] using ⟨hq.1, hq.2.1⟩
  have hstart₂ : b < f₂ 0 ∧ f₂ 0 < b + 1 := by
    simpa [f₂, rgTorusCutSegment] using ⟨hq.2.2.1, hq.2.2.2⟩
  have hf₁ : ContinuousOn f₁ (Set.Icc 0 1) := by
    change ContinuousOn
      (fun t : ℝ => (torusCutCoordinates T.basis
        (rgTorusCutSegment q p t)).1) (Set.Icc 0 1)
    fun_prop [rgTorusCutSegment, torusCutCoordinates]
  have hf₂ : ContinuousOn f₂ (Set.Icc 0 1) := by
    change ContinuousOn
      (fun t : ℝ => (torusCutCoordinates T.basis
        (rgTorusCutSegment q p t)).2) (Set.Icc 0 1)
    fun_prop [rgTorusCutSegment, torusCutCoordinates]
  have hnotBoth : ¬ ((a < f₁ 1 ∧ f₁ 1 < a + 1) ∧
      (b < f₂ 1 ∧ f₂ 1 < b + 1)) := by
    intro h
    have hpCoord : a < (torusCutCoordinates T.basis p).1 ∧
      (torusCutCoordinates T.basis p).1 < a + 1 ∧
      b < (torusCutCoordinates T.basis p).2 ∧
      (torusCutCoordinates T.basis p).2 < b + 1 := by
      exact ⟨by simpa [f₁, rgTorusCutSegment] using h.1.1,
        by simpa [f₁, rgTorusCutSegment] using h.1.2,
        by simpa [f₂, rgTorusCutSegment] using h.2.1,
        by simpa [f₂, rgTorusCutSegment] using h.2.2⟩
    exact hpCell hpCoord
  have hpd : 0 ≤ periodDistance true p q := by
    simp [periodDistance]
  have hsegmentDistance (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      periodDistance true q (rgTorusCutSegment q p t) ≤ r := by
    rw [show periodDistance true q (rgTorusCutSegment q p t) =
        periodDistance true (rgTorusCutSegment q p t) q by
          rw [periodDistance_eq_orthonormal_dist, periodDistance_eq_orthonormal_dist]
          exact dist_comm _ _]
    rw [rgTorusCutSegment_distance q p t ht.1]
    have htle : t ≤ 1 := ht.2
    nlinarith [mul_nonneg (sub_nonneg.mpr htle) hpd]
  by_cases hin₁ : a < f₁ 1 ∧ f₁ 1 < a + 1
  · have hout₂ : ¬ (b < f₂ 1 ∧ f₂ 1 < b + 1) := by
      intro h
      exact hnotBoth ⟨hin₁, h⟩
    obtain ⟨t₂, ht₂, hhit₂⟩ :=
      rgTorusCutSegment_coordinate_hits_boundary f₂ hf₂ b hstart₂ hout₂
    have hboundary :
        ∃ y ∈ torusCutBoundary T.basis τ, periodDistance true q y ≤ r := by
      rcases hhit₂ with h | h
      · let y := rgTorusCutSegment q p t₂
        refine ⟨y, ?_, hsegmentDistance t₂ ht₂⟩
        change (torusCutPointPhase T.basis y).1 = τ.1 ∨
          (torusCutPointPhase T.basis y).2 = τ.2
        right
        change ((torusCutCoordinates T.basis y).2 : UnitAddCircle) = τ.2
        rw [show (torusCutCoordinates T.basis y).2 = b from h]
        exact hphase.2
      · let y := rgTorusCutSegment q p t₂
        refine ⟨y, ?_, hsegmentDistance t₂ ht₂⟩
        change (torusCutPointPhase T.basis y).1 = τ.1 ∨
          (torusCutPointPhase T.basis y).2 = τ.2
        right
        change ((torusCutCoordinates T.basis y).2 : UnitAddCircle) = τ.2
        rw [show (torusCutCoordinates T.basis y).2 = b + 1 from h]
        simpa using hphase.2
    exact hfar hboundary
  · obtain ⟨t₁, ht₁, hhit₁⟩ :=
      rgTorusCutSegment_coordinate_hits_boundary f₁ hf₁ a hstart₁ hin₁
    have hboundary :
        ∃ y ∈ torusCutBoundary T.basis τ, periodDistance true q y ≤ r := by
      rcases hhit₁ with h | h
      · let y := rgTorusCutSegment q p t₁
        refine ⟨y, ?_, hsegmentDistance t₁ ht₁⟩
        change (torusCutPointPhase T.basis y).1 = τ.1 ∨ _
        left
        change ((torusCutCoordinates T.basis y).1 : UnitAddCircle) = τ.1
        rw [show (torusCutCoordinates T.basis y).1 = a from h]
        exact hphase.1
      · let y := rgTorusCutSegment q p t₁
        refine ⟨y, ?_, hsegmentDistance t₁ ht₁⟩
        change (torusCutPointPhase T.basis y).1 = τ.1 ∨ _
        left
        change ((torusCutCoordinates T.basis y).1 : UnitAddCircle) = τ.1
        rw [show (torusCutCoordinates T.basis y).1 = a + 1 from h]
        simpa using hphase.1
    exact hfar hboundary

/-- Membership in the planar ball is equivalent to the strict diagonal
period-distance inequality. -/
theorem mem_triangularBall_iff_periodDistance {p q : DiagonalPoint} {r : ℝ}
    (hr : 0 < r) :
    p ∈ triangularBall q r ↔ periodDistance true p q < r := by
  have hnonneg : 0 ≤ triangularDistanceSq p q := by
    dsimp [triangularDistanceSq]
    nlinarith [sq_nonneg ((p.1 - q.1) - (p.2 - q.2))]
  have hs := Real.sq_sqrt hnonneg
  have hsqrt : 0 ≤ Real.sqrt (triangularDistanceSq p q) := Real.sqrt_nonneg _
  constructor
  · intro hp
    rcases hp with ⟨_, hsq⟩
    have hroot : Real.sqrt (triangularDistanceSq p q) < r := by nlinarith
    simpa [periodDistance] using hroot
  · intro hdist
    have hroot : Real.sqrt (triangularDistanceSq p q) < r := by
      simpa [periodDistance] using hdist
    exact ⟨hr, by nlinarith⟩

/-- Translation of both lifts by the same vector preserves the diagonal
period distance. -/
private theorem periodDistance_add_sub_add_sub (p q u : DiagonalPoint) :
    periodDistance true (p + (u - q)) u = periodDistance true p q := by
  rcases p with ⟨p₁, p₂⟩
  rcases q with ⟨q₁, q₂⟩
  rcases u with ⟨u₁, u₂⟩
  change Real.sqrt (triangularDistanceSq
      ((p₁, p₂) + ((u₁, u₂) - (q₁, q₂))) (u₁, u₂)) =
    Real.sqrt (triangularDistanceSq (p₁, p₂) (q₁, q₂))
  apply congrArg Real.sqrt
  dsimp [triangularDistanceSq]
  simp
  ring

/-- A quotient ball is the projection of the planar ball around any chosen
lift of its centre. The statement allows wrapping balls; the selected cut
chart below supplies the containment condition (the proof of Lemma 5.14 [`lem:torus-entropy-patches`]). -/
theorem rgTorusBall_eq_projection_image_of_lift
    (T : RGTorusShape) (center : RGTorusPlane T) (q : DiagonalPoint)
    (r : ℝ) (hr : 0 < r) (hq : rgTorusProjection T q = center) :
    rgTorusBall T center r = rgTorusProjection T '' triangularBall q r := by
  ext x
  constructor
  · rintro ⟨p, q', hp, hq', hdist⟩
    have hperiod : q - q' ∈ (rgPeriodLattice T.basis).map realHexHom :=
      QuotientAddGroup.eq_iff_sub_mem.mp (hq.trans hq'.symm)
    let p' := p + (q - q')
    have hp' : rgTorusProjection T p' = x := by
      have hshift : rgTorusProjection T p' = rgTorusProjection T p := by
        change QuotientAddGroup.mk p' = QuotientAddGroup.mk p
        apply QuotientAddGroup.eq_iff_sub_mem.mpr
        change p' - p ∈ (rgPeriodLattice T.basis).map realHexHom
        dsimp [p']
        have heq : p + (q - q') - p = q - q' := by abel
        rw [heq]
        exact hperiod
      exact hshift.trans hp
    have hdist' : periodDistance true p' q < r := by
      rw [show periodDistance true p' q = periodDistance true p q' by
        dsimp [p']
        exact periodDistance_add_sub_add_sub p q' q]
      exact hdist
    exact ⟨p', (mem_triangularBall_iff_periodDistance hr).mpr hdist', hp'⟩
  · rintro ⟨p, hp, rfl⟩
    have hdist := (mem_triangularBall_iff_periodDistance hr).mp hp
    exact ⟨p, q, rfl, hq, hdist⟩

/-- A torus ball centered outside the radius-`r` cut strip lifts wholly to
one planar ball in the selected open cell. -/
theorem rgTorusBall_subset_cutOpenDomain_of_not_boundaryLayer
    (T : RGTorusShape) (τ : TorusCutPhase) (a b r : ℝ) (hr : 0 < r)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2)
    (q : DiagonalPoint)
    (hq : q ∈ rgTorusOpenCutCell T a b)
    (hfar : q ∉ torusCutBoundaryLayer T.basis τ r) :
    rgTorusBall T (rgTorusProjection T q) r ⊆ rgTorusCutOpenDomain T a b := by
  rw [rgTorusBall_eq_projection_image_of_lift T _ q r hr rfl]
  intro x hx
  obtain ⟨p, hp, rfl⟩ := hx
  exact ⟨p, rgTorusCutOpenCell_ball_subset_of_not_boundaryLayer T τ a b r hr
    hphase q hq hfar hp, rfl⟩

end TiltedIsing.Impl.RG

end

/-!
## Statement — `rgTorusCutOpenCell_ball_subset_of_not_boundaryLayer`

Lean statement, verbatim:

```lean
theorem rgTorusCutOpenCell_ball_subset_of_not_boundaryLayer
    (T : RGTorusShape) (τ : TorusCutPhase) (a b r : ℝ) (hr : 0 < r)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2)
    (q : DiagonalPoint)
    (hq : q ∈ rgTorusOpenCutCell T a b)
    (hfar : q ∉ torusCutBoundaryLayer T.basis τ r) :
    triangularBall q r ⊆ rgTorusOpenCutCell T a b
```

* The translated cut is identified by `hphase`; its open cell is the target set.
* `q` is the centre in the chosen open cell.
* `hfar` excludes a point of either cut line within distance `r` of `q`.
* Every point of `triangularBall q r` remains within the same open cell, by the segment and intermediate-value argument.
* Source location: the radius-`R` ball lifting step in the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

## Statement — `rgTorusBall_eq_projection_image_of_lift`

Lean statement, verbatim:

```lean
theorem rgTorusBall_eq_projection_image_of_lift
    (T : RGTorusShape) (center : RGTorusPlane T) (q : DiagonalPoint)
    (r : ℝ) (hr : 0 < r) (hq : rgTorusProjection T q = center) :
    rgTorusBall T center r = rgTorusProjection T '' triangularBall q r
```

* `center` is the quotient ball centre; `hq` chooses its planar lift.
* `r > 0` is the common radius.
* Every point is represented by a planar ball point by translating its witness lifts together by a period.
* Source location: the local ball lift used in the proof of Lemma 5.14 [`lem:torus-entropy-patches`].

## Statement — `rgTorusBall_subset_cutOpenDomain_of_not_boundaryLayer`

Lean statement, verbatim:

```lean
theorem rgTorusBall_subset_cutOpenDomain_of_not_boundaryLayer
    (T : RGTorusShape) (τ : TorusCutPhase) (a b r : ℝ) (hr : 0 < r)
    (hphase : (a : UnitAddCircle) = τ.1 ∧ (b : UnitAddCircle) = τ.2)
    (q : DiagonalPoint)
    (hq : q ∈ rgTorusOpenCutCell T a b)
    (hfar : q ∉ torusCutBoundaryLayer T.basis τ r) :
    rgTorusBall T (rgTorusProjection T q) r ⊆ rgTorusCutOpenDomain T a b
```

* `q` represents the quotient centre inside the translated open cell.
* `hfar` supplies distance greater than `r` from both cut lines.
* Every point of the quotient ball is the projection of a point in the planar ball, which the prior chart theorem keeps inside the cell.

-/
