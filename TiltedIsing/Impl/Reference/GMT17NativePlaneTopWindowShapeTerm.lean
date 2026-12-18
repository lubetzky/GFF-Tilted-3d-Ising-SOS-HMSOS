-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowShapeIndex
public import TiltedIsing.Impl.Reference.GMT17NativeTopWindowPairLimit
import Mathlib.Tactic

/-! # Matching the complete clipped summands under the contour index -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical
open scoped ENNReal

private theorem topBoxContour_positions_eq_range {N s : ℕ}
    (σ : Fin (s + 1) → TopBoxContour N) (degree : Fin (s + 1) → ℕ)
    (h : ∀ i, (σ i).degree = 2 * (degree i + 1)) :
    realPosition '' (↑(topBoxContourPositions σ) : Set Position) =
      Set.range (fun b : PlaneSlot degree => realPosition ((σ b.1).sites (b.2.cast (h b.1).symm))) := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨⟨i, j.cast (h i)⟩, by simp⟩
  · rintro ⟨⟨i,j⟩, rfl⟩
    exact ⟨_, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, rfl⟩

private theorem topBoxPlaneContourCoefficient_eq_given_degree {N s m : ℕ}
    (v : ℝ) (σ : Fin (s + 1) → TopBoxContour N) (w : Fin (2 * (m + 1)) → Leg)
    (hσ : ∀ i, (σ i).activity v ≠ 0) (degree : Fin (s + 1) → ℕ)
    (hpair : (fun i => (σ i).pairDegree) = degree)
    (h : ∀ i, (σ i).degree = 2 * (degree i + 1)) (p : PlaneSlot degree → Position)
    (hp : ∀ i j, (σ i).sites (j.cast (h i).symm) = p ⟨i,j⟩) :
    topBoxPlaneContourCoefficient v σ w =
      ((∏ i, (σ i).activity v) * (((2 * (m + 1)).factorial : ℂ)⁻¹ * ((s + 1).factorial : ℂ)⁻¹)) *
        ∑ u : PlaneTopColoredSelection (PlaneSlot degree) (2 * (m + 1)),
          if ∀ j, p (u.1 j) = (w j).1 then
            let D := planeTopColoredWickDatum p u
            (planeExternalSign D * planeConnectedPfaffian (planeCovariance 0 0) D w) *
              ∏ b, constantSiteVector (p b) (planeDatumLeg D w b).2
          else 0 := by
  subst degree
  have he : (fun b : PlaneSlot (fun i => (σ i).pairDegree) =>
      (σ b.1).sites (b.2.cast ((σ b.1).degree_eq_of_activity_ne_zero v (hσ b.1)).symm)) = p := by
    funext b
    exact hp b.1 b.2
  subst p
  exact topBoxPlaneContourCoefficient_eq_coloredSelections v σ w hσ

/-- The full clipped contour summand in the torus limit equals the
plane shape summand with its activity and the two factorials. -/
theorem topBoxPlaneContourClipped_eq_shapeBoxSelected {N s m : ℕ}
    (v d : ℝ) (hd : 0 < d)
    (b : Fin (s + 1) → TopBoxActiveShape N) (x : Fin (s + 1) → ↥(topReadoutBox N))
    (w : Fin (2 * (m + 1)) → Leg) :
    let σ (i : Fin (s + 1)) := (topBoxOfActiveShape (b i) (x i)).val
    let degree (i : Fin (s + 1)) := (b i).val.1.val
    (if ENNReal.ofReal (1 + Metric.diam (realPosition '' (↑(topBoxContourPositions σ) : Set Position))) <
          ENNReal.ofReal (1 + d)
      then topBoxPlaneContourCoefficient v σ w else 0) =
    ((∏ i, planeTopBareShapeActivity v (degree i) (b i).val.2) *
      (((2 * (m + 1)).factorial : ℂ)⁻¹ * ((s + 1).factorial : ℂ)⁻¹)) *
      planeTopShapeBoxSelected (planeCovariance 0 0)
        (fun z => planeTopBareShapeOffset (degree z.1) (b z.1).val.2 z.2) w d x := by
  intro σ degree
  let off (z : PlaneSlot degree) := planeTopBareShapeOffset (degree z.1) (b z.1).val.2 z.2
  let p (z : PlaneSlot degree) := (x z.1).val + off z
  have hpair : (fun i => (σ i).pairDegree) = degree :=
    funext fun i => topBoxOfActiveShape_pairDegree (b i) (x i)
  have hdegree (i : Fin (s + 1)) : (σ i).degree = 2 * (degree i + 1) :=
    topBoxOfActiveShape_degree (b i) (x i)
  have hp (i : Fin (s + 1)) (j : Fin (2 * (degree i + 1))) :
      (σ i).sites (j.cast (hdegree i).symm) = p ⟨i,j⟩ :=
    topBoxOfActiveShape_sites (b i) (x i) j
  have ha (i : Fin (s + 1)) :
      (σ i).activity v = planeTopBareShapeActivity v (degree i) (b i).val.2 :=
    topBoxOfActiveShape_activity v (b i) (x i)
  have hclip : ENNReal.ofReal (1 + Metric.diam (realPosition ''
          (↑(topBoxContourPositions σ) : Set Position))) < ENNReal.ofReal (1 + d) ↔
      Metric.diam (Set.range (realPosition ∘ p)) < d := by
    rw [topBoxContour_positions_eq_range σ degree hdegree]
    simp_rw [fun z : PlaneSlot degree => hp z.1 z.2]
    rw [ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < 1 + d)]
    exact add_lt_add_iff_left 1
  change _ = _ * planeTopShapeBoxSelected _ off w d x
  unfold planeTopShapeBoxSelected
  change _ = _ * (if Metric.diam (Set.range (realPosition ∘ p)) < d then _ else 0)
  by_cases hc : Metric.diam (Set.range (realPosition ∘ p)) < d
  · simp only [ite_eq_left hc, ite_eq_left (hclip.mpr hc)]
    by_cases hA : ∀ i, (σ i).activity v ≠ 0
    · rw [topBoxPlaneContourCoefficient_eq_given_degree v σ w hA degree hpair hdegree p hp]
      simp only [ha, p]
    · push_neg at hA
      obtain ⟨i, hi⟩ := hA
      have hz : ∏ j, (σ j).activity v = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hi
      simp only [ha] at hz
      simp only [topBoxPlaneContourCoefficient, ha, hz, zero_mul]
  · simp only [ite_eq_right hc, ite_eq_right (fun h => hc (hclip.mp h)), mul_zero]

end TiltedIsing.Impl.Reference.GMT17Native
