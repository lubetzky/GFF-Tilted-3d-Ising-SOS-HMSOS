-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopTreeBound
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMoment
import all TiltedIsing.Impl.Reference.GMT17NativeSpatialWeight
import TiltedIsing.Impl.Reference.GMT17PureLocalSiteSpatial
import Mathlib.Tactic

/-! # First spatial moment on the top-shell support trees

The root displacement can be paid by the contour moments and one
moment on each tree edge. This uses the same forest geometry as the
finite top-shell estimate, evaluated on the lattice positions.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical TiltedIsing.Impl.RG
open scoped ENNReal

/-- The first spatial moment of a finite set of original plane legs. -/
noncomputable def planeTopSupportMoment (S : Finset Leg) : ℝ :=
  1 + Metric.diam (↑(S.image (realPosition ∘ Prod.fst)) : Set (ℝ × ℝ))

theorem planeTopDist_eq (a b : Leg) :
    dist (realPosition a.1) (realPosition b.1) = ‖realPosition (a.1 - b.1)‖ := by
  rw [dist_eq_norm]
  congr 1
  ext <;> simp [realPosition, Int.cast_sub]

/-- The moment on the whole vertex union is bounded by the product
of the internal contour moments and the connecting displacement moments. -/
theorem planeTopSupportMoment_glue {s : ℕ} (S : Fin (s + 1) → Finset Leg)
    (T : {T : Finset (ForestPair (Fin (s + 1))) // T ∈ wickSpanningTrees})
    (a b : Fin s → Leg)
    (ha : ∀ j, a j ∈ S (firstTreeLabelledParent T j)) (hb : ∀ j, b j ∈ S j.succ) :
    planeTopSupportMoment (Finset.univ.biUnion S) ≤
      (∏ i, planeTopSupportMoment (S i)) *
        ∏ j, (1 + ‖realPosition ((a j).1 - (b j).1)‖) := by
  simpa only [planeTopSupportMoment, Function.comp_apply, planeTopDist_eq] using
    treeMoment_le (realPosition ∘ Prod.fst) S T a b ha hb

/-- The support moment is bounded by the same internal moment computed
directly on the ordered vertex word. -/
theorem planeTopSupportMoment_image_le {n : ℕ} (w : Fin (n + 1) → Leg) :
    planeTopSupportMoment (Finset.univ.image w) ≤ planeBareWordMoment w := by
  have hpair (i j : Fin (n + 1)) : 1 + ‖realPosition ((w i).1 - (w j).1)‖ ≤
      planeBareWordMoment w :=
    Finset.le_sup' (f := fun x : Fin (n + 1) × Fin (n + 1) =>
      1 + ‖realPosition ((w x.1).1 - (w x.2).1)‖) (Finset.mem_univ (i, j))
  have h0 : 0 ≤ planeBareWordMoment w - 1 := by
    linarith [hpair 0 0, norm_nonneg (realPosition ((w 0).1 - (w 0).1))]
  have hd : Metric.diam (↑((Finset.univ.image w).image
      (realPosition ∘ Prod.fst)) : Set (ℝ × ℝ)) ≤ planeBareWordMoment w - 1 := by
    apply Metric.diam_le_of_forall_dist_le h0
    intro x hx y hy
    rw [Finset.mem_coe, Finset.image_image, Finset.mem_image] at hx hy
    obtain ⟨i, _, rfl⟩ := hx
    obtain ⟨j, _, rfl⟩ := hy
    change dist (realPosition (w i).1) (realPosition (w j).1) ≤ _
    rw [planeTopDist_eq]
    linarith [hpair i j]
  unfold planeTopSupportMoment
  linarith

/-- Each doubled tree edge pays its first displacement moment, leaving
a symmetric positive envelope on its signed line. -/
theorem planeTopTreeLine_mul_moment (M : Position → ℝ) (hM : ∀ x, 0 ≤ M x)
    (a b : Leg) :
    2 * planeTopTreeLine M a b * ENNReal.ofReal (1 + ‖realPosition (a.1 - b.1)‖) =
      ENNReal.ofReal (M (a.1 - b.1) + M (b.1 - a.1)) := by
  have hp : 0 ≤ 2 * ((M (a.1 - b.1) + M (b.1 - a.1)) /
      (2 * (1 + ‖realPosition (a.1 - b.1)‖))) := by
    exact mul_nonneg (by norm_num) (div_nonneg (add_nonneg (hM _) (hM _)) (by positivity))
  rw [planeTopTreeLine, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul hp]
  congr 1
  have h : 0 < 1 + ‖realPosition (a.1 - b.1)‖ := by positivity
  field_simp [h.ne']

/-- The remaining edge envelope has a finite row sum on all four
Majorana labels and lattice positions, uniformly in its starting leg. -/
theorem planeTopMomentLine_row_sum (M : Position → ℝ) (hM : Summable M)
    (hM₀ : ∀ x, 0 ≤ M x) (a : Leg) :
    (∑' b : Leg, ENNReal.ofReal (M (a.1 - b.1) + M (b.1 - a.1))) =
      ENNReal.ofReal (8 * (∑' x, M x)) := by
  let E : Position ≃ Position :=
    { toFun := fun y => a.1 - y
      invFun := fun y => a.1 - y
      left_inv := fun y => sub_sub_cancel _ _
      right_inv := fun y => sub_sub_cancel _ _ }
  let F : Position ≃ Position :=
    { toFun := fun y => y - a.1
      invFun := fun y => y + a.1
      left_inv := fun y => sub_add_cancel _ _
      right_inv := fun y => add_sub_cancel_right _ _ }
  have he : Summable (fun x : Position => M (a.1 - x)) := E.summable_iff.mpr hM
  have hf : Summable (fun x : Position => M (x - a.1)) := F.summable_iff.mpr hM
  have hsum :
      (∑' x : Position, (M (a.1 - x) + M (x - a.1))) = 2 * (∑' x, M x) := by
    rw [he.tsum_add hf]
    change (∑' b, M (E b)) + (∑' b, M (F b)) = _
    rw [E.tsum_eq M, F.tsum_eq M, two_mul]
  change (∑' b : Position × Fin 4, ENNReal.ofReal _) = _
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
    (fun x => add_nonneg (hM₀ _) (hM₀ _)) (he.add hf), hsum]
  change (4 : ℝ≥0∞) * ENNReal.ofReal (2 * (∑' x, M x)) = _
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  congr 1
  ring

/-- The per-datum plane bound also pays the whole first spatial
moment, including the sites whose fields were all contracted. -/
theorem planeTopConnectedPfaffian_weighted_tree_bound :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ M : Position → ℝ, Summable M ∧ (∀ x, 0 ≤ M x) ∧
      ∀ {s m : ℕ} (D : PlaneWickDatum (s + 1) m) (w : Fin (2 * (m + 1)) → Leg),
        planeWickTerm (planeCovariance 0 0) planeBareUnit w D ≠ 0 →
        let S (i : Fin (s + 1)) :=
          Finset.univ.image fun j : Fin (2 * (D.degree i + 1)) => planeDatumLeg D w ⟨i, j⟩
        ENNReal.ofReal ‖planeConnectedPfaffian (planeCovariance 0 0) D w‖ *
            ENNReal.ofReal (planeTopSupportMoment (Finset.univ.biUnion S)) ≤
          ENNReal.ofReal (R ^ Fintype.card (PlaneSlot D.degree)) *
            (∏ i, ENNReal.ofReal (planeTopSupportMoment (S i))) *
            ∑ T : {T : Finset (ForestPair (Fin (s + 1))) // T ∈ wickSpanningTrees},
              ∏ j : Fin s, firstTreeSupportEdge
                (fun x y => ENNReal.ofReal (M (x.1 - y.1) + M (y.1 - x.1)))
                (S (firstTreeLabelledParent T j)) (S j.succ) := by
  obtain ⟨R, hR, M, hM, hM₀, htree⟩ := planeTopConnectedPfaffian_tree_bound
  refine ⟨R, hR, M, hM, hM₀, ?_⟩
  intro s m D w hw
  let S (i : Fin (s + 1)) :=
    Finset.univ.image fun j : Fin (2 * (D.degree i + 1)) => planeDatumLeg D w ⟨i, j⟩
  let k := fun x y => 2 * planeTopTreeLine M x y
  let ω := fun x y : Leg => ENNReal.ofReal (1 + ‖realPosition (x.1 - y.1)‖)
  let A := ∏ i, ENNReal.ofReal (planeTopSupportMoment (S i))
  let Dm := ENNReal.ofReal (planeTopSupportMoment (Finset.univ.biUnion S))
  have hm (T : {T : Finset (ForestPair (Fin (s + 1))) // T ∈ wickSpanningTrees})
      (x y : Fin s → Leg) (hx : ∀ j, x j ∈ S (firstTreeLabelledParent T j))
      (hy : ∀ j, y j ∈ S j.succ) : Dm ≤ A * ∏ j, ω (x j) (y j) := by
    unfold Dm A ω
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by unfold planeTopSupportMoment; positivity),
      ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg (fun _ _ => by unfold planeTopSupportMoment; positivity))]
    exact ENNReal.ofReal_le_ofReal (planeTopSupportMoment_glue S T x y hx hy)
  have hp := SiteCluster.treeSum_mul_le_of_glue S k ω Dm A hm
  calc
    _ ≤ (ENNReal.ofReal (R ^ Fintype.card (PlaneSlot D.degree)) *
          ∑ T, ∏ j, firstTreeSupportEdge k
            (S (firstTreeLabelledParent T j)) (S j.succ)) * Dm :=
      mul_le_mul' (htree D w hw) le_rfl
    _ = ENNReal.ofReal (R ^ Fintype.card (PlaneSlot D.degree)) *
          (Dm * ∑ T, ∏ j, firstTreeSupportEdge k
            (S (firstTreeLabelledParent T j)) (S j.succ)) := by ac_rfl
    _ ≤ _ := by
      rw [mul_assoc]
      refine mul_le_mul' le_rfl ?_
      simpa only [k, ω, planeTopTreeLine_mul_moment M hM₀] using hp

end TiltedIsing.Impl.Reference.GMT17Native
