-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic

/-! # Continuous Steiner weights of finitely many spatial slots -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Ordered lists of spatial slots are weighted by the set of their positions. -/
@[expose] noncomputable def referenceUV_steinerTupleWeight {I G : Type*} [Fintype I]
    [PseudoMetricSpace G] [DecidableEq G] (κ : ℝ) (x : I → G) : ℝ :=
  referenceUV_steinerWeight κ (Finset.univ.image x)

private theorem length_image_union_le {I G : Type*} [PseudoMetricSpace G] [DecidableEq G]
    (x y : I → G) (Z : Finset G) (F : Finset I) (hx : ∀ i ∈ F, x i ∈ Z) :
    referenceUV_steinerLength (Z ∪ F.image y) ≤
      referenceUV_steinerLength Z + ∑ i ∈ F, Real.sqrt (dist (x i) (y i)) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F hi ih =>
    have h := ih fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have ha : x i ∈ Z ∪ F.image y :=
      Finset.mem_union_left _ (hx i (Finset.mem_insert_self _ _))
    have hb : y i ∈ ({y i} : Finset G) := Finset.mem_singleton_self _
    have he : Z ∪ (insert i F).image y = (Z ∪ F.image y) ∪ {y i} := by
      rw [Finset.image_insert]
      ext z
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [he, Finset.sum_insert hi]
    have hg := referenceUV_steinerLength_union_le (Z ∪ F.image y) {y i} ha hb
    rw [referenceUV_steinerLength_singleton, add_zero] at hg
    linarith

/-- Motion of finitely many slots changes the monotone tree length by
at most the sum of the square-root displacements. -/
theorem referenceUV_steinerLength_tuple_dist_le {I G : Type*} [Fintype I] [Nonempty I]
    [PseudoMetricSpace G] [DecidableEq G] (x y : I → G) :
    dist (referenceUV_steinerLength (Finset.univ.image x))
      (referenceUV_steinerLength (Finset.univ.image y)) ≤
      ∑ i, Real.sqrt (dist (x i) (y i)) := by
  classical
  have h (x y : I → G) : referenceUV_steinerLength (Finset.univ.image y) ≤
      referenceUV_steinerLength (Finset.univ.image x) + ∑ i, Real.sqrt (dist (x i) (y i)) := by
    have hn : ((Finset.univ.image x) ∪ Finset.univ.image y).Nonempty :=
      ⟨y (Classical.choice inferInstance), Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
    exact (referenceUV_steinerLength_mono hn Finset.subset_union_right).trans
      (length_image_union_le x y _ _ fun i hi => Finset.mem_image_of_mem x hi)
  have hx := h x y
  have hy := h y x
  have hsum : (∑ i, Real.sqrt (dist (y i) (x i))) =
      ∑ i, Real.sqrt (dist (x i) (y i)) :=
    Finset.sum_congr rfl fun i _ => congrArg Real.sqrt (dist_comm _ _)
  rw [hsum] at hy
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

private theorem continuous_length_tuple {I G : Type*} [Fintype I] [Nonempty I]
    [PseudoMetricSpace G] [DecidableEq G] :
    Continuous (fun x : I → G => referenceUV_steinerLength (Finset.univ.image x)) := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [Metric.continuousAt_iff]
  intro ε hε
  let F := fun x : I → G => ∑ i, Real.sqrt (dist (x i) (y i))
  have hF : Continuous F := continuous_finset_sum _ fun i _ =>
    Real.continuous_sqrt.comp ((continuous_apply i).dist continuous_const)
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := y)) ε hε
  refine ⟨δ,hδ,fun x hx => (referenceUV_steinerLength_tuple_dist_le x y).trans_lt ?_⟩
  have hh := h hx
  have hz : F y = 0 := by simp [F]
  rw [hz, Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)] at hh
  exact hh

private theorem continuous_diam_tuple {I G : Type*} [Fintype I] [Nonempty I]
    [PseudoMetricSpace G] [DecidableEq G] :
    Continuous (fun x : I → G => Metric.diam (↑(Finset.univ.image x) : Set G)) := by
  classical
  let E : Finset (I × I) := Finset.univ
  have hE : E.Nonempty := Finset.univ_nonempty
  let D := fun (x : I → G) (p : I × I) => dist (x p.1) (x p.2)
  have he (x : I → G) :
      Metric.diam (↑(Finset.univ.image x) : Set G) = E.sup' hE (D x) := by
    apply le_antisymm
    · have hn : 0 ≤ E.sup' hE (D x) := by
        obtain ⟨p,hp⟩ := hE
        exact dist_nonneg.trans (Finset.le_sup' (D x) hp)
      refine Metric.diam_le_of_forall_dist_le hn ?_
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      exact Finset.le_sup' (D x) (Finset.mem_univ (i,j))
    · apply Finset.sup'_le
      intro p _
      exact Metric.dist_le_diam_of_mem (Finset.univ.image x).finite_toSet.isBounded
        (Finset.mem_image_of_mem _ (Finset.mem_univ p.1))
        (Finset.mem_image_of_mem _ (Finset.mem_univ p.2))
  simp_rw [he]
  exact Continuous.finset_sup'_apply hE (fun p _ =>
    (continuous_apply p.1).dist (continuous_apply p.2))

/-- The weight is continuous through position collisions. -/
theorem referenceUV_steinerTupleWeight_continuous {I G : Type*} [Fintype I] [Nonempty I]
    [PseudoMetricSpace G] [DecidableEq G] (κ : ℝ) :
    Continuous (referenceUV_steinerTupleWeight (I := I) (G := G) κ) := by
  unfold referenceUV_steinerTupleWeight referenceUV_steinerWeight
  exact ((continuous_const.add continuous_diam_tuple).pow 2).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_length_tuple))

end TiltedIsing.Impl.RG
