-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowShapeTerm
import Mathlib.Tactic

/-! # The bounded contour index with orientations and starts separated -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical
open scoped ENNReal

private def topBoxActiveTupleEquiv (N s : ℕ) :
    {σ : Fin (s + 1) → TopBoxContour N // ∀ i, (σ i).active} ≃
      (Fin (s + 1) → {t : TopBoxContour N // t.active}) where
  toFun σ i := ⟨σ.val i, σ.property i⟩
  invFun σ := ⟨fun i => (σ i).val, fun i => (σ i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def topBoxActiveOrientationEquiv (N s : ℕ) :
    (Fin (s + 1) → TopBoxActiveShape N) ≃
      {u : (Fin (s + 1) → Fin (2 * N)) × (Fin (s + 1) → Bool) //
        ∀ i, (u.1 i).val = 0 → u.2 i = false} where
  toFun b :=
    ⟨(fun i => ⟨(b i).val.1.val - 1, by
      have := (b i).val.1.isLt
      have := (b i).property.1
      omega⟩,
      fun i => (b i).val.2), fun i h => (b i).property.2 (by
        change (b i).val.1.val - 1 = 0 at h
        have := (b i).property.1
        omega)⟩
  invFun u i := ⟨(⟨(u.val.1 i).val + 1, by have := (u.val.1 i).isLt; omega⟩,
    u.val.2 i), by
      constructor
      · exact Nat.succ_pos _
      · intro h
        apply u.property i
        change (u.val.1 i).val + 1 = 1 at h
        omega⟩
  left_inv b := by
    funext i
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      change (b i).val.1.val - 1 + 1 = (b i).val.1.val
      have := (b i).property.1
      omega
    · rfl
  right_inv u := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      apply Fin.ext
      exact Nat.add_sub_cancel _ _
    · rfl

private theorem topBox_sum_eq_active_shape_sum {N s : ℕ} (hN : 0 < N)
    (F : (Fin (s + 1) → TopBoxContour N) → ℂ)
    (hF : ∀ σ, ¬ (∀ i, (σ i).active) → F σ = 0) :
    (∑ σ, F σ) =
      ∑ b : Fin (s + 1) → TopBoxActiveShape N, ∑ x : Fin (s + 1) → ↥(topReadoutBox N),
        F (fun i => (topBoxOfActiveShape (b i) (x i)).val) := by
  let P (σ : Fin (s + 1) → TopBoxContour N) := ∀ i, (σ i).active
  let S : Finset (Fin (s + 1) → TopBoxContour N) := Finset.univ.filter P
  have hS : (∑ σ, F σ) = ∑ σ ∈ S, F σ := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) (fun σ _ hn => hF σ ?_)).symm
    exact fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  rw [hS, Finset.sum_subtype (p := P) S (by simp [S]) F]
  let R (p : (Fin (s + 1) → TopBoxActiveShape N) × (Fin (s + 1) → ↥(topReadoutBox N))) :=
    F (fun i => (topBoxOfActiveShape (p.1 i) (p.2 i)).val)
  have hR : (∑ p, R p) = ∑ b, ∑ x, R (b, x) := Fintype.sum_prod_type R
  change _ = ∑ b, ∑ x, R (b, x)
  rw [← hR]
  let e : {σ // P σ} ≃ (Fin (s + 1) → TopBoxActiveShape N) ×
      (Fin (s + 1) → ↥(topReadoutBox N)) :=
    (topBoxActiveTupleEquiv N s).trans
      ((Equiv.piCongrRight fun _ => topBoxContourActiveEquiv hN).trans
        ⟨fun f => (fun i => (f i).1, fun i => (f i).2), fun p i => (p.1 i, p.2 i),
          fun _ => rfl, fun _ => rfl⟩)
  exact Fintype.sum_equiv e _ _ fun σ => congrArg F (congrArg Subtype.val (e.symm_apply_apply σ).symm)

private theorem topBox_active_orientation_sum {N s : ℕ}
    (G : (Fin (s + 1) → Fin (2 * N)) → (Fin (s + 1) → Bool) → ℂ)
    (hG : ∀ k b, ¬ (∀ i, (k i).val = 0 → b i = false) → G k b = 0) :
    (∑ t : Fin (s + 1) → TopBoxActiveShape N,
      G (fun i => ⟨(t i).val.1.val - 1, by
        have := (t i).val.1.isLt
        have := (t i).property.1
        omega⟩)
        (fun i => (t i).val.2)) = ∑ k, ∑ b, G k b := by
  let P (u : (Fin (s + 1) → Fin (2 * N)) × (Fin (s + 1) → Bool)) :=
    ∀ i, (u.1 i).val = 0 → u.2 i = false
  let F (u : (Fin (s + 1) → Fin (2 * N)) × (Fin (s + 1) → Bool)) := G u.1 u.2
  let S : Finset ((Fin (s + 1) → Fin (2 * N)) × (Fin (s + 1) → Bool)) := Finset.univ.filter P
  have hP : (∑ u, F u) = ∑ k, ∑ b, G k b := Fintype.sum_prod_type F
  rw [← hP]
  have hS : (∑ u, F u) = ∑ u ∈ S, F u := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) (fun u _ hn => hG u.1 u.2 ?_)).symm
    exact fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  rw [hS, Finset.sum_subtype (p := P) S (by simp [S]) F]
  exact Fintype.sum_equiv (topBoxActiveOrientationEquiv N s) _ _ (fun _ => rfl)

private theorem topBox_bounded_shape_sum {N s : ℕ} {α : Type*} [Fintype α]
    (A : (Fin (s + 1) → ℕ) → (Fin (s + 1) → Bool) → ℂ)
    (V : (Fin (s + 1) → ℕ) → (Fin (s + 1) → Bool) → α → ℂ)
    (hA : ∀ k : Fin (s + 1) → Fin (2 * N), ∀ b,
      ¬ (∀ i, (k i).val = 0 → b i = false) → A (fun i => (k i).val + 1) b = 0)
    (c : ℂ) :
    (∑ t : Fin (s + 1) → TopBoxActiveShape N, ∑ x,
      (A (fun i => (t i).val.1.val) (fun i => (t i).val.2) * c) *
        V (fun i => (t i).val.1.val) (fun i => (t i).val.2) x) =
    c * ∑ k : Fin (s + 1) → Fin (2 * N), ∑ b : Fin (s + 1) → Bool,
      A (fun i => (k i).val + 1) b * ∑ x, V (fun i => (k i).val + 1) b x := by
  let G (k : Fin (s + 1) → Fin (2 * N)) (b : Fin (s + 1) → Bool) :=
    A (fun i => (k i).val + 1) b * ∑ x, V (fun i => (k i).val + 1) b x
  change _ = c * ∑ k, ∑ b, G k b
  rw [← topBox_active_orientation_sum G (fun k b h => mul_eq_zero_of_left (hA k b h) _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have ht : (fun i => (t i).val.1.val - 1 + 1) = (fun i => (t i).val.1.val) := by
    funext i
    have := (t i).property.1
    omega
  dsimp only [G, Fin.val_mk]
  rw [ht, ← mul_assoc, mul_comm c, Finset.mul_sum]

/-- The coefficient of the limiting clipped contour sum uses
exactly the finite positive degree, orientation and start indices
of the clipped plane determinant expression. -/
theorem topBoxPlaneClippedWord_eq_shape_sum {N s m : ℕ} (v d : ℝ)
    (hN : 0 < N) (hd : 0 < d) (w : Fin (2 * (m + 1)) → Leg) :
    topBoxPlaneClippedWord (m := m + 1) N v d s w =
      (((2 * (m + 1)).factorial : ℂ)⁻¹ * ((s + 1).factorial : ℂ)⁻¹) *
      ∑ k : Fin (s + 1) → Fin (2 * N), ∑ b : Fin (s + 1) → Bool,
        (∏ i, planeTopBareShapeActivity v ((k i).val + 1) (b i)) *
        ∑ x : Fin (s + 1) → ↥(topReadoutBox N), planeTopShapeBoxSelected
          (degree := fun i => (k i).val + 1)
          (planeCovariance 0 0)
          (fun z => planeTopBareShapeOffset ((k z.1).val + 1) (b z.1) z.2) w d x := by
  rw [topBoxPlaneClippedWord]
  have H := topBox_sum_eq_active_shape_sum (s := s) hN
    (fun σ => if ENNReal.ofReal (1 + Metric.diam (realPosition ''
        (↑(topBoxContourPositions σ) : Set Position))) < ENNReal.ofReal (1 + d)
      then topBoxPlaneContourCoefficient v σ w else 0) (by
    intro σ h
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hz : ∏ j, (σ j).activity v = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) ((σ i).activity_eq_zero_of_inactive v hi)
    simp only [topBoxPlaneContourCoefficient, hz, zero_mul, ite_self])
  rw [H]
  simp_rw [topBoxPlaneContourClipped_eq_shapeBoxSelected v d hd]
  let A (k : Fin (s + 1) → ℕ) (b : Fin (s + 1) → Bool) :=
    ∏ i, planeTopBareShapeActivity v (k i) (b i)
  let V (k : Fin (s + 1) → ℕ) (b : Fin (s + 1) → Bool)
      (x : Fin (s + 1) → ↥(topReadoutBox N)) :=
    planeTopShapeBoxSelected (degree := k) (planeCovariance 0 0)
      (fun z => planeTopBareShapeOffset (k z.1) (b z.1) z.2) w d x
  refine topBox_bounded_shape_sum A V (fun k b hn => ?_) _
  push Not at hn
  obtain ⟨i, hi, hb⟩ := hn
  have hb' : b i = true := Bool.eq_true_of_not_eq_false hb
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hb', planeTopBareShapeActivity])

end TiltedIsing.Impl.Reference.GMT17Native
