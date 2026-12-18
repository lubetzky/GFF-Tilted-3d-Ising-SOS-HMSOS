-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates
public import TiltedIsing.Impl.RG.TorusFirstTreesQuotientGeometry
public import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedWeights
import Mathlib.Tactic

/-! # Weighted convolution on the physical quotient

The receiving leg is an outgoing kernel convolved with a section resolvent column. This lemma
keeps the stretched-exponential quotient weight through that convolution; it is the finite
quotient counterpart of `uvKernelConv_weighted_l1` on the plane.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Lozenge

/-- The spatial weight on a torus quotient at the physical Euclidean quotient distance. -/
@[expose] noncomputable def uvQuotientSpatialWeight
    (Γ : AddSubgroup (ℤ × ℤ)) (a : ℝ) (q : (ℤ × ℤ) ⧸ Γ) : ℝ :=
  Real.exp (a * Real.sqrt (infraredTorusDistance Γ q))

/-- The quotient weight is submultiplicative. -/
theorem uvQuotientSpatialWeight_add_le
    (Γ : AddSubgroup (ℤ × ℤ)) {a : ℝ} (ha : 0 ≤ a)
    (q r : (ℤ × ℤ) ⧸ Γ) :
    uvQuotientSpatialWeight Γ a (q + r) ≤
      uvQuotientSpatialWeight Γ a q * uvQuotientSpatialWeight Γ a r := by
  unfold uvQuotientSpatialWeight
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    a * Real.sqrt (infraredTorusDistance Γ (q + r)) ≤
        a * (Real.sqrt (infraredTorusDistance Γ q) +
          Real.sqrt (infraredTorusDistance Γ r)) :=
      mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt (torusFirstTrees_quotientDistance_add_le Γ q r)).trans
          (real_sqrt_add_le_add_sqrt (infraredTorusDistance_nonneg Γ q)
            (infraredTorusDistance_nonneg Γ r))) ha
    _ = _ := by ring

/-- A finite quotient convolution preserves the product bound for weighted `ℓ¹` masses. -/
theorem uvFiniteQuotientConv_weightedMass_le
    {Q : Type*} [AddCommGroup Q] [Fintype Q]
    (weight : Q → ℝ) (hw : ∀ x, 0 ≤ weight x)
    (hsub : ∀ x y, weight (x + y) ≤ weight x * weight y)
    (f g : Q → ℂ) :
    (∑ x : Q, weight x * ‖∑ y : Q, f (x - y) * g y‖) ≤
      (∑ x : Q, weight x * ‖f x‖) *
        (∑ x : Q, weight x * ‖g x‖) := by
  let F : Q → ℝ := fun x => weight x * ‖f x‖
  let G : Q → ℝ := fun x => weight x * ‖g x‖
  let e : Q × Q ≃ Q × Q := {
    toFun := fun p => (p.1 - p.2, p.2)
    invFun := fun p => (p.1 + p.2, p.2)
    left_inv := by intro p; simp
    right_inv := by intro p; simp
  }
  have hReindex :
      (∑ x : Q, ∑ y : Q, F (x - y) * G y) =
      (∑ x : Q, F x) * (∑ y : Q, G y) := by
    calc
      _ = ∑ y : Q, ∑ x : Q, F (x - y) * G y := by rw [Finset.sum_comm]
      _ = ∑ y : Q, ∑ x : Q, F x * G y := by
        apply Finset.sum_congr rfl
        intro y hy
        let tr : Q ≃ Q := {
          toFun := fun x => x - y
          invFun := fun x => x + y
          left_inv := by intro x; simp
          right_inv := by intro x; simp
        }
        simpa [tr] using (tr.sum_comp (fun x => F x * G y))
      _ = ∑ y : Q, (∑ x : Q, F x) * G y := by
        apply Finset.sum_congr rfl
        intro y hy
        rw [← Finset.sum_mul]
      _ = _ := by rw [Finset.mul_sum]
  have hconv (x : Q) :
      ‖∑ y : Q, f (x - y) * g y‖ ≤
        ∑ y : Q, ‖f (x - y)‖ * ‖g y‖ := by
    calc
      _ ≤ ∑ y : Q, ‖f (x - y) * g y‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_mul]
  calc
    _ ≤ ∑ x : Q, weight x *
        (∑ y : Q, ‖f (x - y)‖ * ‖g y‖) := by
      apply Finset.sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left (hconv x) (hw x)
    _ = ∑ x : Q, ∑ y : Q,
        weight x * (‖f (x - y)‖ * ‖g y‖) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mul_sum]
    _ = ∑ x : Q, ∑ y : Q,
        (weight x * ‖f (x - y)‖) * ‖g y‖ := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      ring
    _ ≤ ∑ x : Q, ∑ y : Q,
        (weight (x - y) * ‖f (x - y)‖) * (weight y * ‖g y‖) := by
      apply Finset.sum_le_sum
      intro x hx
      apply Finset.sum_le_sum
      intro y hy
      have hwxy : weight x ≤ weight (x - y) * weight y := by
        simpa only [sub_add_cancel] using hsub (x - y) y
      calc
        (weight x * ‖f (x - y)‖) * ‖g y‖ ≤
            (weight (x - y) * weight y) * ‖f (x - y)‖ * ‖g y‖ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hwxy (norm_nonneg _)) (norm_nonneg _)
        _ = (weight (x - y) * ‖f (x - y)‖) *
            (weight y * ‖g y‖) := by ring
    _ = _ := by simpa only [F, G] using hReindex

/-- The same convolution estimate for the torus stretched-exponential weight. -/
theorem uvFiniteQuotientConv_spatialWeightedMass_le
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)] {a : ℝ} (ha : 0 ≤ a)
    (f g : (ℤ × ℤ) ⧸ Γ → ℂ) :
    (∑ x, uvQuotientSpatialWeight Γ a x *
      ‖∑ y, f (x - y) * g y‖) ≤
      (∑ x, uvQuotientSpatialWeight Γ a x * ‖f x‖) *
        (∑ x, uvQuotientSpatialWeight Γ a x * ‖g x‖) := by
  exact uvFiniteQuotientConv_weightedMass_le
    (uvQuotientSpatialWeight Γ a)
    (fun x => Real.exp_nonneg _)
    (uvQuotientSpatialWeight_add_le Γ ha)
    f g

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

