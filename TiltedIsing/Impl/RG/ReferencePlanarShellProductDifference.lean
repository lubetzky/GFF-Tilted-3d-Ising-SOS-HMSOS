-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellPoisson
import Mathlib.Tactic

/-! # Close-lift comparison for finite products of reference shells

The marked-line telescoping estimate propagates the shell image gain through a
finite product. The remaining density comparison also needs the Gaussian
potential lines, determinant minors and the weighted far-region estimates.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A uniform relative line error propagates through a finite product with one
marked line for each factor. -/
theorem referencePlanar_norm_prod_sub_le_marked
    {ι : Type*} (S : Finset ι) (t p : ι → ℂ) (A : ι → ℝ) (e : ℝ)
    (he : 0 ≤ e) (ht : ∀ i ∈ S, ‖t i‖ ≤ A i) (hp : ∀ i ∈ S, ‖p i‖ ≤ A i)
    (hd : ∀ i ∈ S, ‖t i - p i‖ ≤ e * A i) :
    ‖(∏ i ∈ S, t i) - (∏ i ∈ S, p i)‖ ≤
      (S.card : ℝ) * e * ∏ i ∈ S, A i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hAt : 0 ≤ A i := (norm_nonneg _).trans (ht i (Finset.mem_insert_self _ _))
    have hrest j (hj : j ∈ S) : j ∈ insert i S := Finset.mem_insert.mpr (Or.inr hj)
    have hprod : ‖∏ j ∈ S, t j‖ ≤ ∏ j ∈ S, A j := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ht j (hrest j hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    have hsplit :
        t i * (∏ j ∈ S, t j) - p i * (∏ j ∈ S, p j) =
          (t i - p i) * (∏ j ∈ S, t j) +
          p i * ((∏ j ∈ S, t j) - (∏ j ∈ S, p j)) := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    calc
      _ ≤ (e * A i) * (∏ j ∈ S, A j) +
          A i * ((S.card : ℝ) * e * (∏ j ∈ S, A j)) :=
        add_le_add
          (mul_le_mul (hd i (Finset.mem_insert_self _ _)) hprod (norm_nonneg _)
            (mul_nonneg he hAt))
          (mul_le_mul (hp i (Finset.mem_insert_self _ _))
            (ih (fun j hj => ht j (hrest j hj)) (fun j hj => hp j (hrest j hj))
              (fun j hj => hd j (hrest j hj))) (norm_nonneg _) hAt)
      _ = _ := by ring

/-- At close lifts, the actual finite Fourier shell product differs from the
planar shell product by a sum of marked-line errors with the image gain. -/
theorem referencePlanar_finiteShell_product_sub_planar_bound
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {ι : Type*} (S : Finset ι) (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ)
        (chirality : ι → Bool) (x : ι → ℝ × ℝ) (A : ι → ℝ),
      h ≤ N → cstar ≤ L * (2 : ℝ) ^ h →
      (∀ i ∈ S, ‖x i‖ ≤ L / 4) →
      (∀ i ∈ S, 1 ≤ A i) →
      (∀ i ∈ S, ‖referenceDensityFiniteTorusShellKernel L hL N h (chirality i) (x i)‖ ≤ A i) →
      (∀ i ∈ S, ‖shellInverseFourierInterpolation
        (referenceDensityShellProfilePropagator h (chirality i)) (-x i)‖ ≤ A i) →
      ‖(∏ i ∈ S, referenceDensityFiniteTorusShellKernel L hL N h (chirality i) (x i)) -
        (∏ i ∈ S, shellInverseFourierInterpolation
          (referenceDensityShellProfilePropagator h (chirality i)) (-x i))‖ ≤
        (S.card : ℝ) * (C * (2 : ℝ) ^ h *
          Real.exp (-c * Real.sqrt ((2 : ℝ) ^ h * L))) * ∏ i ∈ S, A i := by
  obtain ⟨C, c, hC, hc, hb⟩ := referenceTorus_finiteShell_sub_planar_bound cstar hcstar
  refine ⟨C, c, hC, hc, ?_⟩
  intro ι S L hL N h chirality x A hh hs hx hA ht hp
  apply referencePlanar_norm_prod_sub_le_marked S _ _ A _ (by positivity) ht hp
  intro i hi
  exact (hb L hL N h (chirality i) (x i) hh hs (hx i hi)).trans
    (le_mul_of_one_le_right (by positivity) (hA i hi))

end TiltedIsing.Impl.RG
