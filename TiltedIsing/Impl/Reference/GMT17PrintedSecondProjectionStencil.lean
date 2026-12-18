-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondProjectionMass
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondRemainderContraction
import Mathlib.Tactic

/-! # Kinetic stencil and collapsed quartic in the resolved child support -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native
open scoped ENNReal

/-- Positions of the anchored symmetric quadratic stencil of (6.10). -/
def secondStencilOffset : Fin 5 → Position := ![0, e₁, -e₁, e₂, -e₂]

/-- Coefficients of the anchored jet, before subtracting it from the child. -/
noncomputable def secondStencilWeight (w : Fin 2 → Leg) : Fin 5 → ℂ :=
  let x := (w 1).1 - (w 0).1
  ![1, (x.1 : ℂ) / 2, -(x.1 : ℂ) / 2, (x.2 : ℂ) / 2, -(x.2 : ℂ) / 2]

/-- The entire two-slot point word for a single term of the jet. -/
def secondStencilWord (w : Fin 2 → Leg) (j : Fin 5) : Fin 2 → Leg :=
  ![w 0, ((w 0).1 + secondStencilOffset j, (w 1).2)]

/-- The localized quartic moves all four fields to the first field's site. -/
def secondCollapsedWord (w : Fin 4 → Leg) : Fin 4 → Leg :=
  fun i => ((w 0).1, (w i).2)

/-- The resolved quadratic weights give the same second field as the exact
symmetric jet in the recursive preparation. -/
theorem secondStencil_sum_field_eq (w : Fin 2 → Leg) :
    (∑ j, secondStencilWeight w j • planeFieldAt (secondStencilWord w j 1)) =
      planeFieldJet (w 0).1 (w 1).1 (w 1).2 := by
  ext a
  simp only [Fin.sum_univ_succ, Finset.sum_empty, Finset.univ_eq_empty,
    secondStencilWord, secondStencilWeight, secondStencilOffset, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.cons_val_one, add_zero, planeFieldJet, planeFieldGradient,
    planeFieldDifference, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul,
    sub_eq_add_neg, Finsupp.neg_apply]
  ring

private theorem secondStencilOffset_norm_le (j : Fin 5) :
    ‖realPosition (secondStencilOffset j)‖ ≤ 1 := by
  fin_cases j <;> norm_num [secondStencilOffset, e₁, e₂, realPosition, Prod.norm_def, Real.norm_eq_abs]

private theorem inputDistance_le_moment {n : ℕ} (w : Fin n → Leg) (i j : Fin n) :
    dist (realPosition (w i).1) (realPosition (w j).1) ≤
      planeTopSupportMoment (Finset.univ.image w) - 1 := by
  let S := (Finset.univ.image w).image (realPosition ∘ Prod.fst)
  have hmem (k : Fin n) : realPosition (w k).1 ∈ (S : Set (ℝ × ℝ)) :=
    Finset.mem_image.mpr ⟨w k, Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩, rfl⟩
  simpa only [planeTopSupportMoment, S, add_sub_cancel_left] using
    Metric.dist_le_diam_of_mem S.finite_toSet.isBounded (hmem i) (hmem j)

/-- A resolved kinetic coefficient costs at most one original spatial
moment, uniformly in the two colors, including mixed-color words. -/
theorem secondStencilWeight_norm_le (w : Fin 2 → Leg) (j : Fin 5) :
    ‖secondStencilWeight w j‖ ≤ planeTopSupportMoment (Finset.univ.image w) := by
  let x := (w 1).1 - (w 0).1
  let M := planeTopSupportMoment (Finset.univ.image w)
  have hM : 1 ≤ M := by unfold M planeTopSupportMoment; linarith [Metric.diam_nonneg (s :=
    (↑((Finset.univ.image w).image (realPosition ∘ Prod.fst)) : Set (ℝ × ℝ)))]
  have hx : ‖realPosition x‖ ≤ M - 1 := by
    rw [← planeTopDist_eq]
    exact inputDistance_le_moment w 1 0
  have h₁ : |(x.1 : ℝ)| ≤ M - 1 :=
    (le_max_left _ _ : |(x.1 : ℝ)| ≤ ‖realPosition x‖).trans hx
  have h₂ : |(x.2 : ℝ)| ≤ M - 1 :=
    (le_max_right _ _ : |(x.2 : ℝ)| ≤ ‖realPosition x‖).trans hx
  have hcoord (n : ℤ) (hn : |(n : ℝ)| ≤ M - 1) : ‖(n : ℂ) / 2‖ ≤ M := by
    rw [norm_div, Complex.norm_ofNat, ← Complex.ofReal_intCast, Complex.norm_real,
      Real.norm_eq_abs]
    linarith only [hM, hn]
  fin_cases j
  · simpa [secondStencilWeight] using hM
  · change ‖(x.1 : ℂ) / 2‖ ≤ M
    exact hcoord x.1 h₁
  · change ‖-(x.1 : ℂ) / 2‖ ≤ M
    rw [neg_div, norm_neg]
    exact hcoord x.1 h₁
  · change ‖(x.2 : ℂ) / 2‖ ≤ M
    exact hcoord x.2 h₂
  · change ‖-(x.2 : ℂ) / 2‖ ≤ M
    rw [neg_div, norm_neg]
    exact hcoord x.2 h₂

/-- The support of each resolved kinetic stencil term has diameter at most
one, even though its coefficient only has a bound in the old moment. -/
theorem secondStencilWord_moment_le (w : Fin 2 → Leg) (j : Fin 5) :
    planeTopSupportMoment (Finset.univ.image (secondStencilWord w j)) ≤ 2 := by
  let v := secondStencilWord w j
  have h (i k : Fin 2) : dist (realPosition (v i).1) (realPosition (v k).1) ≤ 1 := by
    have h10 : dist (realPosition (v 1).1) (realPosition (v 0).1) ≤ 1 := by
      rw [planeTopDist_eq]
      change ‖realPosition ((w 0).1 + secondStencilOffset j - (w 0).1)‖ ≤ 1
      rw [add_sub_cancel_left]
      exact secondStencilOffset_norm_le j
    fin_cases i <;> fin_cases k
    · simp
    · rw [dist_comm]; exact h10
    · exact h10
    · simp
  unfold planeTopSupportMoment
  have hd : Metric.diam (↑((Finset.univ.image v).image (realPosition ∘ Prod.fst)) :
      Set (ℝ × ℝ)) ≤ 1 := by
    apply Metric.diam_le_of_forall_dist_le (by norm_num)
    intro x hx y hy
    rw [Finset.mem_coe, Finset.image_image, Finset.mem_image] at hx hy
    obtain ⟨i, _, rfl⟩ := hx
    obtain ⟨k, _, rfl⟩ := hy
    exact h i k
  change 1 + _ ≤ 2
  linarith only [hd]

/-- Repeated colors are retained in the resolved onsite quartic. Its
support moment is one regardless of the original displacements. -/
theorem secondCollapsedWord_moment_le (w : Fin 4 → Leg) :
    planeTopSupportMoment (Finset.univ.image (secondCollapsedWord w)) ≤ 1 := by
  unfold planeTopSupportMoment
  have hd : Metric.diam (↑((Finset.univ.image (secondCollapsedWord w)).image
      (realPosition ∘ Prod.fst)) : Set (ℝ × ℝ)) ≤ 0 := by
    apply Metric.diam_le_of_forall_dist_le le_rfl
    intro x hx y hy
    rw [Finset.mem_coe, Finset.image_image, Finset.mem_image] at hx hy
    obtain ⟨i, _, rfl⟩ := hx
    obtain ⟨k, _, rfl⟩ := hy
    change dist (realPosition (w 0).1) (realPosition (w 0).1) ≤ 0
    simp
  linarith only [hd]

end TiltedIsing.Impl.Reference.GMT17Printed
