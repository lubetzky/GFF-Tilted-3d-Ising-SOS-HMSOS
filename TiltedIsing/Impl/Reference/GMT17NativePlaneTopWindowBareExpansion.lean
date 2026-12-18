-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowAverage
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareSupport
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowConfinement
import all TiltedIsing.Impl.Reference.GMT17NativePlaneBareKernels
import Mathlib.Tactic

/-! # The bare vertex on the shared contour-origin box -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical

/-- A rooted bare contour coefficient equals its sum over the common
box of starts when the complete input word lies in the box. Every
nonzero word contains the contour's start as one of its own sites. -/
theorem planeTopRestoredBareContour_eq_boxStarts {k N : ℕ}
    (offset : Fin k → Position) (hinj : Function.Injective offset)
    (base root : Fin k) (hbase : offset base = 0) (w : Fin k → Leg)
    (hw : ∀ j, (w j).1 ∈ topReadoutBox N) :
    planeTopRestoredBareContour offset root w =
      (∑ x ∈ topReadoutBox N, planeBareWordKernel (fun j => x + offset j) w) *
        ∏ j, fermiPhase (w j).2 (w j).1 := by
  let f (i : Fin k) := (w root).1 - offset i
  let G (x : Position) := planeBareWordKernel (fun j => x + offset j) w
  have hf : Function.Injective f := fun i j h => hinj (sub_right_injective h)
  have H (x : Position) (hx : G x ≠ 0) :
      x ∈ Finset.univ.image f ∧ x ∈ topReadoutBox N := by
    obtain ⟨σ, hσ⟩ := planeBareWordKernel_exists_perm_of_ne_zero hx
    have hx₁ : f (σ root) = x := by
      dsimp only [f]
      rw [← hσ root, add_sub_cancel_right]
    have hx₂ : (w (σ.symm base)).1 = x := by
      rw [← hσ (σ.symm base), Equiv.apply_symm_apply, hbase, add_zero]
    exact ⟨Finset.mem_image.mpr ⟨σ root, Finset.mem_univ _, hx₁⟩, hx₂ ▸ hw _⟩
  rw [planeTopRestoredBareContour]
  congr 1
  change (∑ i, G (f i)) = ∑ x ∈ topReadoutBox N, G x
  rw [← Finset.sum_image (f := G) hf.injOn]
  let S := (Finset.univ.image f) ∩ topReadoutBox N
  have h₁ : (∑ x ∈ S, G x) = ∑ x ∈ Finset.univ.image f, G x :=
    Finset.sum_subset Finset.inter_subset_left (fun x hx hxs => by
      by_contra hn
      exact hxs (Finset.mem_inter.mpr ⟨hx, (H x hn).2⟩))
  have h₂ : (∑ x ∈ S, G x) = ∑ x ∈ topReadoutBox N, G x :=
    Finset.sum_subset Finset.inter_subset_right (fun x hx hxs => by
      by_contra hn
      exact hxs (Finset.mem_inter.mpr ⟨(H x hn).1, hx⟩))
  exact h₁.symm.trans h₂

/-- A proper plane contour with a nonzero coefficient on a boxed
word satisfies the same length bound as a clipped torus contour. -/
theorem planeBareWordKernel_contourLength_le_of_box {k N : ℕ} (b : Bool) (x : Position)
    (w : Fin (2 * k) → Leg) (hw : ∀ j, (w j).1 ∈ topReadoutBox N)
    (hn : planeBareWordKernel (fun i => x + contourOffset b k i) w ≠ 0) :
    k ≤ 2 * N + 1 := by
  by_cases hk : k = 0
  · omega
  obtain ⟨σ, hσ⟩ := planeBareWordKernel_exists_perm_of_ne_zero hn
  have hpos (i : Fin (2 * k)) : x + contourOffset b k i ∈ topReadoutBox N := by
    rw [← show x + contourOffset b k (σ (σ.symm i)) = x + contourOffset b k i by simp,
      hσ]
    exact hw _
  let l : Fin (2 * k) := ⟨0, by omega⟩
  let r : Fin (2 * k) := ⟨2 * (k - 1), by omega⟩
  have hleft := (mem_topReadoutBox N _).mp (hpos l)
  have hright := (mem_topReadoutBox N _).mp (hpos r)
  have hdiv : (2 * (k - 1)) / 2 = k - 1 := by omega
  have hmod : (2 * (k - 1)) % 2 = 0 := by omega
  cases b
  · have hl := (abs_le.mp hleft.1).1
    have hr := (abs_le.mp hright.1).2
    simp [l, r, contourOffset, transverseDirection, bondDirection, e₁, e₂, hdiv, hmod] at hl hr
    omega
  · have hl := (abs_le.mp hleft.2).1
    have hr := (abs_le.mp hright.2).2
    simp [l, r, contourOffset, transverseDirection, bondDirection, e₁, e₂, hdiv, hmod] at hl hr
    omega

/-- The boxed quartic input is the signed sum of its four-site
plaquette coefficients over the permitted starts. -/
theorem planeBareQuarticKernel_eq_boxStarts {N : ℕ} (v : ℝ) (w : Fin 4 → Leg)
    (hw : ∀ j, (w j).1 ∈ topReadoutBox N) :
    planeBareQuarticKernel v w =
      (2 * plaquetteActivity v) * ∑ x ∈ topReadoutBox N,
        planeBareWordKernel (fun i => x + plaquetteOffset i) w := by
  have H := planeTopRestoredBareContour_eq_boxStarts plaquetteOffset (by decide) 0 0 rfl w hw
  rw [planeTopRestoredBareContour] at H
  have hF : (∏ j, fermiPhase (w j).2 (w j).1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => Complex.exp_ne_zero _)
  rw [planeBareQuarticKernel, mul_right_cancel₀ hF H]

/-- Both orientations of the boxed higher input use the same set of
starts and their original proper-contour activities. -/
theorem planeBareHigherKernel_eq_boxStarts {k N : ℕ} (hk : 0 < k)
    (v : ℝ) (w : Fin (2 * k) → Leg) (root : Fin (2 * k))
    (hw : ∀ j, (w j).1 ∈ topReadoutBox N) :
    planeBareHigherKernel v k root w =
      ∑ b : Bool, ((-1 : ℂ) ^ k * plaquetteActivity v ^ (k - 1) * bondPrefactor b ^ k) *
        ∑ x ∈ topReadoutBox N,
          planeBareWordKernel (fun i => x + contourOffset b k i) w := by
  unfold planeBareHigherKernel
  refine Finset.sum_congr rfl fun b _ => ?_
  let z : Fin (2 * k) := ⟨0, by omega⟩
  have hz : contourOffset b k z = 0 := by simp [z, contourOffset]
  have H := planeTopRestoredBareContour_eq_boxStarts (contourOffset b k)
    (contourOffset_injective b k) z root hz w hw
  rw [planeTopRestoredBareContour] at H
  have hF : (∏ j, fermiPhase (w j).2 (w j).1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => Complex.exp_ne_zero _)
  rw [mul_right_cancel₀ hF H]

/-- No plane bare vertex of higher length outside the common bound
can contribute to a word supported in the box. -/
theorem planeBareHigherKernel_eq_zero_of_box_length {k N : ℕ} (hk : 2 * N + 1 < k)
    (v : ℝ) (root : Fin (2 * k)) (w : Fin (2 * k) → Leg)
    (hw : ∀ j, (w j).1 ∈ topReadoutBox N) :
    planeBareHigherKernel v k root w = 0 := by
  rw [planeBareHigherKernel_eq_boxStarts (by omega) v w root hw]
  apply Finset.sum_eq_zero
  intro b _
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro x _
  by_contra hn
  exact (not_le_of_gt hk) (planeBareWordKernel_contourLength_le_of_box b x w hw hn)

/-- The outgoing full-diameter clip makes both the bare contour start
and its valence finite in the plane representation. -/
theorem planeBare_degree_le_of_word_box {d N : ℕ} (a : ℝ)
    (w : Fin (2 * (d + 1)) → Leg) (hw : ∀ i, (w i).1 ∈ topReadoutBox N)
    (hn : planeBare a d w ≠ 0) : d = 1 ∨ (2 ≤ d ∧ d ≤ 2 * N) := by
  rcases d with _ | _ | d
  · exact False.elim (hn rfl)
  · exact Or.inl rfl
  · right
    refine ⟨by omega, ?_⟩
    by_contra h
    apply hn
    change planeBareHigherKernel (bareCoordinate a) (d + 3) 0 w = 0
    exact planeBareHigherKernel_eq_zero_of_box_length (by omega) _ _ w hw

end TiltedIsing.Impl.Reference.GMT17Native
