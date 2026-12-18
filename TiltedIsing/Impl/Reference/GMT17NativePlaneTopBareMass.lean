-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareSupport
import all TiltedIsing.Impl.Reference.GMT17NativeFixedPlacementLimit
import all TiltedIsing.Impl.Reference.GMT17NativePlaneBareKernels
import Mathlib.Tactic

/-! # Pinned absolute mass of the bare plane vertices

At any specified leg, the ordered bare contour sum has a degree-uniform
exponential bound. The permutation count in the determinant is paid
by the input factorial. Fixing one leg removes the translation sum.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical

/-- Ordered leg words with a declared leg fixed. -/
abbrev PlanePinnedWord (n : ℕ) (j : Fin n) (a : Leg) :=
  {w : Fin n → Leg // w j = a}

private theorem norm_fermiPhase_eq_one (γ : Fin 4) (x : Position) :
    ‖fermiPhase γ x‖ = 1 := by
  rw [fermiPhase, positionCharacter, Complex.norm_exp]
  simp

private theorem norm_constantSiteVector_eq_one (x : Position) (γ : Fin 4) :
    ‖constantSiteVector x γ‖ = 1 := by
  rw [constantSiteVector, norm_mul, norm_fermiPhase_eq_one, mul_one]
  fin_cases γ <;> simp [fermiPrefactor]

private theorem norm_bondPrefactor_eq_one (b : Bool) : ‖bondPrefactor b‖ = 1 := by
  cases b <;> simp [bondPrefactor]

private theorem planeBareWordKernel_norm_le_matching {n : ℕ} (p : Fin n → Position)
    (w : Fin n → Leg) :
    ‖planeBareWordKernel p w‖ ≤ (n.factorial : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin n), if ∀ t, p (σ t) = (w t).1 then 1 else 0 := by
  classical
  rw [planeBareWordKernel, Matrix.det_apply', norm_mul, norm_mul,
    norm_inv, Complex.norm_natCast, norm_prod]
  simp only [norm_inv, norm_fermiPhase_eq_one, inv_one, Finset.prod_const_one, mul_one]
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  by_cases h : ∀ t, p (σ t) = (w t).1
  · have hσ : ‖(((Equiv.Perm.sign σ : ℤ) : ℂ))‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [norm_mul, hσ, one_mul, norm_prod, ite_eq_left h]
    simp only [Matrix.of_apply, h, ite_true, norm_constantSiteVector_eq_one, Finset.prod_const_one, le_refl]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have hz : (∏ t, (Matrix.of fun i j =>
        if p i = (w j).1 then constantSiteVector (p i) (w j).2 else 0) (σ t) t) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hz]
    simp [h]

private theorem pinned_matching_card_le {n : ℕ} (offset : Fin n → Position)
    (q : Fin n) (a : Leg) (P : Finset (PlanePinnedWord n q a))
    (σ : Equiv.Perm (Fin n)) :
    (∑ w ∈ P, if ∃ x : Position, ∀ i, x + offset (σ i) = (w.1 i).1
      then (1 : ℝ) else 0) ≤ (4 : ℝ) ^ n := by
  classical
  let S := P.filter fun w => ∃ x : Position, ∀ i, x + offset (σ i) = (w.1 i).1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  change (S.card : ℝ) ≤ 4 ^ n
  have hinj : Set.InjOn (fun w : PlanePinnedWord n q a => fun i => (w.1 i).2) ↑S := by
    intro w hw v hv h
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hw).2
    obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hv).2
    have hp : x = y := add_right_cancel <| by rw [hx q, hy q, w.2, v.2]
    apply Subtype.ext
    funext i
    exact Prod.ext (by rw [← hx i, ← hy i, hp]) (congrFun h i)
  have hc : S.card ≤ Fintype.card (Fin n → Fin 4) := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_univ _
  simp only [Fintype.card_fun, Fintype.card_fin] at hc
  exact_mod_cast hc

private theorem pinned_matching_anchor_sum_le {n : ℕ} (offset : Fin n → Position)
    (hoff : Function.Injective offset) (q : Fin n) (a : Leg)
    (P : Finset (PlanePinnedWord n q a)) (σ : Equiv.Perm (Fin n)) (root : Fin n) :
    (∑ w ∈ P, ∑ i : Fin n,
      if ∀ t, (w.1 root).1 - offset i + offset (σ t) = (w.1 t).1
      then (1 : ℝ) else 0) ≤ (4 : ℝ) ^ n := by
  classical
  refine le_trans (Finset.sum_le_sum fun w _ => ?_) (pinned_matching_card_le offset q a P σ)
  by_cases h : ∃ x : Position, ∀ t, x + offset (σ t) = (w.1 t).1
  · rw [ite_eq_left h, ← Finset.sum_filter]
    have hsub : (Finset.univ.filter fun i : Fin n =>
        ∀ t, (w.1 root).1 - offset i + offset (σ t) = (w.1 t).1) ⊆ {σ root} := by
      intro i hi
      have he := (Finset.mem_filter.mp hi).2 root
      rw [Finset.mem_singleton]
      apply hoff
      change (w.1 root).1 - offset i + offset (σ root) = (w.1 root).1 at he
      exact (sub_eq_zero.mp (show offset (σ root) - offset i = 0 by
        calc
          _ = ((w.1 root).1 - offset i + offset (σ root)) - (w.1 root).1 := by abel
          _ = 0 := by rw [he, sub_self])).symm
    have hc := Finset.card_le_card hsub
    simpa using (show (((Finset.univ.filter fun i : Fin n =>
      ∀ t, (w.1 root).1 - offset i + offset (σ t) = (w.1 t).1).card : ℝ)) ≤ 1 by
        exact_mod_cast (show _ ≤ (1 : ℕ) by simpa using hc))
  · rw [ite_eq_right h]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (fun hi => h ⟨(w.1 root).1 - offset i, hi⟩)

/-- Bounding the ordered determinant by its permutations and then
pinning one field pays the entire input factorial. -/
theorem planeBareWordKernel_pinned_sum_norm_le {n : ℕ} (offset : Fin n → Position)
    (hoff : Function.Injective offset) (q root : Fin n) (a : Leg)
    (P : Finset (PlanePinnedWord n q a)) :
    (∑ w ∈ P, ‖∑ i : Fin n, planeBareWordKernel
      (fun j => (w.1 root).1 - offset i + offset j) w.1‖) ≤ (4 : ℝ) ^ n := by
  classical
  refine (Finset.sum_le_sum fun w _ => norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun i _ =>
    planeBareWordKernel_norm_le_matching _ w.1).trans ?_
  simp only [← Finset.mul_sum]
  rw [show (∑ w ∈ P, ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n),
       if ∀ t, (w.1 root).1 - offset i + offset (σ t) = (w.1 t).1 then (1 : ℝ) else 0) =
      ∑ σ : Equiv.Perm (Fin n), ∑ w ∈ P, ∑ i : Fin n,
        if ∀ t, (w.1 root).1 - offset i + offset (σ t) = (w.1 t).1 then 1 else 0 by
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ)]
        exact Finset.sum_comm]
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * ∑ _σ : Equiv.Perm (Fin n), (4 : ℝ) ^ n := by
      gcongr with σ
      exact pinned_matching_anchor_sum_le offset hoff q a P σ root
    _ = 4 ^ n := by simp [Fintype.card_perm, Nat.factorial_ne_zero]

private theorem top_contourOffset_injective (b : Bool) (k : ℕ) :
    Function.Injective (contourOffset b k) := by
  intro i j h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  apply Fin.ext
  cases b <;>
    simp [contourOffset, transverseDirection, bondDirection, e₁, e₂] at h₁ h₂ <;>
    omega

/-- The bare input has a pinned ordered-word bound exponential in the
degree at every real quartic coordinate. The factor two counts the
two directions. This estimate is uniform in the position and color
of the pinned leg. -/
theorem planeBare_pinned_sum_norm_le (a : ℝ) {k : ℕ}
    (q : Fin (2 * (k + 1))) (g : Leg) (P : Finset (PlanePinnedWord (2 * (k + 1)) q g)) :
    (∑ w ∈ P, ‖planeBare a k w.1‖) ≤
      2 * (|bareCoordinate a| / 32) ^ k * (4 : ℝ) ^ (2 * (k + 1)) := by
  classical
  have hα : ‖plaquetteActivity (bareCoordinate a)‖ = |bareCoordinate a| / 32 := by
    simp [plaquetteActivity]
  cases k with
  | zero => simp [planeBare]
  | succ k =>
    cases k with
    | zero =>
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      simp only [planeBare, planeBareQuarticKernel, norm_mul, h2, hα, ← Finset.mul_sum]
      have hcoeff : 0 ≤ (2 : ℝ) * (|bareCoordinate a| / 32) := by positivity
      simpa only [Nat.zero_add, pow_one] using mul_le_mul_of_nonneg_left
        (planeBareWordKernel_pinned_sum_norm_le plaquetteOffset (by decide) q 0 g P) hcoeff
    | succ k =>
      simp only [planeBare, planeBareHigherKernel]
      refine (Finset.sum_le_sum fun w _ => norm_sum_le _ _).trans ?_
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, norm_bondPrefactor_eq_one,
        one_mul, mul_one, hα, show k + 3 - 1 = k + 1 + 1 by omega]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
      calc
        _ ≤ ∑ _ : Bool, (|bareCoordinate a| / 32) ^ (k + 1 + 1) *
            4 ^ (2 * (k + 1 + 1 + 1)) := by
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum fun b _ =>
            planeBareWordKernel_pinned_sum_norm_le (contourOffset b (k + 3))
              (top_contourOffset_injective b _) q 0 g P
        _ = _ := by simp; ring

end TiltedIsing.Impl.Reference.GMT17Native
