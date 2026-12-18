-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialWindowCompensator
import Mathlib.Tactic

/-! # Uniform onsite compensator mass on the principal section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix Transfer
open scoped Classical

private theorem sectionSingle_rowMass_le {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (b w : X → I) (hb : Function.Injective b) (c : ℂ) (i : I) :
    (∑ j : I, ‖∑ x : X, Matrix.single (b x) (w x) c i j‖) ≤ ‖c‖ := by
  classical
  have h (x : X) : (∑ j : I, ‖Matrix.single (b x) (w x) c i j‖) =
      if b x = i then ‖c‖ else 0 := by
    by_cases hi : b x = i
    · rw [ite_eq_left hi]
      calc
        _ = ∑ j : I, if j = w x then ‖c‖ else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j = w x <;> simp [hi, hj, Ne.symm]
        _ = _ := by simp
    · simp [hi]
  calc
    _ ≤ ∑ j : I, ∑ x : X, ‖Matrix.single (b x) (w x) c i j‖ :=
      Finset.sum_le_sum fun j _ => norm_sum_le _ _
    _ = ∑ x : X, if b x = i then ‖c‖ else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => h x
    _ ≤ ‖c‖ := by
      by_cases hi : ∃ x, b x = i
      · obtain ⟨x, hx⟩ := hi
        rw [Finset.sum_eq_single x]
        · simp [hx]
        · intro u _ hu
          exact ite_eq_right fun he => hu (hb (he.trans hx.symm))
        · simp
      · simp [not_exists.mp hi]

private theorem sectionOnsite_mass
    {I X K : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Fintype K]
    (b w : K → X → I) (c : K → ℂ)
    (hb : ∀ k, Function.Injective (b k)) (hw : ∀ k, Function.Injective (w k))
    (J : Matrix I I ℂ)
    (hJ : ∀ i j, J i j = ∑ k, ∑ x, Matrix.single (b k x) (w k x) (c k) i j) :
    (∀ i, ∑ j, ‖J i j‖ ≤ ∑ k, ‖c k‖) ∧ (∀ j, ∑ i, ‖J i j‖ ≤ ∑ k, ‖c k‖) := by
  classical
  constructor
  · intro i
    calc
      _ ≤ ∑ j : I, ∑ k, ‖∑ x, Matrix.single (b k x) (w k x) (c k) i j‖ := by
        simp only [hJ]
        exact Finset.sum_le_sum fun j _ => norm_sum_le _ _
      _ ≤ _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun k _ => sectionSingle_rowMass_le _ _ (hb k) _ _
  · intro j
    have hJT (i) : J i j = ∑ k, ∑ x, Matrix.single (w k x) (b k x) (c k) j i := by
      rw [hJ]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro x _
      simp only [Matrix.single_apply, and_comm]
    calc
      _ ≤ ∑ i : I, ∑ k, ‖∑ x, Matrix.single (w k x) (b k x) (c k) j i‖ := by
        simp only [hJT]
        exact Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ ≤ _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun k _ => sectionSingle_rowMass_le _ _ (hw k) _ _

/-- The exact finite principal compensator is onsite. Its row and column
masses are bounded by the sum of its six jet coefficients, independently
of the number and choice of section sites. -/
theorem uvPrincipalWindowCompensator_onsite_mass
    {m : ℕ} (P : PhysicalDispersionSetup) (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) :
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let q := ∑ k : Fin 2 × Option (Fin 2), ‖lastMode_compensatingJetCoefficient P k.1 k.2‖
    (∀ i, ∑ j, ‖J i j‖ ≤ q) ∧ (∀ j, ∑ i, ‖J i j‖ ≤ q) ∧
      (∀ i j, J i j ≠ 0 → (ix i).2 = (ix j).2) := by
  classical
  intro J q
  let b (k : Fin 2 × Option (Fin 2)) (x : V) :=
    ix.symm ((jetBlackLabel k.1, JetMultiIndex.zero), x)
  let w (k : Fin 2 × Option (Fin 2)) (x : V) :=
    ix.symm ((jetWhiteLabel k.1, k.2.elim JetMultiIndex.zero JetMultiIndex.unit), x)
  let c (k : Fin 2 × Option (Fin 2)) := lastMode_compensatingJetCoefficient P k.1 k.2
  have hb (k) : Function.Injective (b k) := fun x y h =>
    congrArg Prod.snd (ix.symm.injective h)
  have hw (k) : Function.Injective (w k) := fun x y h =>
    congrArg Prod.snd (ix.symm.injective h)
  have hJ (i j) : J i j = ∑ k, ∑ x, Matrix.single (b k x) (w k x) (c k) i j := by
    simp only [J, vacuumPlanarSpatial_windowCompensator, Matrix.sum_apply, b, w, c]
  have hm := sectionOnsite_mass b w c hb hw J hJ
  have hq : (∑ k, ‖c k‖) = q := rfl
  rw [hq] at hm
  refine ⟨hm.1, hm.2, ?_⟩
  intro i j hne
  by_contra h
  apply hne
  rw [hJ]
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun x _ => ?_
  rw [Matrix.single_apply, ite_eq_right]
  rintro ⟨hi, hj⟩
  subst i
  subst j
  exact h (by simp [b, w])

/-- For UV scales at most one, the six onsite coefficients cost
at most six times the norm of the physical compensating parameter. -/
theorem uvPrincipalCompensatorCoefficient_mass_le (P : PhysicalDispersionSetup)
    (hs : P.s0.val ≤ 1) :
    (∑ k : Fin 2 × Option (Fin 2), ‖lastMode_compensatingJetCoefficient P k.1 k.2‖) ≤
      6 * ‖P.y‖ := by
  have hn : ‖P.y.1‖ ≤ ‖P.y‖ ∧ ‖P.y.2.1‖ ≤ ‖P.y‖ ∧ ‖P.y.2.2‖ ≤ ‖P.y‖ := by
    simp only [Prod.norm_def]
    exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have h (w : Fin 2) (k : Option (Fin 2)) : ‖lastMode_compensatingJetCoefficient P w k‖ ≤ ‖P.y‖ := by
    cases k with
    | none =>
      have hh := (mul_le_mul_of_nonneg_right hs (norm_nonneg P.y.1)).trans
        (by simpa only [one_mul] using hn.1)
      fin_cases w <;> simpa [lastMode_compensatingJetCoefficient, norm_mul, Complex.norm_real,
        abs_of_pos P.s0.property] using hh
    | some a =>
      fin_cases a <;> fin_cases w <;>
        simp [lastMode_compensatingJetCoefficient, hn.2.1, hn.2.2]
  calc
    _ ≤ ∑ _ : Fin 2 × Option (Fin 2), ‖P.y‖ := Finset.sum_le_sum fun k _ => h k.1 k.2
    _ = _ := by simp [Fintype.card_prod]

/-- Dressing the onsite compensator by the two slot scales charges one
power of the UV scale to every coefficient, including the two slopes. -/
theorem uvPrincipalWindowCompensator_rescaled_mass
    {m : ℕ} (P : PhysicalDispersionSetup) (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) :
    let d (i : Fin m) : ℂ := (P.s0.val : ℂ) ^ (ix i).1.2.order
    let D := Matrix.diagonal d
    let J := D * vacuumPlanarSpatial_windowCompensator P V ix * D
    let q := 6 * P.s0.val * ‖P.y‖
    (∀ i, ∑ j, ‖J i j‖ ≤ q) ∧ (∀ j, ∑ i, ‖J i j‖ ≤ q) ∧
      (∀ i j, J i j ≠ 0 → (ix i).2 = (ix j).2) := by
  classical
  intro d D J q
  let α (k : Fin 2 × Option (Fin 2)) := k.2.elim JetMultiIndex.zero JetMultiIndex.unit
  let b (k : Fin 2 × Option (Fin 2)) (x : V) := ix.symm ((jetBlackLabel k.1, JetMultiIndex.zero), x)
  let w (k : Fin 2 × Option (Fin 2)) (x : V) := ix.symm ((jetWhiteLabel k.1, α k), x)
  let c (k : Fin 2 × Option (Fin 2)) := lastMode_compensatingJetCoefficient P k.1 k.2
  let c' (k : Fin 2 × Option (Fin 2)) := c k * (P.s0.val : ℂ) ^ (α k).order
  have hb (k) : Function.Injective (b k) := fun x y h =>
    congrArg Prod.snd (ix.symm.injective h)
  have hw (k) : Function.Injective (w k) := fun x y h =>
    congrArg Prod.snd (ix.symm.injective h)
  have hJ (i j) : J i j = ∑ k, ∑ x, Matrix.single (b k x) (w k x) (c' k) i j := by
    change ((Matrix.diagonal d * vacuumPlanarSpatial_windowCompensator P V ix) *
      Matrix.diagonal d) i j = _
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hbase : vacuumPlanarSpatial_windowCompensator P V ix i j =
        ∑ k, ∑ x, Matrix.single (b k x) (w k x) (c k) i j := by
      simp only [vacuumPlanarSpatial_windowCompensator, Matrix.sum_apply, b, w, c, α]
    rw [hbase]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases h : b k x = i ∧ w k x = j
    · rcases h with ⟨rfl, rfl⟩
      simp only [Matrix.single_apply_same, d, c', b, w, Equiv.apply_symm_apply]
      rw [show JetMultiIndex.zero.order = 0 from rfl, pow_zero, one_mul]
    · simp only [Matrix.single_apply, ite_eq_right h, mul_zero, zero_mul]
  have hm := sectionOnsite_mass b w c' hb hw J hJ
  have hsum : (∑ k, ‖c' k‖) ≤ q := by
    have hn : ‖P.y.1‖ ≤ ‖P.y‖ ∧ ‖P.y.2.1‖ ≤ ‖P.y‖ ∧ ‖P.y.2.2‖ ≤ ‖P.y‖ := by
      simp only [Prod.norm_def]
      exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩
    have hzero : JetMultiIndex.zero.order = 0 := rfl
    have hunit (a : Fin 2) : (JetMultiIndex.unit a).order = 1 := by
      fin_cases a <;> rfl
    have hc (k : Fin 2 × Option (Fin 2)) : ‖c' k‖ ≤ P.s0.val * ‖P.y‖ := by
      obtain ⟨v, η⟩ := k
      cases η with
      | none =>
        have h := mul_le_mul_of_nonneg_left hn.1 P.s0.property.le
        fin_cases v <;> simpa [c', c, α, lastMode_compensatingJetCoefficient, norm_mul, norm_pow,
          Complex.norm_real, abs_of_pos P.s0.property, hzero] using h
      | some a =>
        have h₁ := mul_le_mul_of_nonneg_right hn.2.1 P.s0.property.le
        have h₂ := mul_le_mul_of_nonneg_right hn.2.2 P.s0.property.le
        fin_cases a
        · fin_cases v <;> simpa [c', c, α, lastMode_compensatingJetCoefficient, norm_mul,
            norm_pow, Complex.norm_real, abs_of_pos P.s0.property, hunit, mul_comm] using h₁
        · fin_cases v <;> simpa [c', c, α, lastMode_compensatingJetCoefficient, norm_mul,
            norm_pow, Complex.norm_real, abs_of_pos P.s0.property, hunit, mul_comm] using h₂
    calc
      _ ≤ ∑ _ : Fin 2 × Option (Fin 2), P.s0.val * ‖P.y‖ := Finset.sum_le_sum fun k _ => hc k
      _ = _ := by simp [q, Fintype.card_prod, mul_assoc]
  refine ⟨fun i => (hm.1 i).trans hsum, fun j => (hm.2 j).trans hsum, ?_⟩
  intro i j hne
  have hbase : vacuumPlanarSpatial_windowCompensator P V ix i j ≠ 0 := by
    intro hzero
    apply hne
    change ((Matrix.diagonal d * vacuumPlanarSpatial_windowCompensator P V ix) *
      Matrix.diagonal d) i j = 0
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hzero, mul_zero, zero_mul]
  exact (uvPrincipalWindowCompensator_onsite_mass P V ix).2.2 i j hbase

end TiltedIsing.Impl.RG.Packet3
