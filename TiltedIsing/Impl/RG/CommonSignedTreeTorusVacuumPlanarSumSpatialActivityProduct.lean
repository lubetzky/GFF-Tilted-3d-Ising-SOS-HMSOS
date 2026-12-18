-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialActivityExp
import Mathlib.Tactic

/-! # Multiplication of independent formal activity exponentials -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open PowerSeries

private theorem vacuumPlanarSpatial_activitySum_triangle
    {B : Type*} [AddCommMonoid B] (F : ℕ × ℕ → B) (n : ℕ)
    (hF : ∀ p : ℕ × ℕ, n < p.1 + p.2 → F p = 0) :
    (∑ m ∈ Finset.range (n+1), ∑ p ∈ Finset.antidiagonal m, F p) =
      ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1), F (i,j) := by
  classical
  let s := Finset.range (n+1)
  have hd : Set.PairwiseDisjoint (↑s : Set ℕ) Finset.antidiagonal := by
    intro a _ b _ hab
    change Disjoint (Finset.antidiagonal a) (Finset.antidiagonal b)
    rw [Finset.disjoint_left]
    intro p hp hq
    exact hab ((Finset.mem_antidiagonal.mp hp).symm.trans (Finset.mem_antidiagonal.mp hq))
  calc
    _ = ∑ p ∈ s.biUnion Finset.antidiagonal, F p := (Finset.sum_biUnion hd).symm
    _ = ∑ p ∈ s ×ˢ s, F p := by
      apply Finset.sum_subset
      · intro p hp
        obtain ⟨m, hm, hj⟩ := Finset.mem_biUnion.mp hp
        have hs : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
        have hx := Finset.mem_antidiagonal.mp hj
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      · intro p _ hp
        apply hF
        by_contra! h
        exact hp (Finset.mem_biUnion.mpr ⟨p.1+p.2, Finset.mem_range.mpr (Nat.lt_succ_of_le h),
          Finset.mem_antidiagonal.mpr rfl⟩)
    _ = _ := Finset.sum_product s s F

private theorem vacuumPlanarSpatial_activityTrunc_coeff
    {B : Type*} [Ring B] [Algebra ℂ B] (f : PowerSeries B)
    (hf : PowerSeries.coeff 0 f = 0) {k n : ℕ} (hkn : k ≤ n) :
    PowerSeries.coeff k
        (∑ j ∈ Finset.range (n+1), ((j.factorial : ℂ)⁻¹) • f^j) =
      PowerSeries.coeff k (vacuumPlanarSpatial_activityExp f) := by
  simp only [map_sum, vacuumPlanarSpatial_activityExp, PowerSeries.coeff_mk, PowerSeries.coeff_smul]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn))
  intro r _ hr
  exact smul_eq_zero_of_right _ (vacuumPlanarSpatial_activityCoeff_pow_eq_zero f hf k r (by
    simp only [Finset.mem_range] at hr
    omega))

private theorem vacuumPlanarSpatial_activity_expFactorial
    {i j n : ℕ} (h : i+j = n) :
    ((n.factorial : ℂ)⁻¹) * (n.choose i : ℂ) =
      ((i.factorial : ℂ)⁻¹) * ((j.factorial : ℂ)⁻¹) := by
  subst n
  have h₀ : ((i+j).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h₁ : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h₂ : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  have h := Nat.choose_mul_factorial_mul_factorial (n := i+j) (k := i) (by omega)
  rw [show i+j-i = j by omega] at h
  exact_mod_cast h

/-- Formal activity exponentials multiply for commuting series with
zero constant terms. Each coefficient has a finite proof, independently
of convergence at the chosen values of the activities. -/
theorem vacuumPlanarSpatial_activityExp_add
    {B : Type*} [Ring B] [Algebra ℂ B] (f g : PowerSeries B)
    (hf : PowerSeries.coeff 0 f = 0) (hg : PowerSeries.coeff 0 g = 0)
    (hc : Commute f g) :
    vacuumPlanarSpatial_activityExp (f+g) =
      vacuumPlanarSpatial_activityExp f * vacuumPlanarSpatial_activityExp g := by
  classical
  ext n
  let c (k : ℕ) : ℂ := (k.factorial : ℂ)⁻¹
  let F (p : ℕ × ℕ) :=
    c p.1 • c p.2 • PowerSeries.coeff n (f^p.1 * g^p.2)
  have hz (p : ℕ × ℕ) (hp : n < p.1+p.2) : F p = 0 := by
    unfold F
    rw [PowerSeries.coeff_mul]
    suffices hz : (∑ q ∈ Finset.antidiagonal n,
        PowerSeries.coeff q.1 (f^p.1) * PowerSeries.coeff q.2 (g^p.2)) = 0 by
      rw [hz, smul_zero, smul_zero]
    apply Finset.sum_eq_zero
    intro q hq
    have he := Finset.mem_antidiagonal.mp hq
    by_cases h : q.1 < p.1
    · rw [vacuumPlanarSpatial_activityCoeff_pow_eq_zero f hf _ _ h, zero_mul]
    · rw [vacuumPlanarSpatial_activityCoeff_pow_eq_zero g hg _ _ (by omega), mul_zero]
  let a := ∑ k ∈ Finset.range (n+1), c k • f^k
  let b := ∑ k ∈ Finset.range (n+1), c k • g^k
  have hprod : PowerSeries.coeff n (a*b) =
      PowerSeries.coeff n (vacuumPlanarSpatial_activityExp f * vacuumPlanarSpatial_activityExp g) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro q hq
    have he := Finset.mem_antidiagonal.mp hq
    rw [show PowerSeries.coeff q.1 a = _ from
      vacuumPlanarSpatial_activityTrunc_coeff f hf (by omega),
      show PowerSeries.coeff q.2 b = _ from
        vacuumPlanarSpatial_activityTrunc_coeff g hg (by omega)]
  calc
    _ = ∑ m ∈ Finset.range (n+1), ∑ p ∈ Finset.antidiagonal m, F p := by
      simp only [vacuumPlanarSpatial_activityExp, PowerSeries.coeff_mk]
      apply Finset.sum_congr rfl
      intro m _
      rw [hc.add_pow', map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      rw [← Nat.cast_smul_eq_nsmul ℂ, PowerSeries.coeff_smul, smul_smul]
      simp only [F, smul_smul, c]
      rw [vacuumPlanarSpatial_activity_expFactorial (Finset.mem_antidiagonal.mp hp)]
    _ = ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n+1), F (i,j) :=
      vacuumPlanarSpatial_activitySum_triangle F n hz
    _ = PowerSeries.coeff n (a*b) := by
      unfold a b
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm,
        PowerSeries.coeff_smul, F]
    _ = _ := hprod

end TiltedIsing.Impl.RG.Packet3

