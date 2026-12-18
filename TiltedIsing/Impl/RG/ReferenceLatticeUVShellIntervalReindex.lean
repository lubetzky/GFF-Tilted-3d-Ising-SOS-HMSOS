-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellNegativeSelected
import Mathlib.Tactic

/-! # Integer shell interval decompositions -/

public section
namespace TiltedIsing.Impl.RG

/-- Enumerate the shells above a nonnegative cutoff by their offset. -/
theorem referenceLattice_high_shell_sum_reindex
    {A : Type*} [AddCommMonoid A] (H N : ℕ) (hHN : H ≤ N) (f : ℤ → A) :
    (∑ j ∈ Finset.Icc ((H : ℤ) + 1) (N : ℤ), f j) =
      ∑ n ∈ Finset.range (N - H), f ((n : ℤ) + H + 1) := by
  classical
  apply Finset.sum_bij (fun (j : ℤ) _ => (j - (H : ℤ) - 1).toNat)
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    apply Finset.mem_range.mpr
    have ha : (0 : ℤ) ≤ j - H - 1 := by omega
    have hb : (j - H - 1).toNat < N - H := by
      apply Int.ofNat_lt.mp
      rw [Int.toNat_of_nonneg ha, Nat.cast_sub hHN]
      omega
    exact hb
  · intro j hj k hk h
    have hj' := Finset.mem_Icc.mp hj
    have hk' := Finset.mem_Icc.mp hk
    have h' := congrArg (fun x : ℕ => (x : ℤ)) h
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ j - H - 1),
      Int.toNat_of_nonneg (by omega : 0 ≤ k - H - 1)] at h'
    omega
  · intro n hn
    have hn' := Finset.mem_range.mp hn
    refine ⟨(n : ℤ) + H + 1, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
    · have := Nat.sub_add_cancel hHN
      omega
    · change (((n : ℤ) + H + 1 - H - 1).toNat) = n
      have heq : (n : ℤ) + H + 1 - H - 1 = n := by omega
      rw [heq, Int.toNat_natCast]
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ j - H - 1)]
    congr 1 <;> omega

/-- Split a shell interval at zero into negative and nonnegative shells. -/
theorem referenceLattice_shell_sum_split_zero
    {A : Type*} [AddCommMonoid A] (M : ℤ) (hM : M < 0) (N : ℕ) (f : ℤ → A) :
    (∑ j ∈ Finset.Icc (M + 1) (N : ℤ), f j) =
      (∑ j ∈ Finset.Icc (M + 1) (-1), f j) +
      ∑ j ∈ Finset.Icc 0 (N : ℤ), f j := by
  classical
  rw [← Finset.sum_union]
  · congr 1
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  · apply Finset.disjoint_left.mpr
    intro j hj hk
    simp only [Finset.mem_Icc] at hj hk
    omega

/-- The outer part of a shell interval is exactly the interval above the
cutoff. -/
theorem referenceLattice_outer_shell_interval
    (M : ℤ) (H N : ℕ) (hM : M ≤ 0) (hHN : H ≤ N) :
    Finset.Icc (M + 1) (N : ℤ) \ Finset.Icc (M + 1) (H : ℤ) =
      Finset.Icc ((H : ℤ) + 1) (N : ℤ) := by
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_Icc]
  omega

/-- Enumerate a nonnegative integer shell interval by natural numbers. -/
theorem referenceLattice_nonnegative_shell_sum_reindex
    {A : Type*} [AddCommMonoid A] (N : ℕ) (f : ℤ → A) :
    (∑ j ∈ Finset.Icc (0 : ℤ) N, f j) =
      ∑ n ∈ Finset.range (N + 1), f n := by
  classical
  apply Finset.sum_bij (fun (j : ℤ) _ => j.toNat)
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    apply Finset.mem_range.mpr
    have heq := Int.toNat_of_nonneg hj'.1
    omega
  · intro j hj k hk h
    have hj' := (Finset.mem_Icc.mp hj).1
    have hk' := (Finset.mem_Icc.mp hk).1
    have h' := congrArg (fun x : ℕ => (x : ℤ)) h
    simpa only [Int.toNat_of_nonneg hj', Int.toNat_of_nonneg hk'] using h'
  · intro n hn
    refine ⟨(n : ℤ), ?_, by simp⟩
    have hn' := Finset.mem_range.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j hj
    rw [Int.toNat_of_nonneg (Finset.mem_Icc.mp hj).1]

end TiltedIsing.Impl.RG
