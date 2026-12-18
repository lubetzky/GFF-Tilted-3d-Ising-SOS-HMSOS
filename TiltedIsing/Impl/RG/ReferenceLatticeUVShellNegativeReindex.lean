-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellNegativeBudget
import Mathlib.Tactic

/-! # Reindexing negative shell intervals -/

public section
namespace TiltedIsing.Impl.RG

/-- The negative shells from `M + 1` to `-1` are enumerated backwards
by the natural numbers below `(-M - 1).toNat`. -/
theorem referenceLattice_negative_shell_sum_reindex
    {A : Type*} [AddCommMonoid A] (M : ℤ) (hM : M ≤ 0) (f : ℤ → A) :
    (∑ j ∈ Finset.Icc (M + 1) (-1), f j) =
      ∑ j ∈ Finset.range ((-M - 1).toNat), f (-(j : ℤ) - 1) := by
  classical
  apply Finset.sum_bij (fun j _ => (-j - 1).toNat)
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    apply Finset.mem_range.mpr
    have ha : (0 : ℤ) ≤ -j - 1 := by omega
    have hb : (0 : ℤ) ≤ -M - 1 := by omega
    have hlt : -j - 1 < -M - 1 := by omega
    exact (Int.toNat_lt_toNat (by omega : 0 < -M - 1)).mpr hlt
  · intro j hj k hk h
    have hj' := (Finset.mem_Icc.mp hj).2
    have hk' := (Finset.mem_Icc.mp hk).2
    have h' := congrArg (fun x : ℕ => (x : ℤ)) h
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -j - 1),
      Int.toNat_of_nonneg (by omega : 0 ≤ -k - 1)] at h'
    omega
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    have hb : (0 : ℤ) ≤ -M - 1 := by omega
    have hk'' : (k : ℤ) < -M - 1 := by
      exact (Int.ofNat_lt.mpr hk').trans_eq (Int.toNat_of_nonneg hb)
    refine ⟨-(k : ℤ)-1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simp
  · intro j hj
    have hj' := (Finset.mem_Icc.mp hj).2
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -j - 1)]
    congr 1 <;> omega

end TiltedIsing.Impl.RG
