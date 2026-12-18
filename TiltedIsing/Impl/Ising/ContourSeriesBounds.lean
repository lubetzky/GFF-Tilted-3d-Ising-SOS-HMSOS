-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

/-! # Summing the uniform plaquette animal count

Analytic summation used in the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. Finite partial sums are
bounded first, so the resulting infinite real sum is proved summable.
-/

@[expose] public section
namespace TiltedIsing.Impl.Ising
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A finite family with at most `18^(2(m-1))` objects of positive mass m
has the usual geometric-series exponential bound. -/
theorem finiteAnimalWeight_sum_le {ι : Type*} (s : Finset ι) (mass : ι → ℕ)
    (hpos : ∀ γ ∈ s, 1 ≤ mass γ)
    (hcount : ∀ m, (s.filter fun γ => mass γ = m).card ≤ 18 ^ (2 * (m - 1)))
    (α : ℝ) (hr : 324 * Real.exp (-α) ≤ 1 / 2) :
    (∑ γ ∈ s, Real.exp (-α * (mass γ : ℝ))) ≤ 2 * Real.exp (-α) := by
  classical
  let t := s.image (mass)
  let B := t.sup id
  have hmaps : ∀ γ ∈ s, mass γ ∈ t := by
    intro γ hγ
    exact Finset.mem_image.mpr ⟨γ, hγ, rfl⟩
  have hsplit :
      (∑ γ ∈ s, Real.exp (-α * (mass γ : ℝ))) =
        ∑ m ∈ t, ∑ γ ∈ s with mass γ = m,
          Real.exp (-α * (mass γ : ℝ)) := by
    exact (Finset.sum_fiberwise_of_maps_to hmaps
      (fun γ => Real.exp (-α * (mass γ : ℝ)))).symm
  have htSub : t ⊆ Finset.Icc 1 B := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨γ, hγ, rfl⟩
    simp only [Finset.mem_Icc]
    constructor
    · exact hpos γ hγ
    · exact Finset.le_sup (f := id) (hmaps γ hγ)
  have hfiber (m : ℕ) :
      (∑ γ ∈ s with mass γ = m,
        Real.exp (-α * (mass γ : ℝ))) =
      ((s.filter fun γ => mass γ = m).card : ℝ) *
        Real.exp (-α * (m : ℝ)) := by
    calc
      _ = ∑ γ ∈ s.filter (fun γ => mass γ = m),
          Real.exp (-α * (m : ℝ)) := by
            apply Finset.sum_congr rfl
            intro γ hγ
            rw [Finset.mem_filter] at hγ
            rw [hγ.2]
      _ = _ := by simp
  have hweighted :
      (∑ γ ∈ s, Real.exp (-α * (mass γ : ℝ))) ≤
        ∑ m ∈ t, (324 : ℝ) ^ (m - 1) * Real.exp (-α * (m : ℝ)) := by
    rw [hsplit]
    apply Finset.sum_le_sum
    intro m hm
    rw [hfiber m]
    have hcard : ((s.filter fun γ => mass γ = m).card : ℝ) ≤
        (18 : ℝ) ^ (2 * (m - 1)) := by
      exact_mod_cast hcount m
    have hpow : (18 : ℝ) ^ (2 * (m - 1)) = (324 : ℝ) ^ (m - 1) := by
      rw [show 324 = (18 : ℝ) ^ 2 by norm_num, ← pow_mul]
    rw [hpow] at hcard
    exact mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
  have hfactor (m : ℕ) (hm : 1 ≤ m) :
      (324 : ℝ) ^ (m - 1) * Real.exp (-α * (m : ℝ)) =
        Real.exp (-α) * ((324 : ℝ) * Real.exp (-α)) ^ (m - 1) := by
    have hexp : Real.exp (-α * (m : ℝ)) = Real.exp (-α) ^ m := by
      rw [show -α * (m : ℝ) = (m : ℝ) * -α by ring]
      exact Real.exp_nat_mul (-α) m
    let k := m - 1
    have hmk : k + 1 = m := Nat.sub_add_cancel hm
    have hpow : Real.exp (-α) ^ m = Real.exp (-α) ^ k * Real.exp (-α) := by
      rw [← hmk, pow_succ]
    calc
      _ = (324 : ℝ) ^ k * Real.exp (-α) ^ m := by rw [hexp]
      _ = (324 : ℝ) ^ k * (Real.exp (-α) ^ k * Real.exp (-α)) := by rw [hpow]
      _ = Real.exp (-α) * ((324 : ℝ) * Real.exp (-α)) ^ k := by
        rw [mul_pow]
        ring
  have hgeom :
      (∑ m ∈ Finset.Icc 1 B,
        ((324 : ℝ) * Real.exp (-α)) ^ (m - 1)) ≤ 2 := by
    let r : ℝ := 324 * Real.exp (-α)
    have hr0 : 0 ≤ r := by dsimp [r]; positivity
    have hr1 : r < 1 := lt_of_le_of_lt hr (by norm_num)
    have hshift :
        (∑ m ∈ Finset.Icc 1 B, r ^ (m - 1)) = ∑ k ∈ Finset.range B, r ^ k := by
      have himage : (Finset.Icc 1 B).image (fun m => m - 1) = Finset.range B := by
        ext k
        simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_range]
        constructor
        · rintro ⟨m, ⟨hm₁, hmB⟩, rfl⟩
          omega
        · intro hk
          refine ⟨k + 1, ⟨by omega, by omega⟩, by omega⟩
      rw [← himage, Finset.sum_image (by
        intro m hm m' hm' heq
        change m - 1 = m' - 1 at heq
        have hm₁ := (Finset.mem_Icc.mp hm).1
        have hm'₁ := (Finset.mem_Icc.mp hm').1
        have h₁ : m - 1 + 1 = m := Nat.sub_add_cancel hm₁
        have h₂ : m' - 1 + 1 = m' := Nat.sub_add_cancel hm'₁
        calc
          m = m - 1 + 1 := h₁.symm
          _ = m' - 1 + 1 := congrArg (fun k => k + 1) heq
          _ = m' := h₂)]
    calc
      _ = ∑ k ∈ Finset.range B, r ^ k := hshift
      _ ≤ (1 : ℝ) / (1 - r) := by
        rw [Finset.range_eq_Ico]
        simpa using (geom_sum_Ico_le_of_lt_one hr0 hr1 (m := 0) (n := B))
      _ ≤ 2 := by
        apply (div_le_iff₀ (by linarith)).2
        dsimp [r]
        nlinarith [hr]
  calc
    _ ≤ ∑ m ∈ t, (324 : ℝ) ^ (m - 1) * Real.exp (-α * (m : ℝ)) := hweighted
    _ = ∑ m ∈ t, Real.exp (-α) * ((324 : ℝ) * Real.exp (-α)) ^ (m - 1) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [hfactor m (Finset.mem_Icc.mp (htSub hm)).1]
    _ ≤ ∑ m ∈ Finset.Icc 1 B,
        Real.exp (-α) * ((324 : ℝ) * Real.exp (-α)) ^ (m - 1) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg htSub
      intro m hm hnot
      positivity
    _ = Real.exp (-α) *
        ∑ m ∈ Finset.Icc 1 B,
          ((324 : ℝ) * Real.exp (-α)) ^ (m - 1) := by rw [Finset.mul_sum]
    _ ≤ 2 * Real.exp (-α) := by
      calc
        _ = Real.exp (-α) *
            ∑ m ∈ Finset.Icc 1 B,
              ((324 : ℝ) * Real.exp (-α)) ^ (m - 1) := by rw [mul_comm]
        _ ≤ Real.exp (-α) * 2 := mul_le_mul_of_nonneg_left hgeom (Real.exp_nonneg _)
        _ = 2 * Real.exp (-α) := by ring

end
end TiltedIsing.Impl.Ising
end
