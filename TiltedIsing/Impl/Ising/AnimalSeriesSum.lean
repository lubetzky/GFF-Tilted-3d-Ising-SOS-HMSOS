-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourSeriesBounds
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

/-! # Exponential sums with polynomial root multiplicity

The mass-fiber summation in the proof of Proposition 6.25 [`prop:ising-contour-kernel`], used to count contours
whose filling contains a prescribed cube.
-/

@[expose] public section
namespace TiltedIsing.Impl.Ising
noncomputable section
attribute [local instance] Classical.propDecidable

/-- A finite subseries of the animal majorant is bounded uniformly. -/
theorem animalSeries_sum_le (t : Finset ℕ) (ht : ∀ m ∈ t, 1 ≤ m)
    (α : ℝ) (hr : 324 * Real.exp (-α) ≤ 1 / 2) :
    (∑ m ∈ t, (324 : ℝ) ^ (m - 1) * Real.exp (-α * (m : ℝ))) ≤
      2 * Real.exp (-α) := by
  let B := t.sup id
  have htSub : t ⊆ Finset.Icc 1 B := by
    intro m hm
    exact Finset.mem_Icc.mpr ⟨ht m hm, Finset.le_sup (f := id) hm⟩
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
    _ = ∑ m ∈ t, Real.exp (-α) * ((324 : ℝ) * Real.exp (-α)) ^ (m - 1) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [hfactor m (ht m hm)]
    _ ≤ ∑ m ∈ Finset.Icc 1 B,
        Real.exp (-α) * ((324 : ℝ) * Real.exp (-α)) ^ (m - 1) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg htSub
      intro m hm hnot
      positivity
    _ = Real.exp (-α) *
        ∑ m ∈ Finset.Icc 1 B, ((324 : ℝ) * Real.exp (-α)) ^ (m - 1) := by
      rw [Finset.mul_sum]
    _ ≤ Real.exp (-α) * 2 := mul_le_mul_of_nonneg_left hgeom (Real.exp_nonneg _)
    _ = _ := by ring

/-- Sum a family by its positive mass fibers, permitting a common root
multiplicity factor. -/
theorem finiteMassWeight_sum_le {ι : Type*} (s : Finset ι) (mass : ι → ℕ)
    (f : ι → ℝ) (hpos : ∀ γ ∈ s, 1 ≤ mass γ)
    (C : ℝ) (hC : 0 ≤ C) (α : ℝ) (hr : 324 * Real.exp (-α) ≤ 1 / 2)
    (hslice : ∀ m, (∑ γ ∈ s with mass γ = m, f γ) ≤
      C * ((324 : ℝ) ^ (m - 1) * Real.exp (-α * (m : ℝ)))) :
    (∑ γ ∈ s, f γ) ≤ C * (2 * Real.exp (-α)) := by
  let t := s.image mass
  have hmaps : ∀ γ ∈ s, mass γ ∈ t := fun γ hγ => Finset.mem_image.mpr ⟨γ, hγ, rfl⟩
  calc
    _ = ∑ m ∈ t, ∑ γ ∈ s with mass γ = m, f γ :=
      (Finset.sum_fiberwise_of_maps_to hmaps f).symm
    _ ≤ ∑ m ∈ t, C * ((324 : ℝ) ^ (m - 1) * Real.exp (-α * (m : ℝ))) :=
      Finset.sum_le_sum fun m _ => hslice m
    _ = C * ∑ m ∈ t, (324 : ℝ) ^ (m - 1) * Real.exp (-α * (m : ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (animalSeries_sum_le t (by
        intro m hm
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hm
        exact hpos γ hγ) α hr) hC

end
end TiltedIsing.Impl.Ising
end
