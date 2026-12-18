-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-! # Bounded-degree periodic grid neighborhoods for the local cover -/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- The box labels within a fixed integer radius of a lattice point, reduced
modulo the side length in each coordinate. Multiple lifts give one label. -/
def referenceLatticeChiralGridNear (n : ℕ) (r : ℤ) (i : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-r) r) ×ˢ (Finset.Icc (-r) r)).image fun a =>
    ((i.1 + a.1) % (n : ℤ), (i.2 + a.2) % (n : ℤ))

/-- The degree bound for the periodic neighborhood is independent of the
grid side length and also applies to a center outside the canonical grid. -/
theorem referenceLatticeChiralGridNear_card_le (n : ℕ) (r : ℕ) (i : ℤ × ℤ) :
    (referenceLatticeChiralGridNear n (r : ℤ) i).card ≤ (2 * r + 1) ^ 2 := by
  unfold referenceLatticeChiralGridNear
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Int.card_Icc, ← pow_two]
  have h : ((r : ℤ) + 1 - - (r : ℤ)).toNat = 2 * r + 1 := by omega
  rw [h]

private theorem grid_coord_mem_mod_iff
    (n r i j : ℤ) (hn : 0 < n) (hj₀ : 0 ≤ j) (hj₁ : j < n) :
    (∃ a ∈ Finset.Icc (-r) r, (i + a) % n = j) ↔
      ∃ m : ℤ, -r ≤ j - i + n * m ∧ j - i + n * m ≤ r := by
  constructor
  · rintro ⟨a, ha, he⟩
    refine ⟨(i + a) / n, ?_⟩
    have hid := Int.emod_add_mul_ediv (i + a) n
    rw [he] at hid
    simpa only [show j - i + n * ((i + a) / n) = a by linarith] using Finset.mem_Icc.mp ha
  · rintro ⟨m, h₀, h₁⟩
    refine ⟨j - i + n * m, Finset.mem_Icc.mpr ⟨h₀, h₁⟩, ?_⟩
    rw [show i + (j - i + n * m) = j + n * m by ring, Int.add_emod]
    simp [Int.emod_eq_of_lt hj₀ hj₁]

/-- Membership of a canonical grid label is equivalent to the existence of
a nearby lifted label. The row center can be any integral pair. -/
theorem referenceLatticeChiralGridNear_mem_iff
    (n : ℕ) (hn : 0 < n) (r : ℤ) (i j : ℤ × ℤ)
    (hj₀ : 0 ≤ j.1 ∧ 0 ≤ j.2) (hj₁ : j.1 < (n : ℤ) ∧ j.2 < (n : ℤ)) :
    j ∈ referenceLatticeChiralGridNear n r i ↔
      ∃ m : ℤ × ℤ, |j.1 - i.1 + (n : ℤ) * m.1| ≤ r ∧
        |j.2 - i.2 + (n : ℤ) * m.2| ≤ r := by
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  have h₁ := grid_coord_mem_mod_iff n r i.1 j.1 hn' hj₀.1 hj₁.1
  have h₂ := grid_coord_mem_mod_iff n r i.2 j.2 hn' hj₀.2 hj₁.2
  constructor
  · intro hj
    obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.mp hj
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨m₁, hm₁⟩ := h₁.mp ⟨a, ha, congrArg Prod.fst he⟩
    obtain ⟨m₂, hm₂⟩ := h₂.mp ⟨b, hb, congrArg Prod.snd he⟩
    exact ⟨(m₁, m₂), abs_le.mpr hm₁, abs_le.mpr hm₂⟩
  · rintro ⟨m, hm₁, hm₂⟩
    obtain ⟨a, ha, he₁⟩ := h₁.mpr ⟨m.1, abs_le.mp hm₁⟩
    obtain ⟨b, hb, he₂⟩ := h₂.mpr ⟨m.2, abs_le.mp hm₂⟩
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, Prod.ext he₁ he₂⟩

/-- Nearness of two canonical grid boxes is symmetric, including when the
neighborhood wraps around either period. -/
theorem referenceLatticeChiralGridNear_symm
    (n : ℕ) (hn : 0 < n) (r : ℤ) (i j : ℤ × ℤ)
    (hi₀ : 0 ≤ i.1 ∧ 0 ≤ i.2) (hi₁ : i.1 < (n : ℤ) ∧ i.2 < (n : ℤ))
    (hj₀ : 0 ≤ j.1 ∧ 0 ≤ j.2) (hj₁ : j.1 < (n : ℤ) ∧ j.2 < (n : ℤ)) :
    j ∈ referenceLatticeChiralGridNear n r i ↔ i ∈ referenceLatticeChiralGridNear n r j := by
  rw [referenceLatticeChiralGridNear_mem_iff n hn r i j hj₀ hj₁,
    referenceLatticeChiralGridNear_mem_iff n hn r j i hi₀ hi₁]
  have flip (a b m : ℤ) (h : |a - b + (n : ℤ) * m| ≤ r) :
      |b - a + (n : ℤ) * (-m)| ≤ r := by
    rw [show b - a + (n : ℤ) * (-m) = -(a - b + (n : ℤ) * m) by ring, abs_neg]
    exact h
  exact ⟨fun ⟨m, h₁, h₂⟩ => ⟨-m, flip _ _ _ h₁, flip _ _ _ h₂⟩,
    fun ⟨m, h₁, h₂⟩ => ⟨-m, flip _ _ _ h₁, flip _ _ _ h₂⟩⟩

/-- A coordinate in the half-open chart interval gives a canonical label. -/
theorem referenceLatticeChiralGrid_floor_bounds
    (n : ℕ) (δ x : ℝ) (hδ : 0 < δ) (hx₀ : 0 ≤ x) (hx₁ : x < δ * n) :
    0 ≤ ⌊x / δ⌋ ∧ ⌊x / δ⌋ < (n : ℤ) :=
  ⟨Int.floor_nonneg.mpr (div_nonneg hx₀ hδ.le),
    Int.floor_lt.mpr (by exact (div_lt_iff₀ hδ).mpr (by simpa [mul_comm] using hx₁))⟩

/-- A short lifted coordinate displacement forces the corresponding floor
labels to be neighbors. Side lengths at least one half give a fixed radius. -/
theorem referenceLatticeChiralGrid_floor_displacement
    (n : ℕ) (δ H x y : ℝ) (m : ℤ) (hδ : 1 / 2 ≤ δ)
    (h : |y - x + (δ * n) * m| ≤ H) :
    |⌊y / δ⌋ - ⌊x / δ⌋ + (n : ℤ) * m| ≤ ⌈2 * H + 1⌉ := by
  have hd : 0 < δ := by linarith
  have hH : 0 ≤ H := (abs_nonneg _).trans h
  let k := ⌊y / δ⌋ - ⌊x / δ⌋ + (n : ℤ) * m
  have hx₀ := Int.floor_le (x / δ)
  have hx₁ := Int.lt_floor_add_one (x / δ)
  have hy₀ := Int.floor_le (y / δ)
  have hy₁ := Int.lt_floor_add_one (y / δ)
  have he : (y - x + (δ * n) * m) / δ = y / δ - x / δ + (n : ℝ) * m := by
    field_simp
  have hh : |y / δ - x / δ + (n : ℝ) * m| ≤ 2 * H := by
    rw [← he, abs_div, abs_of_pos hd]
    exact (div_le_iff₀ hd).mpr (h.trans (by nlinarith))
  have hk : |(k : ℝ)| ≤ 2 * H + 1 := by
    simp only [k, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    obtain ⟨hlo, hhi⟩ := abs_le.mp hh
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hcast : ((|k| : ℤ) : ℝ) ≤ (⌈2 * H + 1⌉ : ℝ) := by
    rw [Int.cast_abs]
    exact hk.trans (Int.le_ceil _)
  exact_mod_cast hcast

end TiltedIsing.Impl.RG
