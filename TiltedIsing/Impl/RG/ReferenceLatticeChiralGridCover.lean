-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralGridNeighborhood
public import TiltedIsing.Impl.RG.ReferenceLatticeUVCellCoordinates
import Mathlib.Tactic

/-! # A disjoint local box cover in the shape chart -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The physical box obtained by applying the shape matrix to a half-open
square of side `δ` in the shape chart. -/
def referenceLatticeChiralGridBox (S : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ)
    {n : ℕ} (i : Fin n × Fin n) : Set (ℝ × ℝ) :=
  referenceLatticeMatrixApply S⁻¹ ⁻¹'
    (Set.Ico (δ * i.1.val) (δ * (i.1.val + 1)) ×ˢ
      Set.Ico (δ * i.2.val) (δ * (i.2.val + 1)))

/-- The half-open box is measurable in physical coordinates. -/
theorem referenceLatticeChiralGridBox_measurableSet
    (S : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ) {n : ℕ} (i : Fin n × Fin n) :
    MeasurableSet (referenceLatticeChiralGridBox S δ i) :=
  (measurableSet_Ico.prod measurableSet_Ico).preimage (by
    unfold referenceLatticeMatrixApply
    fun_prop)

private theorem grid_interval_mem_iff
    (δ x : ℝ) (hδ : 0 < δ) (i : ℕ) :
    x ∈ Set.Ico (δ * (i : ℝ)) (δ * ((i : ℝ) + 1)) ↔ ⌊x / δ⌋ = (i : ℤ) := by
  rw [Int.floor_eq_iff]
  simp only [Set.mem_Ico, Int.cast_natCast]
  rw [le_div_iff₀ hδ, div_lt_iff₀ hδ, mul_comm (i : ℝ), mul_comm ((i : ℝ) + 1)]

/-- Chart coordinates label the physical box by the two floors. -/
theorem referenceLatticeChiralGridBox_mem_iff
    (S : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ) (hδ : 0 < δ)
    {n : ℕ} (i : Fin n × Fin n) (x : ℝ × ℝ) :
    let u := referenceLatticeMatrixApply S⁻¹ x
    x ∈ referenceLatticeChiralGridBox S δ i ↔
      ⌊u.1 / δ⌋ = (i.1.val : ℤ) ∧ ⌊u.2 / δ⌋ = (i.2.val : ℤ) := by
  intro u
  unfold referenceLatticeChiralGridBox
  rw [Set.mem_preimage, Set.mem_prod]
  exact and_congr (grid_interval_mem_iff δ _ hδ _) (grid_interval_mem_iff δ _ hδ _)

/-- For `t = δn`, the half-open grid covers the physical period cell exactly
once. The chart is applied only to the localization sets. -/
theorem referenceLatticeChiralGridBox_existsUnique
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.det ≠ 0)
    (t δ : ℝ) (n : ℕ) (hδ : 0 < δ) (ht : t = δ * n)
    (hB : (t • S).det ≠ 0) (x : ℝ × ℝ)
    (hx : x ∈ ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • S) hB)) :
    ∃! i : Fin n × Fin n, x ∈ referenceLatticeChiralGridBox S δ i := by
  rw [← referenceLattice_period_cell_image] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  have hchart : referenceLatticeMatrixApply S⁻¹ (referenceLatticeMatrixApply (t • S) u) =
      t • u := by
    rw [referenceLatticeMatrixApply_smul_matrix, referenceLatticeMatrixApply_smul,
      referenceLatticeMatrixApply_mul, Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS),
      referenceLatticeMatrixApply_one]
  have htpos : 0 < t := by
    have htne : t ≠ 0 := fun h => hB (by simp [h])
    exact (show 0 ≤ t by rw [ht]; positivity).lt_of_ne' htne
  have hu₁ : 0 ≤ u.1 ∧ u.1 < 1 := hu.1
  have hu₂ : 0 ≤ u.2 ∧ u.2 < 1 := hu.2
  have hf₁ := referenceLatticeChiralGrid_floor_bounds n δ (t * u.1) hδ
    (mul_nonneg htpos.le hu₁.1) (by rw [← ht]; nlinarith [mul_lt_mul_of_pos_left hu₁.2 htpos])
  have hf₂ := referenceLatticeChiralGrid_floor_bounds n δ (t * u.2) hδ
    (mul_nonneg htpos.le hu₂.1) (by rw [← ht]; nlinarith [mul_lt_mul_of_pos_left hu₂.2 htpos])
  let i : Fin n := ⟨⌊t * u.1 / δ⌋.toNat, by omega⟩
  let j : Fin n := ⟨⌊t * u.2 / δ⌋.toNat, by omega⟩
  have hi : (i.val : ℤ) = ⌊t * u.1 / δ⌋ := Int.toNat_of_nonneg hf₁.1
  have hj : (j.val : ℤ) = ⌊t * u.2 / δ⌋ := Int.toNat_of_nonneg hf₂.1
  have hmem (p : Fin n × Fin n) :
      referenceLatticeMatrixApply (t • S) u ∈ referenceLatticeChiralGridBox S δ p ↔
        ⌊t * u.1 / δ⌋ = (p.1.val : ℤ) ∧ ⌊t * u.2 / δ⌋ = (p.2.val : ℤ) := by
    simpa only [hchart, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using
      referenceLatticeChiralGridBox_mem_iff S δ hδ p (referenceLatticeMatrixApply (t • S) u)
  refine ⟨(i, j), (hmem _).2 ⟨hi.symm, hj.symm⟩, ?_⟩
  intro p hp
  obtain ⟨hpi, hpj⟩ := (hmem _).1 hp
  apply Prod.ext <;> apply Fin.ext
  · exact_mod_cast hpi.symm.trans hi.symm
  · exact_mod_cast hpj.symm.trans hj.symm

/-- The canonical choice of grid side gives box lengths uniformly above one
half and at most one. -/
theorem referenceLatticeChiralGrid_width_bounds (t : ℝ) (ht : 1 ≤ t) :
    let n := ⌈t⌉₊
    0 < n ∧ 1 / 2 ≤ t / n ∧ t / n ≤ 1 := by
  intro n
  have hn' : t ≤ (n : ℝ) := Nat.le_ceil t
  have hn : 0 < n := by exact_mod_cast (show 0 < (n : ℝ) by linarith)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlt : (n : ℝ) < t + 1 := Nat.ceil_lt_add_one (by linarith)
  exact ⟨hn, (le_div_iff₀ hnR).mpr (by linarith), (div_le_iff₀ hnR).mpr (by simpa)⟩

end TiltedIsing.Impl.RG
