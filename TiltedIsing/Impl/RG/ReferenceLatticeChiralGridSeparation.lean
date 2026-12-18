-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralGridCover
public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellPeriodicity
import Mathlib.Tactic

/-! # Uniform separation outside the local chart neighborhoods, -/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- The canonical grid label of a box as an integer coordinate pair. -/
def referenceLatticeChiralGridLabel {n : ℕ} (i : Fin n × Fin n) : ℤ × ℤ :=
  (i.1.val, i.2.val)

/-- The near boxes with respect to an arbitrary lifted grid coordinate. -/
def referenceLatticeChiralGridNearBoxes (n r : ℕ) (i : ℤ × ℤ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun j =>
    referenceLatticeChiralGridLabel j ∈ referenceLatticeChiralGridNear n r i

/-- Passing from the canonical residues to box labels preserves the degree bound. -/
theorem referenceLatticeChiralGridNearBoxes_card_le (n r : ℕ) (i : ℤ × ℤ) :
    (referenceLatticeChiralGridNearBoxes n r i).card ≤ (2 * r + 1) ^ 2 := by
  refine le_trans ?_ (referenceLatticeChiralGridNear_card_le n r i)
  apply Finset.card_le_card_of_injOn (@referenceLatticeChiralGridLabel n)
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  · intro a _ b _ h
    apply Prod.ext <;> apply Fin.ext
    · have he := congrArg Prod.fst h
      change (a.1.val : ℤ) = (b.1.val : ℤ) at he
      exact_mod_cast he
    · have he := congrArg Prod.snd h
      change (a.2.val : ℤ) = (b.2.val : ℤ) at he
      exact_mod_cast he

/-- The near-box relation is symmetric on canonical labels. -/
theorem referenceLatticeChiralGridNearBoxes_symm (n r : ℕ) (hn : 0 < n)
    (i j : Fin n × Fin n) :
    j ∈ referenceLatticeChiralGridNearBoxes n r (referenceLatticeChiralGridLabel i) ↔
    i ∈ referenceLatticeChiralGridNearBoxes n r (referenceLatticeChiralGridLabel j) := by
  simp only [referenceLatticeChiralGridNearBoxes, Finset.mem_filter, Finset.mem_univ, true_and]
  apply referenceLatticeChiralGridNear_symm n hn
  · exact ⟨by simp [referenceLatticeChiralGridLabel], by simp [referenceLatticeChiralGridLabel]⟩
  · exact ⟨by change (i.1.val : ℤ) < (n : ℤ); exact_mod_cast i.1.isLt,
      by change (i.2.val : ℤ) < (n : ℤ); exact_mod_cast i.2.isLt⟩
  · exact ⟨by simp [referenceLatticeChiralGridLabel], by simp [referenceLatticeChiralGridLabel]⟩
  · exact ⟨by change (j.1.val : ℤ) < (n : ℤ); exact_mod_cast j.1.isLt,
      by change (j.2.val : ℤ) < (n : ℤ); exact_mod_cast j.2.isLt⟩

/-- At fixed compact shapes, boxes outside a single bounded-radius chart
neighborhood are separated by one physical unit from the row point at
every period image. This holds for row points anywhere in the plane. -/
theorem referenceLatticeChiralGrid_far_separation
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ S ∈ K, S.det ≠ 0) :
    ∃ r : ℕ, ∀ S ∈ K, ∀ (n : ℕ), 0 < n → ∀ δ : ℝ, 1 / 2 ≤ δ →
      ∀ (x y : ℝ × ℝ) (j : Fin n × Fin n),
      let u := referenceLatticeMatrixApply S⁻¹ x
      let i := (⌊u.1 / δ⌋, ⌊u.2 / δ⌋)
      j ∉ referenceLatticeChiralGridNearBoxes n r i →
      y ∈ referenceLatticeChiralGridBox S δ j →
      ∀ m : ℤ × ℤ, 1 ≤ momentumNorm (-(y - x) + referenceLatticePeriodHom ((δ * n) • S) m) := by
  obtain ⟨a, ha, hcoerce⟩ := referenceLattice_compact_uniform_coercivity K hK hdet
  let H := a⁻¹
  let r := ⌈2 * H + 1⌉.toNat
  have hr : (r : ℤ) = ⌈2 * H + 1⌉ :=
    Int.toNat_of_nonneg (Int.ceil_nonneg (by dsimp [H]; positivity))
  refine ⟨r, ?_⟩
  intro S hS n hn δ hδ x y j u i hfar hy m
  by_contra! hshort
  let v := referenceLatticeMatrixApply S⁻¹ y
  let z := (-(v - u) + (δ * n) • ((m.1 : ℝ), (m.2 : ℝ)))
  have hXu : referenceLatticeMatrixApply S u = x := by
    dsimp [u]
    rw [referenceLatticeMatrixApply_mul, Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr (hdet S hS)),
      referenceLatticeMatrixApply_one]
  have hYv : referenceLatticeMatrixApply S v = y := by
    dsimp [v]
    rw [referenceLatticeMatrixApply_mul, Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr (hdet S hS)),
      referenceLatticeMatrixApply_one]
  have he : referenceLatticeMatrixApply S z =
      -(y - x) + referenceLatticePeriodHom ((δ * n) • S) m := by
    rw [← hXu, ← hYv]
    change referenceLatticeMatrixApply S z = _ +
      referenceLatticeMatrixApply ((δ * n) • S) ((m.1 : ℝ), (m.2 : ℝ))
    ext <;> simp [z, referenceLatticeMatrixApply] <;> ring
  have hz : momentumNorm z ≤ H := by
    have h := hcoerce S hS z
    rw [he] at h
    simpa [H] using (le_inv_mul_iff₀ ha).mpr (h.trans hshort.le)
  have hfst : |z.1| ≤ H := by
    refine le_trans ?_ ((momentumProductNorm_le z).trans hz)
    exact (Real.norm_eq_abs z.1).symm.le.trans (norm_fst_le z)
  have hsnd : |z.2| ≤ H := by
    refine le_trans ?_ ((momentumProductNorm_le z).trans hz)
    exact (Real.norm_eq_abs z.2).symm.le.trans (norm_snd_le z)
  have hh (x₀ y₀ : ℝ) (m₀ : ℤ) (h : |-(y₀ - x₀) + (δ * n) * m₀| ≤ H) :
      |y₀ - x₀ + (δ * n) * (-m₀ : ℤ)| ≤ H := by
    rw [show y₀ - x₀ + (δ * n) * (-m₀ : ℤ) =
      - (-(y₀ - x₀) + (δ * n) * m₀) by push_cast; ring, abs_neg]
    exact h
  have h₁ := referenceLatticeChiralGrid_floor_displacement n δ H u.1 v.1 (-m.1) hδ
    (hh _ _ _ hfst)
  have h₂ := referenceLatticeChiralGrid_floor_displacement n δ H u.2 v.2 (-m.2) hδ
    (hh _ _ _ hsnd)
  have hδ' : 0 < δ := by linarith
  obtain ⟨hy₁, hy₂⟩ := (referenceLatticeChiralGridBox_mem_iff S δ hδ' j y).mp hy
  change ⌊v.1 / δ⌋ = _ at hy₁
  change ⌊v.2 / δ⌋ = _ at hy₂
  apply hfar
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  apply (referenceLatticeChiralGridNear_mem_iff n hn (r : ℤ) i
    (referenceLatticeChiralGridLabel j)
    ⟨by simp [referenceLatticeChiralGridLabel], by simp [referenceLatticeChiralGridLabel]⟩
    ⟨by change (j.1.val : ℤ) < (n : ℤ); exact_mod_cast j.1.isLt,
      by change (j.2.val : ℤ) < (n : ℤ); exact_mod_cast j.2.isLt⟩).mpr
  refine ⟨-m, ?_, ?_⟩
  · simpa only [i, referenceLatticeChiralGridLabel, Prod.fst_neg, ← hy₁, hr] using h₁
  · simpa only [i, referenceLatticeChiralGridLabel, Prod.snd_neg, ← hy₂, hr] using h₂

end TiltedIsing.Impl.RG
