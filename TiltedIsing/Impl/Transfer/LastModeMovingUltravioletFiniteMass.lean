-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChartMass
import Mathlib.Tactic

/-! # Finite spatial mass of a moving ultraviolet Taylor order -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The same quotient diameter computed on the image of the surviving labels. -/
@[expose] noncomputable def lastModeOutputDiameter {I : Type*}
    (Γ : AddSubgroup (ℤ × ℤ)) (position : I → Q[Γ]) (U : Finset I) : ℝ :=
  ↑((U ×ˢ U).sup fun ij =>
    Real.toNNReal (finiteVolumeJetDistance Γ (position ij.1 - position ij.2)))

theorem lastModeOutputDiameter_image {I : Type*} [DecidableEq I] {n : ℕ}
    (Γ : AddSubgroup (ℤ × ℤ)) (position : I → Q[Γ]) (label : Fin n → I) :
    lastModeOutputDiameter Γ position (Finset.univ.image label) =
      finiteVolumeJetDiameter Γ (position ∘ label) := by
  unfold lastModeOutputDiameter finiteVolumeJetDiameter
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.le_sup
      (f := fun ij : Fin n × Fin n =>
        Real.toNNReal (finiteVolumeJetDistance Γ (position (label ij.1) - position (label ij.2))))
      (b := (i, j)) (Finset.mem_univ _)
  · apply Finset.sup_le
    rintro ⟨i, j⟩ _
    have hi : label i ∈ Finset.univ.image label :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hj : label j ∈ Finset.univ.image label :=
      Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    exact Finset.le_sup
      (f := fun ij : I × I => Real.toNNReal (finiteVolumeJetDistance Γ (position ij.1 - position ij.2)))
      (b := (label i, label j)) (Finset.mem_product.mpr ⟨hi, hj⟩)

/-- A spatial monomial enters the engineering sum only at its own
degree. After this reindexing the weight is on one finite exterior
index, ready to interchange with the forest and output-label sums. -/
theorem lastMode_ultravioletEngineeringMass_eq
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ} (x : Fin (2 * d) → Q[Γ])
    (mass : Finset (Fin (2 * d)) → ℝ) (hmass : ∀ U, 0 ≤ mass U)
    (q κ ρ s : ℝ) (hq : 0 ≤ q) (hρ : 0 < ρ) (hs : 0 < s) :
    (∑' k : ℕ, ENNReal.ofReal (q *
      ∑ U : Finset (Fin (2 * d)),
        if h : U.card = k + 2 then
          (2 : ℝ) ^ (k + 2) *
            ((ρ ^ (k + 2) * s ^ ((k + 2 : ℝ) / 2 - 2)) *
              Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ
                (x ∘ U.orderEmbOfFin h)))) * mass U
        else 0)) =
      ENNReal.ofReal (q * ∑ U : Finset (Fin (2 * d)),
        if 2 ≤ U.card then
          (2 * ρ) ^ U.card * s ^ ((U.card : ℝ) / 2 - 2) *
            Real.exp (κ * Real.sqrt (s * lastModeOutputDiameter Γ x U)) * mass U
        else 0) := by
  let w (U : Finset (Fin (2 * d))) :=
    (2 * ρ) ^ U.card * s ^ ((U.card : ℝ) / 2 - 2) *
      Real.exp (κ * Real.sqrt (s * lastModeOutputDiameter Γ x U)) * mass U
  have hw (U) : 0 ≤ w U := by
    have hu := hmass U
    dsimp [w]
    positivity
  have hterm (k : ℕ) (U : Finset (Fin (2 * d))) :
      (if h : U.card = k + 2 then
        (2 : ℝ) ^ (k + 2) *
          ((ρ ^ (k + 2) * s ^ ((k + 2 : ℝ) / 2 - 2)) *
            Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ
              (x ∘ U.orderEmbOfFin h)))) * mass U else 0) =
      if U.card = k + 2 then w U else 0 := by
    split_ifs with h
    · have he : (Finset.univ.image (U.orderEmbOfFin h)) = U := by
        ext j
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        change j ∈ Set.range (U.orderEmbOfFin h) ↔ j ∈ U
        rw [Finset.range_orderEmbOfFin]
        rfl
      have hd := lastModeOutputDiameter_image Γ x (U.orderEmbOfFin h)
      rw [he] at hd
      dsimp only [w]
      rw [← hd, h, Nat.cast_add, Nat.cast_ofNat, mul_pow]
      ring
    · rfl
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range (2 * d))]
  swap
  · intro k hk
    have hk' : 2 * d ≤ k := Nat.le_of_not_lt (fun h => hk (Finset.mem_range.mpr h))
    have hne (U : Finset (Fin (2 * d))) : U.card ≠ k + 2 := by
      have hc : U.card ≤ 2 * d := by simpa using U.card_le_univ
      omega
    simp [hne]
  have hnonneg (k : ℕ) :
      0 ≤ q * ∑ U, if U.card = k + 2 then w U else 0 :=
    mul_nonneg hq (Finset.sum_nonneg fun U _ => by split_ifs; exact hw U; exact le_rfl)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hnonneg k)]
  congr 1
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro U _
  by_cases h : 2 ≤ U.card
  · have hcard : U.card ≤ 2 * d := by simpa using U.card_le_univ
    have hk : U.card - 2 ∈ Finset.range (2 * d) := Finset.mem_range.mpr (by omega)
    rw [ite_eq_left h, Finset.sum_eq_single (U.card - 2)]
    · exact ite_eq_left (by omega)
    · intro k _ hk
      exact ite_eq_right (by omega)
    · exact fun h' => (h' hk).elim
  · have hne (k : ℕ) : U.card ≠ k + 2 := by omega
    simp [h, hne]

end TiltedIsing.Impl.Transfer
