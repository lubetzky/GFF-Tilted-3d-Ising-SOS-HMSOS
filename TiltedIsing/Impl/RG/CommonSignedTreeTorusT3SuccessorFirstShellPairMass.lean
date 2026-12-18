-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic

/-! # Absolute mass of a masked first-shell pair -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- Schur's bound on an arbitrary finite subwindow of a paired site read.
Only the square masses of the two receiving columns and the row and
column masses of the pair are used. -/
theorem physicalT3_maskedPair_mass_le_of_squares
    {I J : Type*} [Fintype I] [Fintype J]
    (W : Finset (I × J)) (B : I → ℂ) (U : J → ℂ) (K : I → J → ℂ) (L : ℝ)
    (hrow : ∀ i, ∑ j, ‖K i j‖ ≤ L) (hcol : ∀ j, ∑ i, ‖K i j‖ ≤ L) :
    (∑ p ∈ W, ‖B p.1 * K p.1 p.2 * U p.2‖) ≤
      L * ((∑ i, ‖B i‖ ^ 2) + ∑ j, ‖U j‖ ^ 2) / 2 := by
  let F (p : I × J) := (‖B p.1‖ ^ 2 + ‖U p.2‖ ^ 2) * ‖K p.1 p.2‖
  have hF (p : I × J) : 2 * ‖B p.1 * K p.1 p.2 * U p.2‖ ≤ F p := by
    rw [norm_mul, norm_mul, show 2 * (‖B p.1‖ * ‖K p.1 p.2‖ * ‖U p.2‖) =
      (2 * ‖B p.1‖ * ‖U p.2‖) * ‖K p.1 p.2‖ by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖B p.1‖ - ‖U p.2‖)])
      (norm_nonneg _)
  have h := calc
    2 * (∑ p ∈ W, ‖B p.1 * K p.1 p.2 * U p.2‖) ≤ ∑ p ∈ W, F p := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => hF p
    _ ≤ ∑ p, F p := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun p _ _ => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (norm_nonneg _))
    _ = (∑ i, ‖B i‖ ^ 2 * (∑ j, ‖K i j‖)) +
        ∑ j, ‖U j‖ ^ 2 * (∑ i, ‖K i j‖) := by
      simp only [F, add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type]
      rw [Finset.sum_comm (f := fun i j => ‖U j‖ ^ 2 * ‖K i j‖)]
      simp only [Finset.mul_sum]
    _ ≤ (∑ i, ‖B i‖ ^ 2 * L) + ∑ j, ‖U j‖ ^ 2 * L :=
      add_le_add (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _))
        (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcol j) (sq_nonneg _))
    _ = L * ((∑ i, ‖B i‖ ^ 2) + ∑ j, ‖U j‖ ^ 2) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      ring
  linarith

/-- Parseval for the normalized inverse Fourier sum on a finite quotient. -/
theorem physicalT3_pairReceiving_fourier_sqMass {Q : Type*} [AddCommGroup Q] [Fintype Q]
    (a : AddChar Q ℂ → ℂ) :
    (∑ x : Q, ‖(Fintype.card Q : ℂ)⁻¹ * ∑ χ, a χ * χ x‖ ^ 2) =
      (Fintype.card Q : ℝ)⁻¹ * ∑ χ, ‖a χ‖ ^ 2 := by
  let N := (Fintype.card Q : ℂ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have horth (χ ψ : AddChar Q ℂ) :
      (∑ x : Q, χ x * ψ (-x)) = if χ = ψ then N else 0 := by
    calc
      _ = ∑ x : Q, (χ / ψ) x := by
        apply Finset.sum_congr rfl
        intro x _
        rw [AddChar.div_apply, AddChar.map_neg_eq_inv]
      _ = _ := by
        rw [AddChar.sum_eq_ite]
        simp [N, show χ / ψ = 0 ↔ χ = ψ by change χ / ψ = 1 ↔ χ = ψ; rw [div_eq_one]]
  have hconj (χ : AddChar Q ℂ) (x : Q) : starRingEnd ℂ (χ x) = χ (-x) := by
    rw [AddChar.map_neg_eq_inv]
    apply eq_inv_of_mul_eq_one_left
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm, AddChar.norm_apply]
    norm_num
  let t (χ ψ : AddChar Q ℂ) (x : Q) := (starRingEnd ℂ (a χ) * a ψ) * (ψ x * χ (-x))
  have he (x : Q) :
      (((‖N⁻¹ * ∑ χ, a χ * χ x‖ ^ 2 : ℝ) : ℂ)) =
        (N⁻¹ * N⁻¹) * (∑ χ, ∑ ψ, t χ ψ x) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    simp only [map_mul, map_inv₀, N, map_natCast, map_sum, hconj]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro χ _
    apply Finset.sum_congr rfl
    intro ψ _
    unfold t
    ring
  have hsum : (∑ x : Q, ∑ χ, ∑ ψ, t χ ψ x) =
      (∑ χ, starRingEnd ℂ (a χ) * a χ) * N := by
    rw [Finset.sum_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro χ _
    rw [Finset.sum_comm]
    simp only [t, ← Finset.mul_sum, horth, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
  change (∑ x : Q, (((‖N⁻¹ * ∑ χ, a χ * χ x‖ ^ 2 : ℝ) : ℂ))) =
    N⁻¹ * ∑ χ, (((‖a χ‖ ^ 2 : ℝ) : ℂ))
  calc
    _ = ∑ x : Q, (N⁻¹ * N⁻¹) * (∑ χ, ∑ ψ, t χ ψ x) :=
      Finset.sum_congr rfl fun x _ => he x
    _ = _ := by
      rw [← Finset.mul_sum, hsum]
      simp only [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
      field_simp [hN]

end TiltedIsing.Impl.RG.Packet3
