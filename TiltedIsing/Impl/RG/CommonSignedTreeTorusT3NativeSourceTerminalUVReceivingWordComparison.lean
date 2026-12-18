-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVSmoothOutgoing
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWeight
import TiltedIsing.Impl.RG.CommonSignedTreeTorusChannelWinding
import Mathlib.Tactic

/-! # Signed comparison of the receiving rows on a common UV history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem receivingProduct_sub_mass_le {Q : Type*} [Fintype Q] {d : ℕ}
    (W : Q → ℝ) (hW : ∀ x, 0 ≤ W x)
    (u v : Fin d → Fin 2 → Q → ℂ) (cap : Fin d → ℝ) (gain : ℝ)
    (hu : ∀ j w, ∑ x, W x * ‖u j w x‖ ≤ cap j)
    (hv : ∀ j w, ∑ x, W x * ‖v j w x‖ ≤ cap j)
    (hd : ∀ j w, ∑ x, W x * ‖u j w x - v j w x‖ ≤ gain * cap j) :
    (∑ w : Fin d → Fin 2, ∑ x : Fin d → Q,
      (∏ j, W (x j)) * ‖(∏ j, u j (w j) (x j)) - (∏ j, v j (w j) (x j))‖) ≤
      (d : ℝ) * (gain * ∏ j, 2 * cap j) := by
  let row (i j : Fin d) (w : Fin 2) (x : Q) :=
    if j < i then v j w x else if j = i then u j w x - v j w x else u j w x
  let charge (i j : Fin d) := if j = i then gain else 1
  have hrow (i j : Fin d) (w : Fin 2) :
      (∑ x, W x * ‖row i j w x‖) ≤ charge i j * cap j := by
    by_cases hj : j < i
    · simpa only [row, charge, ite_eq_left hj, ite_eq_right (ne_of_lt hj), one_mul] using hv j w
    · by_cases he : j = i
      · simpa only [row, charge, ite_eq_right hj, ite_eq_left he] using hd j w
      · simpa only [row, charge, ite_eq_right hj, ite_eq_right he, one_mul] using hu j w
  have hproduct (i : Fin d) :
      (∑ w : Fin d → Fin 2, ∑ x : Fin d → Q, ∏ j, W (x j) * ‖row i j (w j) (x j)‖) ≤
        gain * ∏ j, 2 * cap j := by
    calc
      _ = ∏ j : Fin d, ∑ w : Fin 2, ∑ x : Q, W x * ‖row i j w x‖ := by
        rw [Fintype.prod_sum]
        simp_rw [Fintype.prod_sum]
      _ ≤ ∏ j : Fin d, charge i j * (2 * cap j) := by
        apply Finset.prod_le_prod₀
        · exact fun j _ => Finset.sum_nonneg fun w _ =>
            Finset.sum_nonneg fun x _ => mul_nonneg (hW x) (norm_nonneg _)
        · intro j _
          calc
            _ ≤ ∑ _w : Fin 2, charge i j * cap j := Finset.sum_le_sum fun w _ => hrow i j w
            _ = _ := by simp only [Fin.sum_univ_two]; ring
      _ = _ := by
        rw [Finset.prod_mul_distrib, show (∏ j : Fin d, charge i j) = gain by simp [charge]]
  calc
    _ ≤ ∑ w : Fin d → Fin 2, ∑ x : Fin d → Q, ∑ i : Fin d,
          ∏ j, W (x j) * ‖row i j (w j) (x j)‖ := by
      apply Finset.sum_le_sum
      intro w _
      apply Finset.sum_le_sum
      intro x _
      rw [product_sub_product_first]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
        (Finset.prod_nonneg fun j _ => hW (x j))).trans_eq ?_
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_prod, ← Finset.prod_mul_distrib]
    _ = ∑ i : Fin d, ∑ w : Fin d → Fin 2, ∑ x : Fin d → Q,
          ∏ j, W (x j) * ‖row i j (w j) (x j)‖ := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin d → Q)))
        (t := (Finset.univ : Finset (Fin d)))]
      rw [Finset.sum_comm]
    _ ≤ ∑ _ : Fin d, gain * ∏ j, 2 * cap j := Finset.sum_le_sum fun i _ => hproduct i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- With source sites, emitting sites and signed image masks held fixed, a
change of receiving rows is charged once in the chart mass of the word. -/
theorem physicalT3_uvReceivingWord_sub_chartMass_le_of_slotBounds
    {T : RGTorusShape} {d l : ℕ} [Fintype Q[T]]
    (e : Fin l → Q[T]) (z : Fin d → Q[T]) (b : ℂ) {κ ρ s : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s)
    (u v : Fin d → Fin 2 → Q[T] → ℂ) (cap : Fin d → ℝ) (gain : ℝ)
    (hu : ∀ j w, firstStepTorusWeightedNorm Γ[T] (κ * Real.sqrt s) (u j w) ≤ cap j)
    (hv : ∀ j w, firstStepTorusWeightedNorm Γ[T] (κ * Real.sqrt s) (v j w) ≤ cap j)
    (hd : ∀ j w, firstStepTorusWeightedNorm Γ[T] (κ * Real.sqrt s)
      (fun x => u j w x - v j w x) ≤ gain * cap j) :
    (∑ w : Fin d → Fin 2, ∑ x : Fin d → Q[T],
      (ρ * Real.sqrt s)^d / s^2 *
      (Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim e (fun j => x j + z j)))) *
       ‖b * ((∏ j, u j (w j) (x j)) - (∏ j, v j (w j) (x j)))‖)) ≤
      Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim e z))) * ‖b‖ *
        ((ρ * Real.sqrt s)^d / s^2 * ((d : ℝ) * (gain * ∏ j, 2 * cap j))) := by
  let W (x : Q[T]) := Real.exp ((κ * Real.sqrt s) * Real.sqrt (infraredTorusDistance Γ[T] x))
  let price := (ρ * Real.sqrt s)^d / s^2
  let pin := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim e z)))
  have hprice : 0 ≤ price := by dsimp [price]; positivity
  have hpin : 0 ≤ pin := Real.exp_nonneg _
  have hword := receivingProduct_sub_mass_le W (fun _ => Real.exp_nonneg _) u v cap gain hu hv hd
  calc
    _ ≤ ∑ w : Fin d → Fin 2, ∑ x : Fin d → Q[T],
        (price * (pin * ‖b‖)) * ((∏ j, W (x j)) *
          ‖(∏ j, u j (w j) (x j)) - (∏ j, v j (w j) (x j))‖) := by
      apply Finset.sum_le_sum
      intro w _
      apply Finset.sum_le_sum
      intro x _
      have hSpatial := physicalT3_uvSourcedDiameterWeight_le_of_receivingDisplacements Γ[T] e z x hκ hs.le
      change _ ≤ pin * ∏ j, W (x j) at hSpatial
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSpatial
        (norm_nonneg _)) hprice).trans_eq ?_
      rw [norm_mul]
      ring
    _ ≤ (price * (pin * ‖b‖)) * ((d : ℝ) * (gain * ∏ j, 2 * cap j)) := by
      simp_rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hword (mul_nonneg hprice (mul_nonneg hpin (norm_nonneg _)))
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3
