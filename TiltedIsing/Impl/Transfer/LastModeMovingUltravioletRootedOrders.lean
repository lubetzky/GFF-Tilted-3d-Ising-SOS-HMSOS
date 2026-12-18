-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessSlotSplit
import TiltedIsing.Impl.RG.FirstTreesInputWindowRoot
import TiltedIsing.Impl.RG.FirstSourcesQuantitativeRooted
import Mathlib.Tactic

/-! # Volume-normalized summation of ultraviolet Taylor orders -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical ENNReal

/-- The full positive torus tuple sum with its Taylor factorials is
bounded by the spatial rooted series summed over the two colours.
The one quotient-volume division then cancels the number of roots. -/
theorem lastMode_ultraviolet_rootedOrders_le
    {T : RGTorusShape} (activity : RGTorusPattern T → ℝ≥0∞)
    (edge : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (u G δ s : ℝ) (hu : 0 < u) (hG : 0 ≤ G) (hδ : 0 ≤ δ) (hs : 0 < s)
    (hrow : ∀ x, (∑' y, edge x y) ≤ ENNReal.ofReal G)
    (hbudget : ∀ x, (∑' p, if x ∈ rgTorusPatternSupport p then
      activity p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (rgTorusPatternSupport p)
      else 0) ≤ ENNReal.ofReal δ)
    (hsmall : 8 * G * δ ≤ u) :
    let Γ := torusFirstStepModePeriodLattice T
    let V := Fintype.card (HexCoord ⧸ Γ)
    (∑' r : ℕ, ENNReal.ofReal ((V : ℝ)⁻¹ * ((r + 1).factorial : ℝ)⁻¹ * (s ^ 2)⁻¹) *
      ∑ f : Fin (r + 1) → RGTorusPattern T,
        firstTreePatternTupleWeight (fun v => rgTorusPatternSupport (f v)) (activity ∘ f) edge id) ≤
      ENNReal.ofReal (4 * δ / s ^ 2) := by
  intro Γ V
  let X := QuotientHexVertex (rgPeriodLattice T.basis)
  let support := fun p : RGTorusPattern T => rgTorusPatternSupport p
  let mass (r : ℕ) := ∑ f : Fin (r + 1) → RGTorusPattern T,
    firstTreePatternTupleWeight support activity edge f
  have hmass (r : ℕ) :
      (∑ f : Fin (r + 1) → RGTorusPattern T,
        firstTreePatternTupleWeight (fun v => rgTorusPatternSupport (f v)) (activity ∘ f) edge id) =
        mass r := by
    unfold mass firstTreePatternTupleWeight firstTreePatternUnrootedTerm
    rfl
  have hwindow := firstTreePatternTupleWeight_window_le support activity edge (Finset.univ : Finset X)
    rgTorusPatternSupport_nonempty'
  simp only [Finset.subset_univ, ite_true, div_eq_mul_inv, tsum_fintype, ← Finset.sum_mul] at hwindow
  change (∑' r, mass r * (r.factorial : ℝ≥0∞)⁻¹) ≤
    ∑ x : X, firstTreePatternSeries support activity edge x at hwindow
  have hseries : (∑' r, mass r * ((r + 1).factorial : ℝ≥0∞)⁻¹) ≤
      (Fintype.card X : ℝ≥0∞) * ENNReal.ofReal (2 * δ) := by
    calc
      _ ≤ ∑' r, mass r * (r.factorial : ℝ≥0∞)⁻¹ := by
        apply ENNReal.tsum_le_tsum
        intro r
        apply mul_le_mul_of_nonneg_left _ bot_le
        apply ENNReal.inv_le_inv.mpr
        exact_mod_cast Nat.factorial_le (Nat.le_succ r)
      _ ≤ _ := hwindow.trans (by
        simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
          (Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset X)) =>
            firstSourcePatternSeries_le_twice_budget support activity edge u G δ hu hG hδ
              hrow (fun root => by
                refine le_trans (le_of_eq ?_) (hbudget root)
                apply tsum_congr
                intro pat
                by_cases hmem : root ∈ rgTorusPatternSupport pat <;>
                  simp only [support, hmem, ite_true, ite_false]) hsmall x))
  have hV : 0 < (V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : Fintype.card X = 2 * V := by
    have he := Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv
    rw [← Nat.card_eq_fintype_card]
    change Nat.card ((HexCoord ⧸ rgPeriodLattice T.basis) × Bool) = 2 * V
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_bool, he]
    exact Nat.mul_comm _ _
  have hpref (r : ℕ) :
      ENNReal.ofReal ((V : ℝ)⁻¹ * ((r + 1).factorial : ℝ)⁻¹ * (s ^ 2)⁻¹) =
        ((V : ℝ≥0∞)⁻¹ * ENNReal.ofReal (s ^ 2)⁻¹) * ((r + 1).factorial : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (V : ℝ)⁻¹ * ((r + 1).factorial : ℝ)⁻¹),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (V : ℝ)⁻¹),
      ENNReal.ofReal_inv_of_pos hV, ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < ((r + 1).factorial : ℝ)),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    ac_rfl
  simp only [hmass, hpref]
  calc
    _ = ((V : ℝ≥0∞)⁻¹ * ENNReal.ofReal (s ^ 2)⁻¹) *
        ∑' r, mass r * ((r + 1).factorial : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ => by ac_rfl
    _ ≤ ((V : ℝ≥0∞)⁻¹ * ENNReal.ofReal (s ^ 2)⁻¹) *
        ((Fintype.card X : ℝ≥0∞) * ENNReal.ofReal (2 * δ)) :=
      mul_le_mul_of_nonneg_left hseries bot_le
    _ = _ := by
      rw [hcard, Nat.cast_mul, Nat.cast_ofNat]
      calc
        _ = ((V : ℝ≥0∞)⁻¹ * V) *
            ((2 : ℝ≥0∞) * ENNReal.ofReal (s ^ 2)⁻¹ * ENNReal.ofReal (2 * δ)) := by ac_rfl
        _ = _ := by
          rw [ENNReal.inv_mul_cancel (by exact_mod_cast (Fintype.card_ne_zero : V ≠ 0)) (by simp), one_mul,
            ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ)),
            ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (s ^ 2)⁻¹)]
          congr 1
          rw [div_eq_mul_inv]
          ring

end TiltedIsing.Impl.Transfer
