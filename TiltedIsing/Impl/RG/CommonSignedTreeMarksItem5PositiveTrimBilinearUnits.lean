-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimBilinearIndex

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimColumn
import Mathlib.Tactic

/-! # Degree, jet and spatial units on the singleton trim column -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5RelativeSourceSlot

/-- In this sector the engineering power is zero. The factor b²/2!
is identical at both ends of the sampler column. -/
theorem weight_bilinear_zero (e : Item5PinnedSources 0 0) (l : Fin 2 → JetLeg)
    (x : Fin 2 → Pt) (κ b s t : ℝ) (hb : 0 < b) (_ht : 0 < t) :
    (bilinear e l x).weight κ b s t 0 =
      ENNReal.ofReal (b ^ 2 / 2) * ENNReal.ofReal (t ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (fun _ : Fin 1 => 0))))) := by
  have hp : item5TranslateSourcePlacement 2 0 0 0 (x, e) = (x, e) := by
    apply Prod.ext
    · funext k
      change x k + (0 - 0) = x k
      simp
    · apply Subtype.ext
      funext k
      change item5SourceAt (anchor (e.val k) + (0 - 0)) (e.val k).2 = e.val k
      simp only [sub_self, add_zero, item5SourceAt_reconstruct]
  have he : anchor ∘ e.val = fun _ : Fin 1 => (0 : Pt) := by
    funext k
    rw [show k = 0 from Fin.ext (by omega)]
    exact e.property
  have hd : engineeringDimension 2 1 = 0 := by norm_num [engineeringDimension]
  unfold weight bilinear
  simp only [zero_add, hp, he, hd, neg_zero, Real.rpow_zero, mul_one,
    Nat.factorial_two, Nat.cast_ofNat]
  rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ b ^ 2 / 2)]
  congr 1
  ring

/-- In degree two, the relative weight is invariant under the
exterior permutation of the two field occurrences. -/
theorem weight_bilinear_permute (e : Item5PinnedSources 0 0) (l : Fin 2 → JetLeg)
    (x : Fin 2 → Pt) (π : Equiv.Perm (Fin 2)) (κ b s t : ℝ)
    (hb : 0 < b) (ht : 0 < t) :
    (bilinear e (l ∘ π) (x ∘ π)).weight κ b s t 0 = (bilinear e l x).weight κ b s t 0 := by
  rw [weight_bilinear_zero e _ _ κ b s t hb ht, weight_bilinear_zero e _ _ κ b s t hb ht,
    Item5SourceTrimAddress.bilinearColumn_permute_sites]
  have hj : jetWordOrder (l ∘ π) = jetWordOrder l := Equiv.sum_comp π (fun i => (l i).2.order)
  rw [hj]

end Item5RelativeSourceSlot

namespace Item5BilinearForwardIx

/-- The full weighted output of a forward derivative probe is at most
half the weighted input. The reversed exterior permutation and the
source-relative field positions both stay on the same column. -/
theorem derivative_weight_le (D : KernelChart) (j : ℕ) (e : Item5PinnedSources 0 0)
    (l : Fin 2 → JetLeg) (x : Fin 2 → Pt) (π : Equiv.Perm (Fin 2))
    {κ b s t : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (ht : 0 < t) (hts : t ≤ s) :
    let c : Item5BilinearForwardIx := (π, .inl ())
    (c.output e l x).weight κ b t t 0 *
      ‖((c.output e l x).relativeTrimProbe D j (c.probe x)).weight‖ₑ ≤
      ENNReal.ofReal (1 / 2) * (Item5RelativeSourceSlot.bilinear e l x).weight κ b s t 0 := by
  intro c
  have hp : ‖((c.output e l x).relativeTrimProbe D j (c.probe x)).weight‖ₑ ≤
      ENNReal.ofReal (1 / 2) := by
    change ‖((Item5RelativeSourceSlot.bilinear e (l ∘ π.symm) (x ∘ π.symm)).relativeTrimProbe
      D j (.inr (π, .inl ()))).weight‖ₑ ≤ _
    rw [Item5RelativeSourceSlot.relativeTrimProbe_bilinear]
    simp only [Item5SourceTrimAddress.bilinearProbe]
    split_ifs
    · simp
    · simp only [mul_one, ← ofReal_norm, Nat.factorial_two,
        Nat.cast_ofNat]
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h, one_div]
  change (Item5RelativeSourceSlot.bilinear e (l ∘ π.symm) (x ∘ π.symm)).weight κ b t t 0 *
    ‖((c.output e l x).relativeTrimProbe D j (c.probe x)).weight‖ₑ ≤ _
  rw [Item5RelativeSourceSlot.weight_bilinear_permute e l x π.symm κ b t t hb ht]
  rw [mul_comm (ENNReal.ofReal (1 / 2))]
  exact mul_le_mul' ((Item5RelativeSourceSlot.bilinear e l x).weight_spatialScale_mono hκ hb ht hts 0) hp

end Item5BilinearForwardIx

end TiltedIsing.Impl.RG.Packet3
