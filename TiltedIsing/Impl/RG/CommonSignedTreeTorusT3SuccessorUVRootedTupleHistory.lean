-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPatternSeries
public import TiltedIsing.Impl.RG.FirstTreesPatternConvolution
import Mathlib.Tactic

/-! # Root and length reserves for sums over individual UV histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal

/-- A selected outgoing occurrence induces a pin on its original owner.
An absolute bound on the individual tuple histories then consumes one
external line mass and the exact rooted factorial, allowing the chosen
owner and site to vary with the history. -/
theorem uvRootedTupleHistory_mass_le_of_supportTrees
    {P X : Type*} [Countable X]
    (support : P → Finset X) (activity : P → ℝ≥0∞) (line : X → X → ℝ≥0∞)
    (hsymm : ∀ x y, line x y = line y x)
    (Hist : (r : ℕ) → (Fin (r+1) → P) → Type*)
    (mass : ∀ r p, Hist r p → ℝ≥0∞)
    (owner : ∀ r p, Hist r p → Fin (r+1))
    (site : ∀ r p, Hist r p → X)
    (hsite : ∀ r p h, site r p h ∈ support (p (owner r p h)))
    (hMass : ∀ r p, (∑' h, mass r p h) ≤ firstTreePatternTupleWeight support activity line p)
    (leg : X → ℝ≥0∞) {u : ℝ} (hu : 0 < u) (G δ : ℝ≥0∞)
    (hrow : ∀ x, (∑' y, line x y) ≤ G)
    (hactivity : ∀ x, (∑' p, if x ∈ support p then
      activity p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u) (support p) else 0) ≤ δ) :
    (∑' r : ℕ, (∑' p : Fin (r+1) → P, ∑' h, mass r p h * leg (site r p h)) /
      ((r+1).factorial : ℝ≥0∞)) ≤
      (δ / (1-4*(G*δ/ENNReal.ofReal u))) * ∑' x, leg x := by
  calc
    _ ≤ ∑' r : ℕ, (∑' p : Fin (r+1) → P, firstTreePatternTupleWeight support activity line p *
          ∑ i : Fin (r+1), ∑ x ∈ support (p i), leg x) / ((r+1).factorial : ℝ≥0∞) := by
      apply ENNReal.tsum_le_tsum
      intro r
      apply ENNReal.div_le_div_right
      apply ENNReal.tsum_le_tsum
      intro p
      let g := ∑ i : Fin (r+1), ∑ x ∈ support (p i), leg x
      have hg (h : Hist r p) : leg (site r p h) ≤ g :=
        (Finset.single_le_sum (fun _ _ => bot_le) (hsite r p h)).trans
          (Finset.single_le_sum (f := fun i => ∑ x ∈ support (p i), leg x)
            (fun _ _ => bot_le) (Finset.mem_univ (owner r p h)))
      calc
        _ ≤ ∑' h, mass r p h * g := ENNReal.tsum_le_tsum fun h => mul_le_mul' le_rfl (hg h)
        _ = (∑' h, mass r p h) * g := ENNReal.tsum_mul_right
        _ ≤ _ := mul_le_mul' (hMass r p) le_rfl
    _ ≤ _ := firstTreePatternMarkedSeries_bound support activity line hsymm leg _
      (firstTreePatternSeries_bound support activity line u hu G δ hrow hactivity)

/-- If the complete weighted row envelope is finite, every long
restriction is dominated by a single summable envelope, with the
decay evaluated at the prescribed threshold on that side. -/
theorem uvRootedTupleHistory_longMass_le_of_weightedMass
    {H : Type*} (mass : H → ℝ≥0∞) (length : H → ℝ)
    {s c R : ℝ} (hs : 0 ≤ s) (hc : 0 ≤ c)
    (B : ℝ≥0∞)
    (hB : (∑' h, ENNReal.ofReal (Real.exp (c * Real.sqrt (s * length h))) * mass h) ≤ B) :
    (∑' h : {h : H // R ≤ length h}, mass h.val) ≤
      ENNReal.ofReal (Real.exp (-c * Real.sqrt (s * R))) * B := by
  let d := (-c) * Real.sqrt (s * R)
  let e := ENNReal.ofReal (Real.exp d)
  let w h := ENNReal.ofReal (Real.exp (c * Real.sqrt (s * length h))) * mass h
  have hpoint (h : {h : H // R ≤ length h}) : mass h.val ≤ e * w h.val := by
    have hle : -d ≤ c * Real.sqrt (s * length h.val) := by
      simpa only [d, neg_mul, neg_neg] using
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h.property hs)) hc
    calc
      _ = ENNReal.ofReal (Real.exp d * Real.exp (-d)) * mass h.val := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ e * w h.val := by
        rw [ENNReal.ofReal_mul (Real.exp_nonneg _), mul_assoc]
        exact mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle)) le_rfl)
  change _ ≤ e * B
  calc
    _ ≤ ∑' h : {h : H // R ≤ length h}, e * w h.val := ENNReal.tsum_le_tsum hpoint
    _ = e * ∑' h : {h : H // R ≤ length h}, w h.val := ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul' le_rfl
      ((ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective w).trans hB)

end TiltedIsing.Impl.RG.Packet3
