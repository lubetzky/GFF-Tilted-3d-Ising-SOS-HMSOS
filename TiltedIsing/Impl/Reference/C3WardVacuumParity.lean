-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardVacuumLine
import Mathlib.Tactic

/-! # Reflection of the scalar shell line -/

public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG

private theorem wardVacuumMultiplier_neg
    (P : GMT20Parameters) (c : ℝ) (j : ℕ) (z : ℂ) (w : ℤˣ) (q : ℝ × ℝ) :
    packet7C3WardVacuumMultiplier P c j z w (-q) =
      -packet7C3WardVacuumMultiplier P c j z w q := by
  have hnorm : planeNorm (-q) = planeNorm q := by simp [planeNorm]
  have hχ (k : ℕ) : P.irCutoff c k (-q) = P.irCutoff c k q := by
    simp only [irCutoff, irProfile, hnorm]
  have hf : P.irShell c j (-q) = P.irShell c j q := by simp only [irShell, hχ]
  have hD : P.dispersion w (P.chart (-q)) = -P.dispersion w (P.chart q) := by
    rw [show -q = (-1 : ℝ) • q by simp, dispersion_chart_smul]
    simp
  simp only [packet7C3WardVacuumMultiplier, hf, hχ, hD, div_neg]

/-- Reversing a scalar line changes its sign, by the antiperiodic
involution on the actual retained modes. -/
theorem packet7C3WardVacuumPosition_neg
    (P : GMT20Parameters) (c L : ℝ) (hc : 0 < c) (hL : 0 < L)
    (j : ℕ) (z : ℂ) (w : ℤˣ) (x : ℝ × ℝ) :
    packet7C3WardVacuumPosition P c L j z w (-x) =
      -packet7C3WardVacuumPosition P c L j z w x := by
  let reflect (n : ℤ × ℤ) : ℤ × ℤ := (-n.1-1,-n.2-1)
  have hm (n : ℤ × ℤ) : adaptedMode L (reflect n) = -adaptedMode L n := by
    ext <;> simp only [adaptedMode, reflect, Prod.fst_neg, Prod.snd_neg] <;> push_cast <;> ring
  have hinv (n : ℤ × ℤ) : reflect (reflect n) = n := by
    ext <;> dsimp [reflect] <;> omega
  have hmem (n : ℤ × ℤ) (hn : n ∈ irModes c L) : reflect n ∈ irModes c L := by
    by_contra h
    have hp := le_planeNorm_of_not_mem_irModes hc hL h
    rw [hm, show planeNorm (-adaptedMode L n) = planeNorm (adaptedMode L n) by
      simp [planeNorm]] at hp
    exact (not_lt_of_ge hp) (Finset.mem_filter.mp hn).2
  unfold packet7C3WardVacuumPosition
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_nbij' reflect reflect hmem hmem (fun i _ => hinv i) (fun i _ => hinv i)
  intro i _
  rw [hm]
  have he :
      momentumPairing (adaptedMode L i) (-x) = momentumPairing (-adaptedMode L i) x := by
    simp only [momentumPairing, Prod.fst_neg, Prod.snd_neg]
    ring
  rw [he, wardVacuumMultiplier_neg P c j z w (adaptedMode L i), neg_mul, neg_neg]

/-- The absolute outgoing line is independent of the orientation of an
edge chosen when rooting its Wick tree. -/
theorem packet7C3WardVacuumPosition_norm_neg
    (P : GMT20Parameters) (c L : ℝ) (hc : 0 < c) (hL : 0 < L)
    (j : ℕ) (z : ℂ) (w : ℤˣ) (x : ℝ × ℝ) :
    ‖packet7C3WardVacuumPosition P c L j z w (-x)‖ =
      ‖packet7C3WardVacuumPosition P c L j z w x‖ := by
  rw [packet7C3WardVacuumPosition_neg P c L hc hL j z w x, norm_neg]

end TiltedIsing.Impl.Reference
