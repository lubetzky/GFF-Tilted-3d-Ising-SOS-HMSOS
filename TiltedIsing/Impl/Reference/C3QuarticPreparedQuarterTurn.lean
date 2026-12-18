-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3NativeRun
public import TiltedIsing.Impl.RG.ReferenceDensityBubble
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import Mathlib.Tactic

/-! # Quarter-turn of the finite C.3 shell and local probes -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

private theorem adaptedMode_quarterTurn (L : ℝ) (n : ℤ × ℤ) :
    adaptedMode L (referenceDensityQuarterTurn n) = (-(adaptedMode L n).2, (adaptedMode L n).1) :=
  referenceDensityPhysicalModeMomentum_quarterTurn L n

private theorem adaptedMode_quarterTurn_norm (L : ℝ) (n : ℤ × ℤ) :
    planeNorm (adaptedMode L (referenceDensityQuarterTurn n)) =
      planeNorm (adaptedMode L n) := by
  rw [adaptedMode_quarterTurn]
  unfold planeNorm
  congr 1
  simp only [Prod.fst, Prod.snd, neg_sq, add_comm]

/-- The same quarter-turn permutes the finite native IR modes at
every period and radius. -/
theorem packet7C3QuarterTurn_mem_irModes {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (n : ℤ × ℤ) : referenceDensityQuarterTurn n ∈ irModes c L ↔ n ∈ irModes c L := by
  constructor
  · intro hn
    by_contra hn'
    have h := (Finset.mem_filter.mp hn).2
    rw [adaptedMode_quarterTurn_norm] at h
    exact h.not_ge (le_planeNorm_of_not_mem_irModes hc hL hn')
  · intro hn
    by_contra hn'
    have h := le_planeNorm_of_not_mem_irModes hc hL hn'
    rw [adaptedMode_quarterTurn_norm] at h
    exact (Finset.mem_filter.mp hn).2.not_ge h

private theorem nativeDispersion_quarterTurn (P : GMT20Parameters) (L : ℝ)
    (n : ℤ × ℤ) (w : ℤˣ) :
    P.dispersion w (P.modeMomentum L (referenceDensityQuarterTurn n)) =
      (Complex.I * ((w : ℤ) : ℂ)) * P.dispersion w (P.modeMomentum L n) := by
  rw [modeMomentum, modeMomentum, adaptedMode_quarterTurn, dispersion_chart, dispersion_chart]
  rcases Int.units_eq_one_or w with rfl | rfl
  all_goals
    simp only [Prod.fst, Prod.snd, Complex.ofReal_neg, Units.val_one, Units.val_neg,
      Int.cast_one, Int.cast_neg, mul_one]
    ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- Rotation multiplies the covariance by the inverse phase of the
chiral dispersion. This includes the absorbed cutoff and field ratio
on the actual finite-mode covariance. -/
theorem packet7C3ShellCovariance_quarterTurn
    (P : GMT20Parameters) {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (j : ℕ) (z : ℂ) {n : ℤ × ℤ} (hn : n ∈ irModes c L) (w : ℤˣ) :
    let hr := (packet7C3QuarterTurn_mem_irModes hc hL n).mpr hn
    P.shellCovariance c L j z (irEquiv c L (⟨referenceDensityQuarterTurn n, hr⟩, w)) =
      (Complex.I * ((w : ℤ) : ℂ))⁻¹ *
        P.shellCovariance c L j z (irEquiv c L (⟨n, hn⟩, w)) := by
  intro hr
  have hCut (k : ℕ) :
      P.irCutoff c k (adaptedMode L (referenceDensityQuarterTurn n)) =
        P.irCutoff c k (adaptedMode L n) := by
    simp only [irCutoff, adaptedMode_quarterTurn_norm]
  simp only [GMT20Parameters.shellCovariance, Equiv.symm_apply_apply,
    absorbedShell, irShell, hCut, nativeDispersion_quarterTurn, div_eq_mul_inv, mul_inv_rev]
  ring

/-- A quarter-turn identity at the four probe modes fixes the
remaining first slope from the second slope at finite period. -/
theorem packet7C3FiniteGrad_first_of_quarterTurn (c L : ℝ)
    (V : Alg (irDim c L)) (w : ℤˣ)
    (h : ∀ n ∈ ({(0,0),(-1,0),(0,-1),(-1,-1)} : Finset (ℤ × ℤ)),
      twoPointKernel c L V (referenceDensityQuarterTurn n) w =
        (Complex.I * ((w : ℤ) : ℂ)) * twoPointKernel c L V n w) :
    ((finiteLocalValues c L V).grad w).1 =
      -(Complex.I * ((w : ℤ) : ℂ)) * ((finiteLocalValues c L V).grad w).2 := by
  have h00 := h (0,0) (by simp)
  have h10 := h (-1,0) (by simp)
  have h01 := h (0,-1) (by simp)
  have h11 := h (-1,-1) (by simp)
  rw [show referenceDensityQuarterTurn (0,0) = (-1,0) by decide] at h00
  rw [show referenceDensityQuarterTurn (-1,0) = (-1,-1) by decide] at h10
  rw [show referenceDensityQuarterTurn (0,-1) = (0,0) by decide] at h01
  rw [show referenceDensityQuarterTurn (-1,-1) = (0,-1) by decide] at h11
  dsimp only [finiteLocalValues]
  linear_combination ((L : ℂ) / (4 * Real.pi)) * (h01 + h11 - h00 - h10)

end TiltedIsing.Impl.Reference
