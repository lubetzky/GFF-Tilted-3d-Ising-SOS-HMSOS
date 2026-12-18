-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneWickTerm
import Mathlib.Tactic

/-! # The derivative factors of a plane line as slot factors

Step (b4) of the plane readout, piece 1.  The routed spectrum of a differentiated plane line is the
undifferentiated spectrum times the derivative factors of its two ends.  The derivative factor of a
slot carrying the plane momentum `μ` is the product over its derivative directions `a` of the
exponent of the slot phase differentiated along the unit displacement `e_a`.  The black end carries
the momentum `p` and the white end `-p`, which reproduces the signed jet multipliers of the lattice
(black `+`, white `-`). -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- The unit displacements of the square chart. -/
abbrev planeUnit : Fin 2 → ℝ × ℝ := ![(1, 0), (0, 1)]

/-- The derivative factor of a slot carrying the plane momentum `μ` with derivative directions
`dl`. -/
@[expose] noncomputable def planeDerivFactor (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)
    (μ : ReferenceSamplingPlane) (dl : List (Fin 2)) : ℂ :=
  (dl.map fun a => planeLinePairing P hs μ (planeUnit a)).prod

/-- The derivative factor in terms of the adapted momentum `chartInv (referenceWickAngularMomentum μ)`. -/
theorem planeDerivFactor_eq (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)
    (μ : ReferenceSamplingPlane) (dl : List (Fin 2)) :
    planeDerivFactor P hs μ dl =
      (Complex.I * ((s⁻¹ * (planeSpectrumEquiv P μ).1 : ℝ) : ℂ)) ^ dl.count 0 *
        (Complex.I * ((s⁻¹ * (planeSpectrumEquiv P μ).2 : ℝ) : ℂ)) ^ dl.count 1 := by
  have h0 : planeLinePairing P hs μ (planeUnit 0) =
      Complex.I * ((s⁻¹ * (planeSpectrumEquiv P μ).1 : ℝ) : ℂ) := by
    rw [planeLinePairing_eq]
    simp [planeUnit, momentumPairing, mul_comm]
  have h1 : planeLinePairing P hs μ (planeUnit 1) =
      Complex.I * ((s⁻¹ * (planeSpectrumEquiv P μ).2 : ℝ) : ℂ) := by
    rw [planeLinePairing_eq]
    simp [planeUnit, momentumPairing, mul_comm]
  unfold planeDerivFactor
  induction dl with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    fin_cases a
    · simp only [Fin.zero_eta, h0, List.count_cons, beq_self_eq_true, ite_true]
      simp [pow_succ]
      ring
    · simp only [Fin.mk_one, h1, List.count_cons]
      simp [pow_succ]
      ring

/-- The routed spectrum of a differentiated plane line: the constant `√Δ/s`, the derivative factors
of the black end (momentum `p`) and of the white end (momentum `-p`), and the shell multiplier of
the colour at the adapted momentum. -/
theorem planeWickSpectrum_eq_deriv (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (w : Bool) (dl el : List (Fin 2)) (p : ReferenceSamplingPlane) :
    planeWickSpectrum D g j w dl el p =
      (((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) *
        (planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) p dl *
          planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (-p) el) *
        (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j (nativeStepRatio D g j)
          (if w then 1 else -1) (planeSpectrumEquiv (packet7C3Parameters D) p) := by
  rw [planeWickSpectrum_eq, planeDerivFactor_eq, planeDerivFactor_eq, map_neg]
  simp only [Prod.fst_neg, Prod.snd_neg]
  unfold infraredMomentumPower
  have e1 : dl.length = dl.count 0 + dl.count 1 := (list_count_fin_two dl).symm
  have e2 : el.length = el.count 0 + el.count 1 := (list_count_fin_two el).symm
  rw [e1, e2]
  generalize (planeSpectrumEquiv (packet7C3Parameters D) p).1 = a
  generalize (planeSpectrumEquiv (packet7C3Parameters D) p).2 = b
  generalize packet7InitialRadius D / 2 = s
  generalize dl.count 0 = x0
  generalize dl.count 1 = x1
  generalize el.count 0 = y0
  generalize el.count 1 = y1
  have hneg : ∀ (z : ℂ) (n : ℕ), (-z) ^ n = (-1) ^ n * z ^ n := fun z n => by
    rw [← neg_one_mul z, mul_pow]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv, mul_neg]
  rw [hneg, hneg]
  simp only [mul_pow, pow_add]
  ring

end TiltedIsing.Impl.Reference.Packet7R1
