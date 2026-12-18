-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplingTransport
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorIntegral
import Mathlib.Tactic

/-!
# Signed grid form of a Taylor field remainder

The first and affine remainders re-expand on the finite grid with their
directional momentum factors on the field labels. The coefficient rows
carry the smooth probe multiplier and the integrals along the displacement.
This is the atomic localization identity for the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TwoBlock

variable (c0 : ℝ)

/-- The momentum factor of a directional derivative, with the field's sign. -/
noncomputable def directionalProbe (plus : Bool) (d q : ℝ × ℝ) : ℂ :=
  Complex.I * (momentumPairing q (if plus then d else -d) : ℂ)

/-- The smooth cutoff times the first Taylor interpolation phase average. -/
noncomputable def firstTaylorProbeMultiplier (L : ℝ) (plus : Bool)
    (m : ℝ × ℝ → ℂ) (x d : ℝ × ℝ) (n : ℤ × ℤ) : ℂ :=
  let q := adaptedMode L n
  m q * signedProbePhase plus q x *
    (∫ t : ℝ in 0..1, Complex.exp (directionalProbe plus d q * (t : ℂ)))

/-- The smooth cutoff times the affine Taylor interpolation phase average. -/
noncomputable def secondTaylorProbeMultiplier (L : ℝ) (plus : Bool)
    (m : ℝ × ℝ → ℂ) (x d : ℝ × ℝ) (n : ℤ × ℤ) : ℂ :=
  let q := adaptedMode L n
  m q * signedProbePhase plus q x *
    (∫ t : ℝ in 0..1, (1 - (t : ℂ)) * Complex.exp (directionalProbe plus d q * (t : ℂ)))

/-- The first Taylor difference of one translated field is a signed sum of
grid fields with one directional derivative. -/
theorem firstTaylorProbe_eq_gridSum (L : ℝ) (N : ℕ) (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (plus : Bool) (w : ℤˣ) (m : ℝ × ℝ → ℂ) (x d : ℝ × ℝ) :
    (∑ n ∈ irModes c0 L,
      let q := adaptedMode L n
      ((((L : ℂ) ^ 2)⁻¹ * m q * signedProbePhase plus q x *
         (Complex.exp (directionalProbe plus d q) - 1))) • phiMode c0 L plus n w) =
      ∑ j : Fin N × Fin N,
        fourierProbeRow c0 L N plus (firstTaylorProbeMultiplier L plus m x d) j •
          modeWeightedPositionField c0 L N plus w
            (fun n => directionalProbe plus d (adaptedMode L n)) j := by
  rw [sum_fourierProbeRow_smul_weightedField c0 L N hN hgrid]
  refine Finset.sum_congr rfl fun n _ => ?_
  apply congrArg (fun c : ℂ => c • phiMode c0 L plus n w)
  dsimp only [firstTaylorProbeMultiplier]
  rw [exp_sub_one_eq_mul_integral]
  ring

/-- The affine Taylor difference of one translated field is a signed sum of
grid fields with two explicit directional derivatives. -/
theorem secondTaylorProbe_eq_gridSum (L : ℝ) (N : ℕ) (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (plus : Bool) (w : ℤˣ) (m : ℝ × ℝ → ℂ) (x d : ℝ × ℝ) :
    (∑ n ∈ irModes c0 L,
      let q := adaptedMode L n
      ((((L : ℂ) ^ 2)⁻¹ * m q * signedProbePhase plus q x *
         (Complex.exp (directionalProbe plus d q) - 1 - directionalProbe plus d q))) •
        phiMode c0 L plus n w) =
      ∑ j : Fin N × Fin N,
        fourierProbeRow c0 L N plus (secondTaylorProbeMultiplier L plus m x d) j •
          modeWeightedPositionField c0 L N plus w
            (fun n => directionalProbe plus d (adaptedMode L n) ^ 2) j := by
  rw [sum_fourierProbeRow_smul_weightedField c0 L N hN hgrid]
  refine Finset.sum_congr rfl fun n _ => ?_
  apply congrArg (fun c : ℂ => c • phiMode c0 L plus n w)
  dsimp only [secondTaylorProbeMultiplier]
  rw [exp_sub_affine_eq_mul_integral]
  ring

end TiltedIsing.Impl.Reference.GMT20Parameters
