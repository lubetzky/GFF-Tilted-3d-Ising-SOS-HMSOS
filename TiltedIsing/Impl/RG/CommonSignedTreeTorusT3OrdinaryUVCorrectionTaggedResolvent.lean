-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedCofactors
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! # Actual Taylor coefficients of the tagged UV reciprocals -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped Matrix.Norms.Operator

/-- Any fixed linear readout of a finite signed reciprocal has its
actual Taylor coefficients given by the corresponding matrix powers.
For (z=0) the denominator is the identity, so the proof needs no
global smallness premise. -/
theorem physicalT3_taggedReciprocal_iteratedDeriv
    {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (N : Matrix (Fin m) (Fin m) ℂ) (read : Matrix (Fin m) (Fin m) ℂ →L[ℂ] E) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ => read ((1 - z • N)⁻¹)) 0 =
      (k.factorial : ℂ) • read (N ^ k) := by
  have h := read.comp_hasFPowerSeriesOnBall (spectrum.hasFPowerSeriesOnBall_inverse_one_sub_smul ℂ N)
  have hc := h.factorial_smul (1 : ℂ) k
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hc
  change k.factorial • read
      (ContinuousMultilinearMap.mkPiRing ℂ (Fin k) (N ^ k) (fun _ => 1)) =
    iteratedDeriv k (fun z : ℂ => read (Ring.inverse (1 - z • N))) 0 at hc
  simp only [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const_one, one_smul] at hc
  rw [← Nat.cast_smul_eq_nsmul ℂ] at hc
  simpa only [Matrix.nonsing_inv_eq_ringInverse] using hc.symm

/-- The lifted covariance correction in the finite absorbed section
has the indicated Taylor coefficient at every compensator order.
The same primitive slot and white partner are used at every order. -/
theorem physicalT3_liftedCorrection_iteratedDeriv
    {q m : ℕ} (C J : Matrix (Fin m) (Fin m) ℂ) (B W : Matrix (Fin q) (Fin m) ℂ)
    (k : ℕ) :
    iteratedDeriv k (fun z : ℂ => B * C * (1 + (z • J).transpose * C)⁻¹ * W.transpose) 0 =
      (k.factorial : ℂ) • physicalT3LiftedCorrectionOrder C J B W k := by
  let read := ((mulRightLinearMap (Fin q) ℂ W.transpose).comp
    (mulLeftLinearMap (Fin m) ℂ (B * C))).toContinuousLinearMap
  have h := physicalT3_taggedReciprocal_iteratedDeriv (-(J.transpose * C)) read k
  change iteratedDeriv k (fun z : ℂ =>
      B * C * (1 - z • (-(J.transpose * C)))⁻¹ * W.transpose) 0 =
    (k.factorial : ℂ) • physicalT3LiftedCorrectionOrder C J B W k at h
  simpa only [smul_neg, sub_neg_eq_add, Matrix.transpose_smul, Matrix.smul_mul] using h

end TiltedIsing.Impl.RG.Packet3

