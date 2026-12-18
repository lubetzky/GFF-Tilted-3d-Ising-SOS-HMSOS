-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AbsorbedDensity
public import TiltedIsing.Impl.Reference.SelectedCenteredResponse
import all TiltedIsing.Impl.Reference.SelectedCenteredResponse
import all TiltedIsing.Impl.Reference.ReceivingInteraction
import Mathlib.Tactic

/-! # Mixed derivative of the finite normalized Ward weight -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TwoBlock GMT20Parameters

open TiltedIsing.Impl.RG

noncomputable local instance wardDerivativeFinite (m : ℕ) : FiniteDimensional ℂ (Alg m) :=
  Module.Finite.of_basis (basis m)

attribute [local instance] responseFinite responseRing responseAlgebra responseAddGroup
  responseContinuousSMul

private theorem commute_inverseWeight {m : ℕ} {Z A : Alg m} (h : Commute Z A) :
    Commute (inverseWeight Z) A := by
  unfold inverseWeight
  apply Commute.smul_left
  exact Commute.sum_left _ _ _ fun k _ =>
    ((Commute.one_left _).sub_left (h.smul_left _)).pow_left k

/-- The three marked coefficients of the normalized logarithm are the
two singleton derivatives and the mixed derivative of the same weight.
The scalar projection is removed after differentiating the logarithm. -/
theorem normalizedWickLog_derivatives_of_twoLabels {m : ℕ}
    (Z : ℂ → ℂ → Alg m) (A : ℂ → Alg m) (B M : Alg m)
    (hLeft : ∀ t, HasDerivAt (fun s => Z s t) (A t) 0)
    (hRight : HasDerivAt (Z 0) B 0) (hMixed : HasDerivAt A M 0)
    (hComm : ∀ t, Commute (Z 0 t) (A t))
    (hCommRight : Commute (Z 0 0) B)
    (hAB : Commute (A 0) B) (hVac : scalarPart (Z 0 0) ≠ 0) :
    let W : Packet7C3MarkedWeight m := ⟨Z 0 0, A 0, B, M⟩
    HasDerivAt (fun s => logNormalized (Z s 0)) W.normalizedMarks.1 0 ∧
      HasDerivAt (fun t => logNormalized (Z 0 t)) W.normalizedMarks.2.1 0 ∧
      HasDerivAt (fun t => deriv (fun s => logNormalized (Z s t)) 0)
        W.normalizedMarks.2.2 0 := by
  intro W
  refine ⟨hasDerivAt_normalizedWickLog (hLeft 0) hVac (hComm 0),
    hasDerivAt_normalizedWickLog hRight hVac hCommRight, ?_⟩
  let I (t : ℂ) := inverseWeight (Z 0 t)
  let Q : Alg m →L[ℂ] Alg m :=
    (LinearMap.id - (Algebra.linearMap ℂ (Alg m)).comp (scalarPart (m := m))).toContinuousLinearMap
  have hNear : ∀ᶠ t in 𝓝 (0 : ℂ), scalarPart (Z 0 t) ≠ 0 :=
    ((scalarPart (m := m)).toContinuousLinearMap.continuous.continuousAt.comp hRight.continuousAt).eventually_ne hVac
  have hinvDiff : DifferentiableAt ℂ I 0 := by
    let s (t : ℂ) := (scalarPart (Z 0 t))⁻¹
    have hs : DifferentiableAt ℂ s 0 :=
      (((scalarPart (m := m)).toContinuousLinearMap.differentiableAt.comp 0
        hRight.differentiableAt).inv hVac)
    have hs' : DifferentiableAt ℂ (fun t => algebraMap ℂ (Alg m) (s t)) 0 :=
      (Algebra.linearMap ℂ (Alg m)).toContinuousLinearMap.differentiableAt.comp 0 hs
    have hTerm : DifferentiableAt ℂ
        (fun t => (1 : Alg m) - algebraMap ℂ (Alg m) (s t) * Z 0 t) 0 :=
      (differentiableAt_const (c := (1 : Alg m))).sub (hs'.fun_mul hRight.differentiableAt)
    change DifferentiableAt ℂ (fun t => s t • ∑ k ∈ Finset.range (4*m+1),
      (1 - s t • Z 0 t) ^ k) 0
    simp only [Algebra.smul_def]
    exact hs'.fun_mul (DifferentiableAt.fun_sum fun k _ => hTerm.fun_pow k)
  have hprod : HasDerivAt (fun t => I t * Z 0 t) (deriv I 0 * Z 0 0 + I 0 * B) 0 :=
    hinvDiff.hasDerivAt.mul hRight
  have hzero : deriv I 0 * Z 0 0 + I 0 * B = 0 :=
    hprod.unique ((hasDerivAt_const (x := (0 : ℂ)) (1 : Alg m)).congr_of_eventuallyEq
      (hNear.mono fun _ h => inverseWeight_mul h))
  have hrightInv : Z 0 0 * I 0 = 1 := (commute_inverseWeight (Commute.refl (Z 0 0))).eq ▸ inverseWeight_mul hVac
  have hinv : deriv I 0 = -(I 0 * B * I 0) := by
    have h := congrArg (· * I 0) hzero
    rw [add_mul, mul_assoc (deriv I 0), hrightInv, mul_one, zero_mul] at h
    exact eq_neg_of_add_eq_zero_left h
  have hmark (t : ℂ) :
      gmt20NativeLogInsertion (Z 0 t) (A t) = Q (I t * A t) := rfl
  have htarget : W.normalizedMarks.2.2 = Q (I 0 * M - I 0 * B * I 0 * A 0) := by
    change Q (I 0 * M - (I 0 * A 0) * (I 0 * B)) = _
    have hI : Commute (I 0) (A 0) := commute_inverseWeight (hComm 0)
    have hIB : Commute (I 0) B := commute_inverseWeight hCommRight
    have hProd : Commute (I 0 * A 0) (I 0 * B) :=
      ((Commute.refl (I 0)).mul_right hIB).mul_left (hI.symm.mul_right hAB)
    rw [hProd.eq, mul_assoc (I 0 * B)]
  have hcalc : HasDerivAt (fun t => Q (I t * A t))
      (Q (deriv I 0 * A 0 + I 0 * M)) 0 :=
    Q.hasFDerivAt.comp_hasDerivAt 0 (hinvDiff.hasDerivAt.mul hMixed)
  rw [hinv, neg_mul, ← sub_eq_neg_add, ← htarget] at hcalc
  refine hcalc.congr_of_eventuallyEq (hNear.mono fun t ht => ?_)
  exact (hasDerivAt_normalizedWickLog (hLeft t) ht (hComm t)).deriv.trans (hmark t)

end TiltedIsing.Impl.Reference.Packet7R1
