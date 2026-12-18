-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardNormalizedWeightDerivative
import all TiltedIsing.Impl.RG.WardUVNormalizedTransport
import all TiltedIsing.Impl.Reference.C3WardLabelledLog
import all TiltedIsing.Impl.Reference.SelectedCenteredResponse

/-! # Source derivatives of a prepared shell weight -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Reference.Packet7R1

attribute [local instance] responseFinite responseRing responseAlgebra responseAddGroup
  responseContinuousSMul

private theorem expTrunc_hasDerivAt_of_commute {m : ℕ}
    {U : ℂ → Alg m} {A : Alg m} (hU : HasDerivAt U A 0)
    (hOrd : scalarPart (U 0) = 0) (hA : scalarPart A = 0)
    (hComm : Commute (U 0) A) :
    HasDerivAt (fun t => expTrunc (U t)) (expTrunc (U 0) * A) 0 := by
  have hExp : DifferentiableAt ℂ (expTrunc (m := m)) (U 0) := by
    unfold expTrunc
    apply DifferentiableAt.fun_sum
    intro k _
    have hp : DifferentiableAt ℂ (fun x : Alg m => x ^ k) (U 0) :=
      differentiableAt_id.fun_pow k
    simp only [Algebra.smul_def]
    exact DifferentiableAt.fun_mul (differentiableAt_const _) hp
  have hLin : HasDerivAt (fun t : ℂ => U 0 + t • A) A 0 := by
    have h := ((1 : ℂ →L[ℂ] ℂ).smulRight A).hasFDerivAt (x := 0)
    have h' : HasDerivAt (fun t : ℂ => t • A) A 0 := by
      have hd := h.hasDerivAt
      change HasDerivAt (fun t : ℂ => t • A) ((1 : ℂ) • A) 0 at hd
      simpa only [one_smul] using hd
    exact h'.const_add (U 0)
  have hAt := hExp.hasFDerivAt.comp_hasDerivAt 0 hU
  have hAtLin := hExp.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLin (by simp)
  have hEval : HasDerivAt (fun t : ℂ => expTrunc (U 0 + t • A)) (expTrunc (U 0) * A) 0 := by
    apply ward_hasDerivAt_of_readouts
    intro E
    have h := readout_expTrunc_smul_hasDerivAt
      (E.comp (LinearMap.mulLeft ℂ (expTrunc (U 0)))) A hA
    apply h.congr_of_eventuallyEq
    exact Eventually.of_forall fun t => by
      change E (expTrunc (U 0 + t • A)) = _
      rw [expTrunc_add_of_commute (hComm.smul_right t) hOrd
        (by rw [map_smul, hA, smul_zero])]
      rfl
  exact hAt.congr_deriv (hAtLin.unique hEval)

/-- The singleton and mixed derivatives of the unnormalized Wick weight
are the three marked integrals of the prepared action. The mixed
insertion includes the propagated mixed mark and the product of the
two singleton marks. -/
theorem packet8WardShellWeight_derivatives_of_preparedJets {m : ℕ}
    (C : Fin m → ℂ) (U : ℂ → ℂ → Alg m) (A : ℂ → Alg m) (B M : Alg m)
    (hLeft : ∀ᶠ t : ℂ in 𝓝 0, HasDerivAt (fun s => U s t) (A t) 0 ∧
      scalarPart (U 0 t) = 0 ∧ scalarPart (A t) = 0 ∧ Commute (U 0 t) (A t))
    (hRight : HasDerivAt (U 0) B 0) (hB : scalarPart B = 0)
    (hCommB : Commute (U 0 0) B) (hMixed : HasDerivAt A M 0)
    (hAB : Commute (A 0) B) :
    let Y (s t : ℂ) := partialWick C (expTrunc (substitute (U s t)))
    let W := packet7C3IntegrateMarks C (U 0 0) (A 0, B, M)
    HasDerivAt (fun s => Y s 0) W.left 0 ∧ HasDerivAt (Y 0) W.right 0 ∧
      HasDerivAt (fun t => deriv (fun s => Y s t) 0) W.mixed 0 := by
  intro Y W
  let Q := (partialWick C).toContinuousLinearMap
  let S := (substitute (m := m)).toLinearMap.toContinuousLinearMap
  have hExp {f : ℂ → Alg m} {X : Alg m} (hf : HasDerivAt f X 0)
      (h₀ : scalarPart (f 0) = 0) (hX : scalarPart X = 0) (hC : Commute (f 0) X) :
      HasDerivAt (fun s => expTrunc (substitute (f s)))
        (expTrunc (substitute (f 0)) * substitute X) 0 :=
    expTrunc_hasDerivAt_of_commute (S.hasFDerivAt.comp_hasDerivAt 0 hf)
      ((scalarPart_substitute _).trans h₀) ((scalarPart_substitute _).trans hX)
      (hC.map substitute)
  obtain ⟨hL, h₀, hA, hCA⟩ := hLeft.self_of_nhds
  have hR := hExp hRight h₀ hB hCommB
  refine ⟨Q.hasFDerivAt.comp_hasDerivAt 0 (hExp hL h₀ hA hCA),
    Q.hasFDerivAt.comp_hasDerivAt 0 hR, ?_⟩
  have hNear : (fun t => deriv (fun s => Y s t) 0) =ᶠ[𝓝 0]
      fun t => Q (expTrunc (substitute (U 0 t)) * substitute (A t)) :=
    hLeft.mono fun t ⟨hL, hOrd, hA, hCA⟩ =>
      (Q.hasFDerivAt.comp_hasDerivAt 0 (hExp hL hOrd hA hCA)).deriv
  have hProd := hR.mul (S.hasFDerivAt.comp_hasDerivAt 0 hMixed)
  refine (Q.hasFDerivAt.comp_hasDerivAt 0 hProd).congr_of_eventuallyEq hNear
    |>.congr_deriv ?_
  change partialWick C
    (expTrunc (substitute (U 0 0)) * substitute B * substitute (A 0) +
      expTrunc (substitute (U 0 0)) * substitute M) = W.mixed
  rw [mul_assoc, (hAB.map substitute).eq.symm, ← mul_add, add_comm]
  rfl

end TiltedIsing.Impl.RG.Weak51
