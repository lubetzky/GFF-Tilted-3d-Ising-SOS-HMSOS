-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusTraceMultidegree
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientSourceOperations
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientRestore
import Mathlib.Tactic

/-! # Pinning of the coupling derivative and its labeled trace -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- A restored derivative identity descends to the pinned coefficient
identity with the exact source-color multiplicities. The non-trace
term must descend by the same common Haar factor. -/
theorem referenceUV_torusCoefficient_couplingDerivative_of_restored
    {f q : ℕ} (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (R S : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hS : referenceUV_wrappedCoefficientReanchor L j R = (L : ℂ)^2 • S)
    (he :
      (↑(r+1) : ℂ) • referenceUV_torusRestoredCoefficient (r := r+1) L hL v χ α M h n j =
        referenceUV_restoredLabeledSourceTrace L v (referenceUV_torusRestoredCoefficient (r := r)
          L hL v (Fin.addCases χ (fun i : Fin 2 => decide (i = 0))) α M h n
            (referenceUV_keepSourcePair j)) + R) :
    let a := q.choose (Finset.univ.filter fun i => χ i = true).card
    ((a : ℂ) * (↑(r+1) : ℂ)) • referenceUV_torusCoefficient (r := r+1) L hL v χ α M h n j =
      referenceUV_torusCoefficientTrace (r := r) L hL v χ α M h n j + (a : ℂ) • S := by
  intro a
  let χ' : Fin (q+2) → Bool := fun i => Fin.addCases χ (fun i : Fin 2 => decide (i = 0)) i
  let b := (q+2).choose (Finset.univ.filter fun i => χ' i = true).card
  let W := referenceUV_torusRestoredCoefficient (r := r) L hL v χ' α M h n (referenceUV_keepSourcePair j)
  let B := referenceUV_torusRestoredCoefficient (r := r+1) L hL v χ α M h n j
  let wrap := referenceUV_wrappedCoefficientReanchor L j
  have : IsFiniteMeasure W.variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv χ' α M h n _
  have ht := referenceUV_torusCoefficientTrace_eq_pinnedRestoredTrace
    (r := r) L hL v hv χ α M h n j j
  change referenceUV_torusCoefficientTrace (r := r) L hL v χ α M h n j =
    ((L : ℂ)^2)⁻¹ • wrap (referenceUV_torusSourcePairTrace L v χ j ((b : ℂ) • W)) at ht
  have hp := referenceUV_restoredLabeledSourceTrace_wrap_multidegree L v hv χ j W
  change (a : ℂ) • wrap (referenceUV_restoredLabeledSourceTrace L v W) =
    wrap (referenceUV_torusSourcePairTrace L v χ j ((b : ℂ) • W)) at hp
  have hb : wrap B = (L : ℂ)^2 • referenceUV_torusCoefficient (r := r+1) L hL v χ α M h n j :=
    referenceUV_torusRestoredCoefficient_wrapped_eq_pinned L hL v hv χ α M h n j j
  have hne : (L : ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hL.ne')
  change (↑(r+1) : ℂ) • B = referenceUV_restoredLabeledSourceTrace L v W + R at he
  have H := congrArg (fun ν => (a : ℂ) • wrap ν) he
  change (a : ℂ) • referenceUV_wrappedCoefficientReanchor L j ((↑(r+1) : ℂ) • B) = _ at H
  rw [referenceUV_wrappedCoefficientReanchor_smul, map_add, smul_add, hp, hb, hS] at H
  have H' := congrArg (((L : ℂ)^2)⁻¹ • ·) H
  have hmul : ((L : ℂ)^2)⁻¹ * ((a : ℂ) * ((↑(r+1) : ℂ) * (L : ℂ)^2)) =
      (a : ℂ) * (↑(r+1) : ℂ) := by
    calc
      _ = (((L : ℂ)^2)⁻¹ * (L : ℂ)^2) * ((a : ℂ) * (↑(r+1) : ℂ)) := by ac_rfl
      _ = _ := by rw [inv_mul_cancel₀ hne, one_mul]
  have hmul' : ((L : ℂ)^2)⁻¹ * ((a : ℂ) * (L : ℂ)^2) = (a : ℂ) := by
    rw [mul_comm (a : ℂ), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  simpa only [smul_add, ← smul_assoc, smul_eq_mul, hmul, hmul', ← ht] using H'

end TiltedIsing.Impl.RG
