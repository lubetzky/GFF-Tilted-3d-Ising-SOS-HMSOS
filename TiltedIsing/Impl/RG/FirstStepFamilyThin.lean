-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyBounds
public import TiltedIsing.Impl.RG.FirstNodeThin
import Mathlib.Tactic

/-! # Uniform thin-node costs for a cutoff class

Step 3 of the proof of Proposition 5.12 [`st:first-node`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. The single explicit constant is
chosen from numerical class data before the family member.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The unchanged black external field has the ordinary convolution cost. -/
noncomputable def firstStepFamilyOrdinaryBlackCost {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) (c : ℝ) : ℝ :=
  c*firstIntegrationExternalWeightedL1 C.externalExponent (D.externalKernel member)/Real.sqrt C.scale

/-- Actual completed ordinary-node envelope. -/
noncomputable def firstStepFamilyThinEnvelope {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) {n : ℕ} (c : ℝ) (coefficient : ℂ)
    (x y : Fin n → ℤ × ℤ) (W : (ℤ × ℤ) → CorrectGramSpace)
    (B : CorrectGramBlackForm → CorrectGramSpace) : ℝ :=
  ‖coefficient‖ * firstNodeCompletedEnvelope
    (fun _ => firstStepFamilyWhiteCost D member c) (fun i => ‖W (y i)‖)
    (fun _ => firstStepFamilyOrdinaryBlackCost D member c) (fun i => ‖B (.ordinary (x i))‖)

/-- Explicit member-independent cost of an ordinary node. -/
noncomputable def firstStepFamilyThinConstant (C : FirstStepFamilyConstants) (c u : ℝ) : ℝ :=
  1+Real.sqrt (1+u^2)+c*C.externalMass*Real.sqrt C.scale+
    (3*C.ordinaryMass)/u+c*C.externalMass/Real.sqrt C.scale

/-- Actual thin-node cost, with the coefficient estimate kept as a
separate helper premise until the admissible input is inserted. -/
theorem firstStepFamilyThinEnvelope_le_of_coefficient
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (c : ℝ) (hc : 0 ≤ c) (u : ℝ) (hu : 0 < u) (member : ι)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member
      (3*C.ordinaryMass) u W B)
    (n : ℕ) (coefficient : ℂ) (x y : Fin n → ℤ × ℤ) (q : ℝ) (hq : 0 ≤ q)
    (hcoeff : ‖coefficient‖ ≤ q^(2*n)) :
    firstStepFamilyThinEnvelope D member c coefficient x y W B ≤
      (firstStepFamilyThinConstant C c u*q)^(2*n) := by
  have hCe := C.externalMass_pos
  have hCg := C.ordinaryMass_pos
  have hscale := C.scale_pos
  let K := firstStepFamilyThinConstant C c u
  have hWcost : firstStepFamilyWhiteCost D member c ≤ c*C.externalMass*Real.sqrt C.scale :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (D.external_mass member) hc)
      (Real.sqrt_nonneg C.scale)
  have hBcost : firstStepFamilyOrdinaryBlackCost D member c ≤ c*C.externalMass/Real.sqrt C.scale :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (D.external_mass member) hc)
      (Real.sqrt_nonneg C.scale)
  have hK : 1 ≤ K := by
    dsimp [K,firstStepFamilyThinConstant]
    have h₁ : 0 ≤ c*C.externalMass*Real.sqrt C.scale := by positivity
    have h₂ : 0 ≤ c*C.externalMass/Real.sqrt C.scale := by positivity
    have h₃ : 0 ≤ (3*C.ordinaryMass)/u := by positivity
    linarith [Real.sqrt_nonneg (1+u^2)]
  apply firstNode_thin_completed_le_of_costs _ _ _ _ K q _ hK hq
  · intro i
    have h := hgram.2.1 (y i)
    have h₁ : 0 ≤ (3*C.ordinaryMass)/u := by positivity
    have h₂ : 0 ≤ c*C.externalMass/Real.sqrt C.scale := by positivity
    dsimp [K,firstStepFamilyThinConstant]
    linarith
  · intro i
    have h := hgram.2.2 (.ordinary (x i))
    change ‖B (.ordinary (x i))‖ ≤ (3*C.ordinaryMass)/u at h
    have h₁ : 0 ≤ c*C.externalMass*Real.sqrt C.scale := by positivity
    have h₂ := Real.sqrt_nonneg (1+u^2)
    dsimp [K,firstStepFamilyThinConstant]
    linarith
  · exact hcoeff

/-- The same thin cost applies to every admissible split certificate, so
it can be used with the single certificate in the fat-family estimate. -/
theorem firstStepFamilyThinEnvelope_of_admissible
    {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ)
    (c : ℝ) (hc : 0 ≤ c) (u : ℝ) (hu : 0 < u) (member : ι)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member
      (3*C.ordinaryMass) u W B)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (twist : Fin 3 → ℂ) (htwist : ∀ r, ‖twist r‖ = 1) (P : RGPlanarPattern)
    (x y : Fin (rgPlanarPatternSize P) → ℤ × ℤ) :
    firstStepFamilyThinEnvelope D member c
      (((Q.planarThinPart P : ℝ) : ℂ)*
        ∏ e ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient D.weights twist e) x y W B ≤
      (firstStepFamilyThinConstant C c u*rgFermionThinRate F β)^(2*rgPlanarPatternSize P) := by
  obtain ⟨R,hR⟩ := rgPlanarLabelledCoefficient_bounds F β hβ ξ hξ
  have heq : Q.planarThinPart P = R.planarThinPart P := by
    rw [Q.planar_thin_part_definition, R.planar_thin_part_definition]
  apply firstStepFamilyThinEnvelope_le_of_coefficient D c hc u hu member W B hgram
  · unfold rgFermionThinRate
    positivity
  · rw [heq]
    simpa only [rgPlanarPatternSupportFinset_card] using (hR D.weights twist htwist P).1

end TiltedIsing.Impl.RG

/-!
## HELPER Statement — `firstStepFamilyThinEnvelope_le_of_coefficient`

Verbatim Lean statement:

```lean
theorem firstStepFamilyThinEnvelope_le_of_coefficient
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (c : ℝ) (hc : 0 ≤ c) (u : ℝ) (hu : 0 < u) (member : ι)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hgram : FirstStepFamilyGramRepresentation D.covariance D.weights member
      (3*C.ordinaryMass) u W B)
    (n : ℕ) (coefficient : ℂ) (x y : Fin n → ℤ × ℤ) (q : ℝ) (hq : 0 ≤ q)
    (hcoeff : ‖coefficient‖ ≤ q^(2*n)) :
    firstStepFamilyThinEnvelope D member c coefficient x y W B ≤
      (firstStepFamilyThinConstant C c u*q)^(2*n)
```

* This is an internal family helper, not `#moving-cutoff-first-step`.
* the proof of Lemma 5.27 [`lem:moving-first-integration`]: cutoff-dependent covariance, external-leg, and common-envelope data
  are represented by the numerical class records and their actual kernels.
* Family members (`member`) occur after the numerical constants. Gram vectors may
  vary with the member; numerical bounds do not.
* No literature input is introduced by this helper.
* The coefficient / geometric inequalities are helper premises, to be discharged
  when the canonical input is inserted; they are not added to a source statement.
-/
