-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyBounds
public import TiltedIsing.Impl.RG.FirstParameters
import Mathlib.Tactic

/-! # Numerical choices before the cutoff family

Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. The cutoff scale is fixed in the
class data; this helper exposes the exact remaining small-scale inequality.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

/-- At an already chosen scale, the external-leg cost has to be small
compared with the bare pressure. All subsequent numerical choices depend
only on `P`, the numerical class constants, and the degree weight. -/
theorem firstStepFamily_parameters_of_smallScale (C : FirstStepFamilyConstants)
    (P c : ℝ) (hP : 0 < P)
    (hsmall : firstStepFamilyExternalCostConstant C c * Real.sqrt C.scale ≤ P/32) :
    ∃ u η₀ ε₀ : ℝ, 0 < u ∧ 0 < η₀ ∧ 0 < ε₀ ∧
      ∀ η ε : ℝ, 0 ≤ η → η ≤ η₀ → ε ≤ ε₀ →
        firstNodeExponent P η ε u (firstStepFamilyExternalCostConstant C c) C.scale
          (1+(3*C.ordinaryMass)/u+
            firstStepFamilyExternalCostConstant C c/Real.sqrt C.scale) ≤ -P/4 := by
  let u := Real.sqrt (P/16)
  have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
  let A := 1+(3*C.ordinaryMass)/u+
    firstStepFamilyExternalCostConstant C c/Real.sqrt C.scale
  let B := 1+|Real.log A|
  have hB : 0 < B := by dsimp [B]; positivity
  let η₀ := P/(16*B)
  have hη₀ : 0 < η₀ := by dsimp [η₀]; positivity
  refine ⟨u,η₀,P/16,hu,hη₀,by positivity,?_⟩
  intro η ε hη hη₁ hε
  have hlog : 1/2+Real.log A ≤ B := by
    dsimp [B]
    linarith [le_abs_self (Real.log A)]
  have hηB : η*(1/2+Real.log A) ≤ P/16 := by
    calc
      _ ≤ η*B := mul_le_mul_of_nonneg_left hlog hη
      _ ≤ η₀*B := mul_le_mul_of_nonneg_right hη₁ hB.le
      _ = P/16 := by dsimp [η₀]; field_simp
  have hu₂ : u^2 = P/16 := Real.sq_sqrt (by positivity)
  change -(P-η)/2+ε+(u^2/2+firstStepFamilyExternalCostConstant C c*Real.sqrt C.scale)+
    η*Real.log A ≤ -P/4
  nlinarith

end TiltedIsing.Impl.RG

/-!
## HELPER Statement — `firstStepFamily_parameters_of_smallScale`

Verbatim Lean statement:

```lean
theorem firstStepFamily_parameters_of_smallScale (C : FirstStepFamilyConstants)
    (P c : ℝ) (hP : 0 < P)
    (hsmall : firstStepFamilyExternalCostConstant C c * Real.sqrt C.scale ≤ P/32) :
    ∃ u η₀ ε₀ : ℝ, 0 < u ∧ 0 < η₀ ∧ 0 < ε₀ ∧
      ∀ η ε : ℝ, 0 ≤ η → η ≤ η₀ → ε ≤ ε₀ →
        firstNodeExponent P η ε u (firstStepFamilyExternalCostConstant C c) C.scale
          (1+(3*C.ordinaryMass)/u+
            firstStepFamilyExternalCostConstant C c/Real.sqrt C.scale) ≤ -P/4
```

* This is an internal family helper, not `#moving-cutoff-first-step`.
* the proof of Lemma 5.27 [`lem:moving-first-integration`]: cutoff-dependent covariance, external-leg, and common-envelope data
  are represented by the numerical class records and their actual kernels.
* Family members (`member`) occur after the numerical constants. Gram vectors may
  vary with the member; numerical bounds do not.
* No literature input is introduced by this helper.
* `hsmall` is the explicit undischarged numerical scale condition. The distinct
  conditional name does not count as delivery of a source node.
-/
