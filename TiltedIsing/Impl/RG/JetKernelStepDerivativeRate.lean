-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelJointCarry
public import TiltedIsing.Impl.RG.JetKernelLocalDirectionDerivative
import Mathlib.Tactic

/-! # Sharp one-step irrelevant derivative
 The carry pays its constant-one
factor; only the contracted terms pay cR. The two numerical reserves
in the prescribed constant record absorb their differentiated series.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The record's two reserves imply the literal derivative contraction rate. -/
theorem jetFlowConstants_derivative_rate_le (C : JetFlowConstants) (N : ℝ)
    (hN : N ≤ (C.CLoc + 3 * C.cS + C.C₁ * C.CLoc ^ 2 * C.ε₀) * C.ε₀) :
    (2 : ℝ) ^ (-(15 / 16 : ℝ)) +
      C.cR * (jetKernelSelfConstant C.cΓ C.ρ + 4 * (C.c₁ / C.cΓ) * N) ≤ jetFlowDecay := by
  have hcR : 0 < C.cR := by
    unfold JetFlowConstants.cR
    have := C.cS_pos
    have := C.mom₁_pos
    have := C.mom₂_pos
    positivity
  have hs := C.self_reserve
  have hn := C.nonlinear_reserve
  change 4 * C.cR * jetKernelOneStepSelfConstant * (Real.sqrt C.cΓ / C.ρ) ^ 2 ≤
    (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 at hs
  change 8 * C.cR * (C.c₁ / C.cΓ) *
    (C.CLoc + 3 * C.cS + C.C₁ * C.CLoc ^ 2 * C.ε₀) * C.ε₀ ≤
      (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 at hn
  have hmult := mul_le_mul_of_nonneg_left hN
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hcR.le)
      (div_pos C.c₁_pos C.cΓ_pos).le)
  have hgap := jetSharp_rate_gap
  change (2 : ℝ) ^ (-(15 / 16 : ℝ)) < jetFlowDecay at hgap
  unfold jetKernelSelfConstant
  nlinarith

/-- Fixed normalization carry between the full two scale charts. -/
@[expose] noncomputable def jetKernelFixedCarryLinear
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
    (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) :
    JetKernelTreeFiniteSpace p Q →ₗ[ℂ]
      JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q) where
  toFun K := ⟨K.val.normalize ζ, K.property.1.normalize ζ,
    (K.property.1.carry_bound ζ hζ Q.κ Q.ρ Q.s hκ Q.rho_pos.le Q.scale_pos).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top K.property.2)⟩
  map_add' K L := by
    apply Subtype.ext; apply JetKernel.ext_value; funext n a x
    change _ * (_ + _) = _ * _ + _ * _
    ring
  map_smul' c K := by
    apply Subtype.ext; apply JetKernel.ext_value; funext n a x
    change _ * (c * _) = c * (_ * _)
    ring

/-- The fixed carry has its sharp norm bound without cR. -/
theorem jetKernelFixedCarryLinear_bound
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
    (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) (K : JetKernelTreeFiniteSpace p Q) :
    ‖jetKernelFixedCarryLinear p Q hκ ζ hζ K‖ ≤
      (2 : ℝ) ^ (-(15 / 16 : ℝ)) * ‖K‖ := by
  have hb := K.property.1.carry_bound ζ hζ Q.κ Q.ρ Q.s hκ Q.rho_pos.le Q.scale_pos
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top K.property.2.ne) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num) _)] at hh
  exact hh

/-- The carry as a continuous operator on the two genuine charts. -/
@[expose] noncomputable def jetKernelFixedCarry
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
    (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) :
    JetKernelTreeFiniteSpace p Q →L[ℂ]
      JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q) :=
  (jetKernelFixedCarryLinear p Q hκ ζ hζ).mkContinuous _
    (jetKernelFixedCarryLinear_bound p Q hκ ζ hζ)

/-- Operator-norm part of the affine carry-plus-nonlinear derivative estimate. -/
theorem jetKernelAffineDerivative_norm_le_of_bounds
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (A : E →L[ℂ] F) (T : E →L[ℂ] G) (L : G →L[ℂ] F)
    (a b : ℝ) (hA : ‖A‖ ≤ a) (hT : ‖T‖ ≤ 1) (hb : ‖L‖ ≤ b) :
    ‖A + L.comp T‖ ≤ a + b := by
  calc
    _ ≤ ‖A‖ + ‖L.comp T‖ := norm_add_le _ _
    _ ≤ ‖A‖ + ‖L‖ * ‖T‖ := add_le_add (le_refl ‖A‖) (ContinuousLinearMap.opNorm_comp_le L T)
    _ ≤ a + b := add_le_add hA
      ((mul_le_mul_of_nonneg_left hT (norm_nonneg L)).trans
        (by simpa only [mul_one] using hb))

variable {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
  (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
  (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
  (hκ : 0 < Q.κ) (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
  (ε : ℝ) (ζ : ℂ) (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
  (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
  (cR : ℝ) (hcR : 0 ≤ cR)
  (htrim : ∀ K : JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
    ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s)

set_option backward.isDefEq.respectTransparency false in
/-- Exact Fréchet bound in the independently variable irrelevant input. -/
theorem JetKernelTreeShellControl.fixedIrrelevantStep_hasFDerivAt
    (hcRpos : 0 < cR) (I : JetKernelTreeFiniteSpace p Q) (l : JetFlowLocalVector)
    (hsmall : (c₁ / cΓ) * ‖jetKernelIrrelevantInput p Q I + jetKernelLocalInput p Q l‖ ≤ 1) :
    let F := fun J : JetKernelTreeFiniteSpace p Q =>
      jetKernelFixedCarry p Q hκ.le ζ (hζ.trans hε) J +
        S.nonlinearMap Q hκ D k hd ε ζ hε hζ hreserve cR hcR htrim
          (jetKernelIrrelevantInput p Q J + jetKernelLocalInput p Q l)
    ∃ L : JetKernelTreeFiniteSpace p Q →L[ℂ]
      JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q), HasFDerivAt F L I ∧ ‖L‖ ≤
      (2 : ℝ) ^ (-(15 / 16 : ℝ)) + cR *
        (jetKernelSelfConstant cΓ Q.ρ + 4 * (c₁ / cΓ) * ‖jetKernelIrrelevantInput p Q I + jetKernelLocalInput p Q l‖) := by
  dsimp only
  obtain ⟨L, hL, hb⟩ := S.nonlinear_hasFDerivAt Q hκ D k hd ε ζ hε hζ hreserve
    cR hcR htrim hcRpos (jetKernelIrrelevantInput p Q I + jetKernelLocalInput p Q l) hsmall
  let A := jetKernelFixedCarry p Q hκ.le ζ (hζ.trans hε)
  let T := jetKernelIrrelevantInput p Q
  have hin : HasFDerivAt (fun J : JetKernelTreeFiniteSpace p Q =>
      jetKernelIrrelevantInput p Q J + jetKernelLocalInput p Q l) T I := T.hasFDerivAt.add_const (jetKernelLocalInput p Q l)
  have hcomp := hL.comp I hin
  refine ⟨A + L.comp T, A.hasFDerivAt.add hcomp, ?_⟩
  have hA : ‖A‖ ≤ (2 : ℝ) ^ (-(15 / 16 : ℝ)) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (by norm_num) _)
    exact jetKernelFixedCarryLinear_bound p Q hκ.le ζ (hζ.trans hε)
  have hT : ‖T‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro J
    change ‖J‖ ≤ 1 * ‖J‖
    rw [one_mul]
  calc
    _ ≤ ‖A‖ + ‖L.comp T‖ := norm_add_le _ _
    _ ≤ ‖A‖ + ‖L‖ * ‖T‖ := add_le_add (le_refl ‖A‖) (ContinuousLinearMap.opNorm_comp_le L T)
    _ ≤ _ := by
      have hlt := mul_le_mul_of_nonneg_left hT (norm_nonneg L)
      linarith only [hA, hb, hlt]

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These declarations are internal proof ingredients.
No source-node declaration is claimed in this module.

### `jetFlowConstants_derivative_rate_le`

```lean
theorem jetFlowConstants_derivative_rate_le (C: JetFlowConstants) (N: ℝ)
 (hN: N ≤ (C.CLoc + 3 * C.cS + C.C₁ * C.CLoc ^ 2 * C.ε₀) * C.ε₀):
 (2 : ℝ) ^ (-(15 / 16 : ℝ)) +
 C.cR * (jetKernelSelfConstant C.cΓ C.ρ + 4 * (C.c₁ / C.cΓ) * N) ≤ jetFlowDecay
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelFixedCarryLinear`

```lean
@[expose] noncomputable def jetKernelFixedCarryLinear
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
 (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96):
 JetKernelTreeFiniteSpace p Q →ₗ[ℂ]
 JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelFixedCarryLinear_bound`

```lean
theorem jetKernelFixedCarryLinear_bound
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
 (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) (K: JetKernelTreeFiniteSpace p Q):
 ‖jetKernelFixedCarryLinear p Q hκ ζ hζ K‖ ≤
 (2 : ℝ) ^ (-(15 / 16 : ℝ)) * ‖K‖
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelFixedCarry`

```lean
@[expose] noncomputable def jetKernelFixedCarry
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters) (hκ : 0 ≤ Q.κ)
 (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96):
 JetKernelTreeFiniteSpace p Q →L[ℂ]
 JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelAffineDerivative_norm_le_of_bounds`

```lean
theorem jetKernelAffineDerivative_norm_le_of_bounds
 {E F G: Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
 [NormedAddCommGroup F] [NormedSpace ℂ F]
 [NormedAddCommGroup G] [NormedSpace ℂ G]
 (A: E →L[ℂ] F) (T: E →L[ℂ] G) (L: G →L[ℂ] F)
 (a b: ℝ) (hA: ‖A‖ ≤ a) (hT: ‖T‖ ≤ 1) (hb: ‖L‖ ≤ b):
 ‖A + L.comp T‖ ≤ a + b
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.fixedIrrelevantStep_hasFDerivAt`

```lean
theorem JetKernelTreeShellControl.fixedIrrelevantStep_hasFDerivAt
 (hcRpos: 0 < cR) (I: JetKernelTreeFiniteSpace p Q) (l: JetFlowLocalVector)
 (hsmall: (c₁ / cΓ) * ‖jetKernelIrrelevantInput p Q I + jetKernelLocalInput p Q l‖ ≤ 1):
 let F
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

-/
