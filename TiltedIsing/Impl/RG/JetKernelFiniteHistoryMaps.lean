-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelHistoryFlowBounds
public import TiltedIsing.Impl.RG.JetKernelJointStepIdentification
public import TiltedIsing.Impl.RG.JetKernelBetaNormalization
public import TiltedIsing.Impl.RG.JetKernelChartCompleteness
import Mathlib.Tactic

/-! # Actual finite-history maps on the complete kernel charts

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The maps are finite
compositions of the concrete joint one-step maps, on the entire kernel
charts. No finite-degree surrogate or completion is introduced.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Each of the seven decoded coordinates is bounded by the product
supremum norm used in the analytic polydisc. -/
theorem jetFlowLocalDecode_magnitude_le_norm (l : JetFlowLocalVector) :
    ((jetFlowLocalDecode l).magnitude : ℝ) ≤ ‖l‖ := by
  have hh : (jetFlowLocalDecode l).magnitude ≤ ‖l‖₊ := by
    apply max_le
    · apply max_le
      · apply Finset.sup_le
        intro w hw
        exact_mod_cast (norm_le_pi_norm l.1 w).trans (norm_fst_le l)
      · apply Finset.sup_le
        intro wa hwa
        exact_mod_cast ((norm_le_pi_norm (l.2.1 wa.1) wa.2).trans
          (norm_le_pi_norm l.2.1 wa.1)).trans ((norm_fst_le l.2).trans (norm_snd_le l))
    · exact_mod_cast (norm_snd_le l.2).trans (norm_snd_le l)
  exact_mod_cast hh

/-- Equal norm parameters give the identity linear isometric equivalence.
Transporting the parameter equality first avoids comparing the two large
kernel module instances by reduction. -/
@[expose] noncomputable def jetKernelParameterIsometry
    (p : Fin 2 → ℝ × ℝ) (Q R : JetKernelTreeNormParameters) (he : Q = R) :
    JetKernelTreeFiniteSpace p Q ≃ₗᵢ[ℂ] JetKernelTreeFiniteSpace p R := by
  subst R
  exact LinearIsometryEquiv.refl ℂ _

/-- Parameter transport preserves every signed kernel coefficient. -/
theorem jetKernelParameterIsometry_val
    (p : Fin 2 → ℝ × ℝ) (Q R : JetKernelTreeNormParameters) (he : Q = R)
    (K : JetKernelTreeFiniteSpace p Q) :
    (jetKernelParameterIsometry p Q R he K).val = K.val := by
  subst R
  rfl

/-- The norm-parameter records agree at adjacent scales. -/
theorem jetKernelHalfFlowNormParameters_eq (C : JetFlowConstants) (D : InfraredShellData) (h : ℕ) :
    jetKernelHalfNormParameters (jetKernelTreeFlowNormParameters C D h) =
      jetKernelTreeFlowNormParameters C D (h + 1) := by
  simp only [jetKernelHalfNormParameters, jetKernelTreeFlowNormParameters, infraredScale_succ]

/-- The underlying scale conversion, as a plain function on kernels. -/
@[expose] noncomputable def jetKernelNextScaleValue
    (p : Fin 2 → ℝ × ℝ) (C : JetFlowConstants) (D : InfraredShellData) (h : ℕ)
    (K : JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters (jetKernelTreeFlowNormParameters C D h))) :
    JetKernelTreeFlowSpace p C D (h + 1) :=
  jetKernelParameterIsometry p _ _ (jetKernelHalfFlowNormParameters_eq C D h) K

/-- The half-scale chart is the next actual absolute-scale chart, with
the identity kernel action and exactly the same norm. -/
@[expose] noncomputable def jetKernelNextScaleIsometry
    (p : Fin 2 → ℝ × ℝ) (C : JetFlowConstants) (D : InfraredShellData) (h : ℕ) :
    JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters (jetKernelTreeFlowNormParameters C D h)) →ₗᵢ[ℂ]
      JetKernelTreeFlowSpace p C D (h + 1) :=
  (jetKernelParameterIsometry p _ _ (jetKernelHalfFlowNormParameters_eq C D h)).toLinearIsometry

/-- The scale isometry has the identity action on signed kernels. -/
theorem jetKernelNextScaleValue_val
    (p : Fin 2 → ℝ × ℝ) (C : JetFlowConstants) (D : InfraredShellData) (h : ℕ)
    (K : JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters (jetKernelTreeFlowNormParameters C D h))) :
    (jetKernelNextScaleValue p C D h K).val = K.val :=
  jetKernelParameterIsometry_val p _ _ (jetKernelHalfFlowNormParameters_eq C D h) K

variable {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants)
  (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
  (H : JetKernelPrescribedHistory) (j : ℕ)
  (S : ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
  (hd : ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
  (htrim : ∀ h, h ≤ j → ∀ K : JetKernel p,
    (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
      ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))

/-- One actual history step, named separately from the finite recursion
so that successor equations do not unfold the contraction construction. -/
@[expose] noncomputable def jetKernelFiniteHistoryStepCore (h : ℕ) (hj : h ≤ j)
    (y : (JetKernelTreeFlowSpace p C D h × JetFlowLocalVector) × ℂ) :
    JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters (jetKernelTreeFlowNormParameters C D h)) :=
    (S h hj).jointHistoryStep (jetKernelTreeFlowNormParameters C D h) C.κ_pos
      D (h + 1) (hd h hj) C.gram_reserve C.cR
      (by unfold JetFlowConstants.cR; positivity [C.cS_pos, C.mom₁_pos])
      (by intro K; simpa only [jetKernelTreeFlowNormParameters, infraredScale_succ]
            using htrim h hj K) (H.normalization h) y

/-- The adjacent-scale form of the same named concrete step. -/
@[expose] noncomputable def jetKernelFiniteHistoryStep (h : ℕ) (hj : h ≤ j)
    (y : (JetKernelTreeFlowSpace p C D h × JetFlowLocalVector) × ℂ) :
    JetKernelTreeFlowSpace p C D (h + 1) :=
  jetKernelNextScaleValue p C D h (jetKernelFiniteHistoryStepCore C g D H j S hd htrim h hj y)

/-- The finite composition of actual carry-plus-contracted maps.
The bound on h is the terminal scale of this finite history, not a
branch defining values outside the source's carrier. -/
@[expose] noncomputable def jetKernelFiniteHistoryMap :
    (h : ℕ) → h ≤ j + 1 →
      JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j → JetKernelTreeFlowSpace p C D h
  | 0, _, x => x.1
  | h + 1, hh, x =>
    jetKernelFiniteHistoryStep C g D H j S hd htrim h (by omega)
        ((jetKernelFiniteHistoryMap h (by omega) x,
          jetFlowLocalEncode (H.localCoefficients h) + (x.2 ⟨h, by omega⟩).1),
            (x.2 ⟨h, by omega⟩).2)

/-- The coefficient-level successor equation for the finite composition.
The scale-chart conversion acts as the identity on signed kernels. -/
theorem jetKernelFiniteHistoryMap_succ (h : ℕ) (hj : h ≤ j)
    (x : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j) :
    jetKernelFiniteHistoryMap C g D H j S hd htrim (h + 1) (by omega) x =
      jetKernelFiniteHistoryStep C g D H j S hd htrim h hj
        ((jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega) x,
          jetFlowLocalEncode (H.localCoefficients h) + (x.2 ⟨h, by omega⟩).1),
            (x.2 ⟨h, by omega⟩).2) := rfl

/-- Conversion of the named scale step leaves every kernel coefficient
unchanged. -/
theorem jetKernelFiniteHistoryStep_val (h : ℕ) (hj : h ≤ j)
    (y : (JetKernelTreeFlowSpace p C D h × JetFlowLocalVector) × ℂ) :
    (jetKernelFiniteHistoryStep C g D H j S hd htrim h hj y).val =
      (jetKernelFiniteHistoryStepCore C g D H j S hd htrim h hj y).val :=
  jetKernelNextScaleValue_val p C D h _

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetFlowLocalDecode_magnitude_le_norm`

```lean
theorem jetFlowLocalDecode_magnitude_le_norm (l: JetFlowLocalVector):
 ((jetFlowLocalDecode l).magnitude: ℝ) ≤ ‖l‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelParameterIsometry_val`

```lean
theorem jetKernelParameterIsometry_val
 (p: Fin 2 → ℝ × ℝ) (Q R: JetKernelTreeNormParameters) (he: Q = R)
 (K: JetKernelTreeFiniteSpace p Q):
 (jetKernelParameterIsometry p Q R he K).val = K.val
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelHalfFlowNormParameters_eq`

```lean
theorem jetKernelHalfFlowNormParameters_eq (C: JetFlowConstants) (D: InfraredShellData) (h: ℕ):
 jetKernelHalfNormParameters (jetKernelTreeFlowNormParameters C D h) =
 jetKernelTreeFlowNormParameters C D (h + 1)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelNextScaleValue_val`

```lean
theorem jetKernelNextScaleValue_val
 (p: Fin 2 → ℝ × ℝ) (C: JetFlowConstants) (D: InfraredShellData) (h: ℕ)
 (K: JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters (jetKernelTreeFlowNormParameters C D h))):
 (jetKernelNextScaleValue p C D h K).val = K.val
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelFiniteHistoryMap_succ`

```lean
theorem jetKernelFiniteHistoryMap_succ (h: ℕ) (hj: h ≤ j)
 (x: JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j):
 jetKernelFiniteHistoryMap C g D H j S hd htrim (h + 1) (by omega) x =
 jetKernelFiniteHistoryStep C g D H j S hd htrim h hj
 ((jetKernelFiniteHistoryMap C g D H j S hd htrim h (by omega) x,
 jetFlowLocalEncode (H.localCoefficients h) + (x.2 ⟨h, by omega⟩).1),
 (x.2 ⟨h, by omega⟩).2)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelFiniteHistoryStep_val`

```lean
theorem jetKernelFiniteHistoryStep_val (h: ℕ) (hj: h ≤ j)
 (y: (JetKernelTreeFlowSpace p C D h × JetFlowLocalVector) × ℂ):
 (jetKernelFiniteHistoryStep C g D H j S hd htrim h hj y).val =
 (jetKernelFiniteHistoryStepCore C g D H j S hd htrim h hj y).val
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
