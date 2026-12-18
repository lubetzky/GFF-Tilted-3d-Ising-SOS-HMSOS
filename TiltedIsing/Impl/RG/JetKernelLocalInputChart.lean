-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteInputSpace
public import TiltedIsing.Impl.RG.JetKernelLocalBound
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-! # The actual local-plus-irrelevant input chart

§5.4.1 [`sec:infrared-scales`]. The map is the existing local
embedding, including its fixed white-leg slope sign. Its seven
coordinates are linear; finite-dimensional continuity and the full
input norm give a genuine Banach-valued input to the chain rule.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The canonical on-site monomial is linear in its coefficient. -/
theorem jetOnsite_smul_coefficient (p : Fin 2 → ℝ × ℝ) (d : ℕ)
    (hd : 2 ≤ d) (he : Even d) (b : Fin d → JetLeg)
    (hb : InfraredBalancedLabels (fun i => (b i).1)) (hm : jetWordMomentum p b = 0)
    (c z : ℂ) :
    JetKernel.onsite p d hd he b hb hm (z * c) =
      (JetKernel.onsite p d hd he b hb hm c).smul z := by
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.onsite, JetKernel.smul]
  split_ifs <;> ring

set_option backward.isDefEq.respectTransparency false in
/-- Decode and embed all seven local coordinates as a linear map. -/
@[expose] noncomputable def jetKernelLocalInputLinear
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) :
    JetFlowLocalVector →ₗ[ℂ] JetKernelFiniteInputSpace p Q where
  toFun l := ⟨JetKernel.localize p Q.s (jetFlowLocalDecode l),
    JetKernel.localize_finiteAt p Q.κ Q.ρ Q.s _⟩
  map_add' l m := by
    apply Subtype.ext; apply JetKernel.ext_value; funext n a x
    change (JetKernel.localize p Q.s (jetFlowLocalDecode (l + m))).value n a x =
      (JetKernel.localize p Q.s (jetFlowLocalDecode l)).value n a x +
      (JetKernel.localize p Q.s (jetFlowLocalDecode m)).value n a x
    have hadd (d : ℕ) (hd : 2 ≤ d) (he : Even d) (b : Fin d → JetLeg)
        (hb : InfraredBalancedLabels (fun i => (b i).1)) (hm : jetWordMomentum p b = 0)
        (c z : ℂ) :
        (JetKernel.onsite p d hd he b hb hm (c + z)).value n a x =
          (JetKernel.onsite p d hd he b hb hm c).value n a x +
          (JetKernel.onsite p d hd he b hb hm z).value n a x := by
      simp only [JetKernel.onsite]; split_ifs <;> ring
    simp only [JetKernel.localize, JetKernel.add, JetKernel.finSum, jetFlowLocalDecode,
      Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
      jetLocalQuadratic, jetLocalQuartic, hadd, Finset.sum_add_distrib]
    ring
  map_smul' z l := by
    apply Subtype.ext; apply JetKernel.ext_value; funext n a x
    change (JetKernel.localize p Q.s (jetFlowLocalDecode (z • l))).value n a x =
      z * (JetKernel.localize p Q.s (jetFlowLocalDecode l)).value n a x
    have hel : z • l = ((fun w => z * l.1 w), (fun w a => z * l.2.1 w a), z * l.2.2) := rfl
    rw [hel]
    have hscale (d : ℕ) (hd : 2 ≤ d) (he : Even d) (b : Fin d → JetLeg)
        (hb : InfraredBalancedLabels (fun i => (b i).1)) (hm : jetWordMomentum p b = 0)
        (c : ℂ) :
        (JetKernel.onsite p d hd he b hb hm (z * c)).value n a x =
          z * (JetKernel.onsite p d hd he b hb hm c).value n a x := by
      simp only [JetKernel.onsite]; split_ifs <;> ring
    simp only [JetKernel.localize, JetKernel.add, JetKernel.finSum, jetFlowLocalDecode,
      Prod.fst_smul, Prod.snd_smul, Pi.smul_apply, smul_eq_mul,
      jetLocalQuadratic, jetLocalQuartic, mul_left_comm (Q.s : ℂ) z,
      mul_left_comm Complex.I z, hscale, ← Finset.mul_sum]
    ring

/-- The genuine local embedding is continuous in its seven coordinates. -/
@[expose] noncomputable def jetKernelLocalInput
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) :
    JetFlowLocalVector →L[ℂ] JetKernelFiniteInputSpace p Q :=
  ⟨jetKernelLocalInputLinear p Q, (jetKernelLocalInputLinear p Q).continuous_of_finiteDimensional⟩

/-- Include the entire irrelevant chart in the full input chart isometrically. -/
@[expose] noncomputable def jetKernelIrrelevantInput
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) :
    JetKernelTreeFiniteSpace p Q →L[ℂ] JetKernelFiniteInputSpace p Q :=
  let L : JetKernelTreeFiniteSpace p Q →ₗ[ℂ] JetKernelFiniteInputSpace p Q :=
    { toFun K := ⟨K.val, K.property.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  L.mkContinuous 1 (by intro K; change ‖K‖ ≤ 1 * ‖K‖; rw [one_mul])

/-- The input of the canonical recursion, with the seven local coordinates independently variable. -/
@[expose] noncomputable def jetKernelFlowInputChart
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) :
    JetKernelTreeFiniteSpace p Q × JetFlowLocalVector →L[ℂ] JetKernelFiniteInputSpace p Q :=
  (jetKernelIrrelevantInput p Q).coprod (jetKernelLocalInput p Q)

/-- The input map retains the actual signed kernel identity. -/
theorem jetKernelFlowInputChart_kernel
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters)
    (I : JetKernelTreeFiniteSpace p Q) (l : JetFlowLocalVector) :
    (jetKernelFlowInputChart p Q (I, l)).val =
      I.val.add (JetKernel.localize p Q.s (jetFlowLocalDecode l)) := rfl

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These declarations are internal proof ingredients.
No source-node declaration is claimed in this module.

### `jetOnsite_smul_coefficient`

```lean
theorem jetOnsite_smul_coefficient (p: Fin 2 → ℝ × ℝ) (d: ℕ)
 (hd: 2 ≤ d) (he: Even d) (b: Fin d → JetLeg)
 (hb: InfraredBalancedLabels (fun i => (b i).1)) (hm: jetWordMomentum p b = 0)
 (c z: ℂ):
 JetKernel.onsite p d hd he b hb hm (z * c) =
 (JetKernel.onsite p d hd he b hb hm c).smul z
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelLocalInputLinear`

```lean
@[expose] noncomputable def jetKernelLocalInputLinear
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters):
 JetFlowLocalVector →ₗ[ℂ] JetKernelFiniteInputSpace p Q
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelLocalInput`

```lean
@[expose] noncomputable def jetKernelLocalInput
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters):
 JetFlowLocalVector →L[ℂ] JetKernelFiniteInputSpace p Q
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelIrrelevantInput`

```lean
@[expose] noncomputable def jetKernelIrrelevantInput
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters):
 JetKernelTreeFiniteSpace p Q →L[ℂ] JetKernelFiniteInputSpace p Q
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelFlowInputChart`

```lean
@[expose] noncomputable def jetKernelFlowInputChart
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters):
 JetKernelTreeFiniteSpace p Q × JetFlowLocalVector →L[ℂ] JetKernelFiniteInputSpace p Q
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelFlowInputChart_kernel`

```lean
theorem jetKernelFlowInputChart_kernel
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters)
 (I: JetKernelTreeFiniteSpace p Q) (l: JetFlowLocalVector):
 (jetKernelFlowInputChart p Q (I, l)).val =
 I.val.add (JetKernel.localize p Q.s (jetFlowLocalDecode l))
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

-/
