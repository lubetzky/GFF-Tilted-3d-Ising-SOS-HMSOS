-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTrimming
public import TiltedIsing.Impl.RG.JetKernelLocalNorm
public import TiltedIsing.Impl.RG.JetKernelLowEquivalence
import Mathlib.Tactic

/-!
# General-output subtraction outside the localized degrees

§5.4.1 [`sec:infrared-scales`].
These identities hold for every full kernel, rather than just canonical
flow inputs. They isolate the remaining subtraction calculation to the
quadratic and quartic sectors. No convergence premise is needed for these
coefficient identities, since all newly constructed coefficients vanish
in the degrees under consideration.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Deleting null quadratic sectors before trimming does not alter a
single output coefficient. Reduction is already built into the actual
Taylor construction, including its retained irrelevant summand. -/
theorem JetKernel.trim_reduce_eq
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k : ℕ) :
    K.reduce.trim D k = K.trim D k := by
  have hr : K.reduce.retainIrrelevant = K.retainIrrelevant := by
    apply JetKernel.ext_value
    funext n a x
    change (if jetIrrelevantWord a then (if jetCrossQuadratic a then 0 else _)
      else 0) = (if jetIrrelevantWord a then _ else 0)
    by_cases ha : jetIrrelevantWord a
    · rw [if_pos ha, if_pos ha, if_neg ha.1]
    · rw [if_neg ha, if_neg ha]
  have hq (a : Fin 2 → JetLeg) (y : ℤ × ℤ) (ha : ¬ jetCrossQuadratic a) :
      K.reduce.quadraticTrimCoefficient D k a y = K.quadraticTrimCoefficient D k a y := by
    have hb (b : Fin 2 → JetMultiIndex) :
        ¬ jetCrossQuadratic (fun i => ((a i).1, b i)) := ha
    simp only [JetKernel.quadraticTrimCoefficient, JetKernel.reduce, if_neg (hb _)]
  have hf (a : Fin 4 → JetLeg) (x : Fin 4 → ℤ × ℤ) :
      K.reduce.quarticTrimCoefficient D k a x = K.quarticTrimCoefficient D k a x := by
    have hb : ¬ jetCrossQuadratic (fun i => ((a i).1, JetMultiIndex.zero)) := by
      intro hh
      have := hh.1
      omega
    simp only [JetKernel.quarticTrimCoefficient, JetKernel.reduce, if_neg hb]
  have hc : K.reduce.trimRelativeCoefficients D k = K.trimRelativeCoefficients D k := by
    funext n a x
    rcases n with _ | _ | _ | _ | n <;>
      simp only [JetKernel.trimRelativeCoefficients]
    · split_ifs with ha
      · exact hq a _ ha.1.1
      · rfl
    · rw [hf]
  unfold JetKernel.trim
  rw [hr, hc]

/-- Restoring and antisymmetrizing the Taylor rows introduces no degree
other than two and four. -/
theorem JetKernel.trimRemainder_value_eq_zero_of_degree_ne
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k n : ℕ)
    (hn2 : n ≠ 2) (hn4 : n ≠ 4) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (JetKernel.ofRelative p (K.trimRelativeCoefficients D k)).value n a x = 0 := by
  apply JetKernel.ofRelative_support_pred p (K.trimRelativeCoefficients D k)
    (fun {d} _ => d = 2 ∨ d = 4)
    (by intro d b π; rfl) ?_ n a x (by simp only [not_or]; exact ⟨hn2, hn4⟩)
  intro d b z hd
  rcases d with _ | _ | _ | _ | d <;>
    simp_all [JetKernel.trimRelativeCoefficients]

/-- On every degree other than two and four the full trimming map is
the identity, for an arbitrary input kernel. -/
theorem JetKernel.trim_value_of_degree_ne
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k n : ℕ)
    (hn2 : n ≠ 2) (hn4 : n ≠ 4) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (K.trim D k).value n a x = K.value n a x := by
  have ha : jetIrrelevantWord a :=
    ⟨fun h => hn2 h.1, fun h => False.elim (hn2 h), fun h => False.elim (hn4 h)⟩
  change K.retainIrrelevant.value n a x + _ = _
  rw [K.trimRemainder_value_eq_zero_of_degree_ne D k n hn2 hn4]
  simp only [JetKernel.retainIrrelevant, if_pos ha, add_zero]

/-- The subtraction formula is an exact coefficient identity in every
higher-degree sector, on the entire input carrier. -/
theorem JetKernel.trim_subtraction_value_of_four_lt
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k n : ℕ)
    (hn : 4 < n) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (K.trim D k).value n a x =
      (K.add ((JetKernel.localize p (infraredScale D k)
        (K.localReadout (infraredScale D k))).smul (-1))).value n a x := by
  rw [K.trim_value_of_degree_ne D k n (by omega) (by omega)]
  change _ = _ + (-1 : ℂ) * _
  rw [JetKernel.localize_value_eq_zero_of_four_lt p _ _ n hn a x, mul_zero, add_zero]

/-- Consequently the complete jet-sum Fourier symbols obey general
subtraction in every higher-degree sector, without taking absolute values
or assuming a canonical local-plus-irrelevant decomposition. -/
theorem JetKernel.trim_subtraction_symbol_of_four_lt
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k n : ℕ)
    (hn : 4 < n + 1) (α : Fin (n + 1) → Fin 4)
    (q : Fin (n + 1) → ℝ × ℝ) :
    (K.trim D k).symbol n α q =
      (K.add ((JetKernel.localize p (infraredScale D k)
        (K.localReadout (infraredScale D k))).smul (-1))).symbol n α q := by
  simp only [JetKernel.symbol, K.trim_subtraction_value_of_four_lt D k (n + 1) hn]

/-- Outside degrees two and four the local endpoint contributes no
coefficient, including the unsupported degrees below six. -/
theorem JetKernel.trim_subtraction_value_of_degree_ne
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k n : ℕ)
    (hn2 : n ≠ 2) (hn4 : n ≠ 4) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (K.trim D k).value n a x =
      (K.add ((JetKernel.localize p (infraredScale D k)
        (K.localReadout (infraredScale D k))).smul (-1))).value n a x := by
  have hl : (JetKernel.localize p (infraredScale D k)
      (K.localReadout (infraredScale D k))).value n a x = 0 := by
    simp [JetKernel.localize, JetKernel.add, JetKernel.finSum,
      jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite, hn2, hn4]
  rw [K.trim_value_of_degree_ne D k n hn2 hn4]
  change _ = _ + (-1 : ℂ) * _
  rw [hl, mul_zero, add_zero]

/-- The complete general-output low-form subtraction obligation is
equivalent to its quadratic and quartic instances. This reduction is
valid on every kernel and keeps the actual factorial-normalized forms;
it does not assert either of the two remaining Taylor identities. -/
theorem JetKernel.trim_subtraction_lowEquivalent_iff
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k : ℕ) (R : ℝ) :
    let L := K.add ((JetKernel.localize p (infraredScale D k)
      (K.localReadout (infraredScale D k))).smul (-1))
    (K.trim D k).LowEquivalent R L ↔
      (∀ φ : JetLowFamily R 2, φ.SummableFirst →
        (K.trim D k).lowForm 0 φ = L.lowForm 0 φ) ∧
      (∀ φ : JetLowFamily R 4, φ.SummableFirst →
        (K.trim D k).lowForm 2 φ = L.lowForm 2 φ) := by
  dsimp only
  constructor
  · intro he
    exact ⟨he 0, he 2⟩
  · rintro ⟨h2, h4⟩ n φ hφ
    by_cases hn0 : n = 0
    · subst n
      exact h2 φ hφ
    by_cases hn2 : n = 2
    · subst n
      exact h4 φ hφ
    simp only [JetKernel.lowForm,
      K.trim_subtraction_value_of_degree_ne D k (n + 2) (by omega) (by omega)]

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernel.trim_reduce_eq`

```lean
theorem JetKernel.trim_reduce_eq
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (D: InfraredShellData) (k: ℕ):
 K.reduce.trim D k = K.trim D k
```

Quantifiers and hypotheses: every displayed binder, in its displayed order;
ambient `E`, `p`, and `Q` have the module variable types above.
Conclusion: the complete type after the final binder colon.

### `JetKernel.trimRemainder_value_eq_zero_of_degree_ne`

```lean
theorem JetKernel.trimRemainder_value_eq_zero_of_degree_ne
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (D: InfraredShellData) (k n: ℕ)
 (hn2 : n ≠ 2) (hn4 : n ≠ 4) (a: Fin n → JetLeg) (x: Fin n → ℤ × ℤ):
 (JetKernel.ofRelative p (K.trimRelativeCoefficients D k)).value n a x = 0
```

Quantifiers and hypotheses: every displayed binder, in its displayed order;
ambient `E`, `p`, and `Q` have the module variable types above.
Conclusion: the complete type after the final binder colon.

### `JetKernel.trim_value_of_degree_ne`

```lean
theorem JetKernel.trim_value_of_degree_ne
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (D: InfraredShellData) (k n: ℕ)
 (hn2 : n ≠ 2) (hn4 : n ≠ 4) (a: Fin n → JetLeg) (x: Fin n → ℤ × ℤ):
 (K.trim D k).value n a x = K.value n a x
```

Quantifiers and hypotheses: every displayed binder, in its displayed order;
ambient `E`, `p`, and `Q` have the module variable types above.
Conclusion: the complete type after the final binder colon.

### `JetKernel.trim_subtraction_value_of_four_lt`

```lean
theorem JetKernel.trim_subtraction_value_of_four_lt
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (D: InfraredShellData) (k n: ℕ)
 (hn: 4 < n) (a: Fin n → JetLeg) (x: Fin n → ℤ × ℤ):
 (K.trim D k).value n a x =
 (K.add ((JetKernel.localize p (infraredScale D k)
 (K.localReadout (infraredScale D k))).smul (-1))).value n a x
```

Quantifiers and hypotheses: every displayed binder, in its displayed order;
ambient `E`, `p`, and `Q` have the module variable types above.
Conclusion: the complete type after the final binder colon.

### `JetKernel.trim_subtraction_symbol_of_four_lt`

```lean
theorem JetKernel.trim_subtraction_symbol_of_four_lt
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (D: InfraredShellData) (k n: ℕ)
 (hn: 4 < n + 1) (α : Fin (n + 1) → Fin 4)
 (q: Fin (n + 1) → ℝ × ℝ):
 (K.trim D k).symbol n α q =
 (K.add ((JetKernel.localize p (infraredScale D k)
 (K.localReadout (infraredScale D k))).smul (-1))).symbol n α q
```

Quantifiers and hypotheses: every displayed binder, in its displayed order;
ambient `E`, `p`, and `Q` have the module variable types above.
Conclusion: the complete type after the final binder colon.

### `JetKernel.trim_subtraction_value_of_degree_ne`

```lean
theorem JetKernel.trim_subtraction_value_of_degree_ne
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (D: InfraredShellData) (k n: ℕ)
 (hn2 : n ≠ 2) (hn4 : n ≠ 4) (a: Fin n → JetLeg) (x: Fin n → ℤ × ℤ):
 (K.trim D k).value n a x =
 (K.add ((JetKernel.localize p (infraredScale D k)
 (K.localReadout (infraredScale D k))).smul (-1))).value n a x
```

Quantifiers and hypotheses: every displayed binder, in its displayed order;
ambient `E`, `p`, and `Q` have the module variable types above.
Conclusion: the complete type after the final binder colon.

### `JetKernel.trim_subtraction_lowEquivalent_iff`

```lean
theorem JetKernel.trim_subtraction_lowEquivalent_iff
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (D: InfraredShellData) (k: ℕ) (R: ℝ):
 let L := K.add ((JetKernel.localize p (infraredScale D k)
 (K.localReadout (infraredScale D k))).smul (-1))
 (K.trim D k).LowEquivalent R L ↔
 (∀ φ : JetLowFamily R 2, φ.SummableFirst →
 (K.trim D k).lowForm 0 φ = L.lowForm 0 φ) ∧
 (∀ φ : JetLowFamily R 4, φ.SummableFirst →
 (K.trim D k).lowForm 2 φ = L.lowForm 2 φ)
```

Quantifiers and hypotheses: every displayed binder, in its displayed order;
ambient `E`, `p`, and `Q` have the module variable types above.
Conclusion: the complete type after the final binder colon.
-/
