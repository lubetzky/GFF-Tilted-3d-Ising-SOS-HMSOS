-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuadraticAffineAssembly
public import TiltedIsing.Impl.RG.JetKernelLocalNorm
import Mathlib.Tactic

/-! # Genuine local quadratic coefficient pairing
 The local endpoint is evaluated through its
actual exterior Kronecker determinant and all derivative labels.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- On canonical quadratic field labels the exterior selector has only
the original derivative word; no opposite ordering survives this color. -/
theorem jetWordDelta_quadratic_canonical_labels
    (w u : Fin 2) (m : JetMultiIndex) (r : Fin 2 → JetMultiIndex) :
    jetWordDelta (jetQuadraticWord w m) (fun i => (jetQuadraticLabels u i,r i)) =
      if w = u ∧ r = ![JetMultiIndex.zero,m] then 1 else 0 := by
  unfold jetWordDelta
  rw [Matrix.det_fin_two]
  fin_cases w <;> fin_cases u <;>
    simp [ jetQuadraticWord, jetQuadraticLabels,
      jetBlackLabel, jetWhiteLabel, funext_iff, Fin.forall_fin_two]
  all_goals split_ifs <;> simp_all

/-- The actual on-site coefficient, including its entire derivative-word
selector, in a canonical same-flavor sector. -/
theorem jetLocalQuadratic_zero_canonical_labels
    (p : Fin 2 → ℝ × ℝ) (w u : Fin 2) (m : JetMultiIndex) (c : ℂ)
    (r : Fin 2 → JetMultiIndex) :
    (jetLocalQuadratic p w m c).value 2 (fun i => (jetQuadraticLabels u i,r i)) 0 =
      if w = u ∧ r = ![JetMultiIndex.zero,m] then c else 0 := by
  rw [jetLocalQuadratic, JetKernel.onsite_value, if_pos (by intro i j; rfl),
    jetWordDelta_quadratic_canonical_labels]
  split_ifs <;> simp

/-- Finite assembly of the actual local endpoint at its common anchor.
The source mass carries its scale, and the white jet carries +i slope. -/
theorem JetKernel.localize_quadratic_zero_pairing
    (p : Fin 2 → ℝ × ℝ) (s : ℝ) (l : JetLocalCoefficients) (w : Fin 2)
    (F : (Fin 2 → JetMultiIndex) → ℂ) :
    (∑ r : Fin 2 → JetMultiIndex,
      (JetKernel.localize p s l).value 2 (fun i => (jetQuadraticLabels w i,r i)) 0 * F r) =
      (s : ℂ) * l.nu w * F ![JetMultiIndex.zero,JetMultiIndex.zero] +
        ∑ e : Fin 2, Complex.I * l.slope w e * F ![JetMultiIndex.zero,JetMultiIndex.unit e] := by
  have hQ (r : Fin 2 → JetMultiIndex) :
      (jetLocalQuartic p l.quartic).value 2 (fun i => (jetQuadraticLabels w i,r i)) 0 = 0 := by
    simp [jetLocalQuartic, JetKernel.onsite]
  simp only [JetKernel.localize, JetKernel.add, JetKernel.finSum, hQ,
    add_zero, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    simp only [jetLocalQuadratic_zero_canonical_labels, ite_and, ite_mul, zero_mul]
    simp
  · rw [Finset.sum_comm]
    simp only [jetLocalQuadratic_zero_canonical_labels, ite_and, ite_mul, zero_mul]
    simp [Fintype.sum_prod_type]

set_option backward.isDefEq.respectTransparency false in
/-- Every actual on-site quadratic pairing is supported at the unique
zero relative tuple, before summing any derivative word. -/
theorem JetKernel.IsOnsite.quadratic_pinned_pairing
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} (hK : K.IsOnsite)
    (a : Fin 2 → JetLeg) (F : RGAnchoredPositionTuple 1 → ℂ) :
    (∑' z : RGAnchoredPositionTuple 1, K.value 2 a z.val * F z) =
      K.value 2 a 0 * F ⟨0,rfl⟩ := by
  refine (tsum_eq_single (f := fun z : RGAnchoredPositionTuple 1 => K.value 2 a z.val * F z)
    (⟨0,rfl⟩ : RGAnchoredPositionTuple 1) ?_).trans ?_
  · intro z hz
    have hn : ¬ ∀ i j, z.val i = z.val j := by
      intro hd
      apply hz
      apply Subtype.ext
      funext i
      exact (hd i 0).trans z.property
    rw [hK 2 a z.val hn, zero_mul]

  · rfl

set_option backward.isDefEq.respectTransparency false in
/-- The reverse ordered local selector has the exterior sign and puts
its derivative on the first, white occurrence. -/
theorem jetWordDelta_quadratic_reverse_labels
    (w u : Fin 2) (m : JetMultiIndex) (r : Fin 2 → JetMultiIndex) :
    jetWordDelta (jetQuadraticWord w m)
      (fun i => ((![jetWhiteLabel u,jetBlackLabel u] : Fin 2 → Fin 4) i,r i)) =
      if w = u ∧ r = ![m,JetMultiIndex.zero] then -1 else 0 := by
  unfold jetWordDelta
  rw [Matrix.det_fin_two]
  fin_cases w <;> fin_cases u <;>
    simp [jetQuadraticWord, jetBlackLabel, jetWhiteLabel, funext_iff, Fin.forall_fin_two]
  all_goals split_ifs <;> simp_all

/-- The reverse actual on-site quadratic coefficient. -/
theorem jetLocalQuadratic_zero_reverse_labels
    (p : Fin 2 → ℝ × ℝ) (w u : Fin 2) (m : JetMultiIndex) (c : ℂ)
    (r : Fin 2 → JetMultiIndex) :
    (jetLocalQuadratic p w m c).value 2
      (fun i => ((![jetWhiteLabel u,jetBlackLabel u] : Fin 2 → Fin 4) i,r i)) 0 =
      if w = u ∧ r = ![m,JetMultiIndex.zero] then -c else 0 := by
  rw [jetLocalQuadratic, JetKernel.onsite_value, if_pos (by intro i j; rfl),
    jetWordDelta_quadratic_reverse_labels]
  split_ifs <;> simp

/-- Finite assembly in the reverse local ordering, including its first
white derivative and its exterior sign. -/
theorem JetKernel.localize_quadratic_zero_pairing_reverse
    (p : Fin 2 → ℝ × ℝ) (s : ℝ) (l : JetLocalCoefficients) (w : Fin 2)
    (F : (Fin 2 → JetMultiIndex) → ℂ) :
    (∑ r : Fin 2 → JetMultiIndex,
      (JetKernel.localize p s l).value 2
        (fun i => ((![jetWhiteLabel w,jetBlackLabel w] : Fin 2 → Fin 4) i,r i)) 0 * F r) =
      -(s : ℂ) * l.nu w * F ![JetMultiIndex.zero,JetMultiIndex.zero] -
        ∑ e : Fin 2, Complex.I * l.slope w e * F ![JetMultiIndex.unit e,JetMultiIndex.zero] := by
  have hQ (r : Fin 2 → JetMultiIndex) :
      (jetLocalQuartic p l.quartic).value 2
        (fun i => ((![jetWhiteLabel w,jetBlackLabel w] : Fin 2 → Fin 4) i,r i)) 0 = 0 := by
    simp [jetLocalQuartic, JetKernel.onsite]
  simp only [JetKernel.localize, JetKernel.add, JetKernel.finSum, hQ,
    add_zero, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
  have hM : (∑ r : Fin 2 → JetMultiIndex, ∑ u : Fin 2,
      (jetLocalQuadratic p u JetMultiIndex.zero ((s : ℂ) * l.nu u)).value 2
        (fun i => ((![jetWhiteLabel w,jetBlackLabel w] : Fin 2 → Fin 4) i,r i)) 0 * F r) =
      -(s : ℂ) * l.nu w * F ![JetMultiIndex.zero,JetMultiIndex.zero] := by
    rw [Finset.sum_comm]
    simp only [jetLocalQuadratic_zero_reverse_labels, ite_and, ite_mul, zero_mul]
    simp
  rw [hM]
  have hV : (∑ r : Fin 2 → JetMultiIndex, ∑ ue : Fin 2 × Fin 2,
      (jetLocalQuadratic p ue.1 (JetMultiIndex.unit ue.2) (Complex.I * l.slope ue.1 ue.2)).value 2
        (fun i => ((![jetWhiteLabel w,jetBlackLabel w] : Fin 2 → Fin 4) i,r i)) 0 * F r) =
      -(∑ e : Fin 2, Complex.I * l.slope w e * F ![JetMultiIndex.unit e,JetMultiIndex.zero]) := by
    rw [Finset.sum_comm]
    simp only [jetLocalQuadratic_zero_reverse_labels, ite_and, ite_mul, zero_mul]
    simp [Fintype.sum_prod_type]
  rw [hV]
  ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetWordDelta_quadratic_canonical_labels`

```lean
theorem jetWordDelta_quadratic_canonical_labels
 (w u: Fin 2) (m: JetMultiIndex) (r: Fin 2 → JetMultiIndex):
 jetWordDelta (jetQuadraticWord w m) (fun i => (jetQuadraticLabels u i,r i)) =
 if w = u ∧ r = ![JetMultiIndex.zero,m] then 1 else 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetLocalQuadratic_zero_canonical_labels`

```lean
theorem jetLocalQuadratic_zero_canonical_labels
 (p: Fin 2 → ℝ × ℝ) (w u: Fin 2) (m: JetMultiIndex) (c: ℂ)
 (r: Fin 2 → JetMultiIndex):
 (jetLocalQuadratic p w m c).value 2 (fun i => (jetQuadraticLabels u i,r i)) 0 =
 if w = u ∧ r = ![JetMultiIndex.zero,m] then c else 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.localize_quadratic_zero_pairing`

```lean
theorem JetKernel.localize_quadratic_zero_pairing
 (p: Fin 2 → ℝ × ℝ) (s: ℝ) (l: JetLocalCoefficients) (w: Fin 2)
 (F: (Fin 2 → JetMultiIndex) → ℂ):
 (∑ r: Fin 2 → JetMultiIndex,
 (JetKernel.localize p s l).value 2 (fun i => (jetQuadraticLabels w i,r i)) 0 * F r) =
 (s: ℂ) * l.nu w * F ![JetMultiIndex.zero,JetMultiIndex.zero] +
 ∑ e: Fin 2, Complex.I * l.slope w e * F ![JetMultiIndex.zero,JetMultiIndex.unit e]
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.IsOnsite.quadratic_pinned_pairing`

```lean
theorem JetKernel.IsOnsite.quadratic_pinned_pairing
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} (hK: K.IsOnsite)
 (a: Fin 2 → JetLeg) (F: RGAnchoredPositionTuple 1 → ℂ):
 (∑' z: RGAnchoredPositionTuple 1, K.value 2 a z.val * F z) =
 K.value 2 a 0 * F ⟨0,rfl⟩
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetWordDelta_quadratic_reverse_labels`

```lean
theorem jetWordDelta_quadratic_reverse_labels
 (w u: Fin 2) (m: JetMultiIndex) (r: Fin 2 → JetMultiIndex):
 jetWordDelta (jetQuadraticWord w m)
 (fun i => ((![jetWhiteLabel u,jetBlackLabel u]: Fin 2 → Fin 4) i,r i)) =
 if w = u ∧ r = ![m,JetMultiIndex.zero] then -1 else 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetLocalQuadratic_zero_reverse_labels`

```lean
theorem jetLocalQuadratic_zero_reverse_labels
 (p: Fin 2 → ℝ × ℝ) (w u: Fin 2) (m: JetMultiIndex) (c: ℂ)
 (r: Fin 2 → JetMultiIndex):
 (jetLocalQuadratic p w m c).value 2
 (fun i => ((![jetWhiteLabel u,jetBlackLabel u]: Fin 2 → Fin 4) i,r i)) 0 =
 if w = u ∧ r = ![m,JetMultiIndex.zero] then -c else 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.localize_quadratic_zero_pairing_reverse`

```lean
theorem JetKernel.localize_quadratic_zero_pairing_reverse
 (p: Fin 2 → ℝ × ℝ) (s: ℝ) (l: JetLocalCoefficients) (w: Fin 2)
 (F: (Fin 2 → JetMultiIndex) → ℂ):
 (∑ r: Fin 2 → JetMultiIndex,
 (JetKernel.localize p s l).value 2
 (fun i => ((![jetWhiteLabel w,jetBlackLabel w]: Fin 2 → Fin 4) i,r i)) 0 * F r) =
 -(s: ℂ) * l.nu w * F ![JetMultiIndex.zero,JetMultiIndex.zero] -
 ∑ e: Fin 2, Complex.I * l.slope w e * F ![JetMultiIndex.unit e,JetMultiIndex.zero]
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
