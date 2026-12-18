-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTrimming
import Mathlib.Tactic

/-! # Exact relative reconstruction for subtraction
 Covariance restores the unpinned kernel
from its relative coefficients before the exterior projection is applied.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- Restoring the anchored rows of a genuine kernel recovers every
unanchored coefficient, including the unsupported degrees. -/
theorem JetKernel.restoreRelative_value
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) :
    jetRestoreRelative p (fun n a z => K.value (n + 1) a z.val) = K.value := by
  funext n a x
  cases n with
  | zero =>
    exact (K.support 0 a (by omega) x).symm
  | succ n =>
    simp only [jetRestoreRelative]
    split_ifs with hs
    · have ht := K.translate (n + 1) a (fun i => x i - x 0) (x 0)
      have hx : (fun i => x i - x 0 + x 0) = x := by funext i; exact sub_add_cancel _ _
      rw [hx] at ht
      exact ht.symm
    · exact (K.support (n + 1) a hs x).symm

/-- Exterior projection after relative reconstruction is exactly the
original kernel; no physical support or convergence premise is needed. -/
theorem JetKernel.ofRelative_value
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) :
    JetKernel.ofRelative p (fun n a z => K.value (n + 1) a z.val) = K := by
  apply JetKernel.ext_value
  change jetAntisymmetrize (jetRestoreRelative p (fun n a z => K.value (n + 1) a z.val)) = K.value
  rw [K.restoreRelative_value, K.antisymmetrize_value]

/-- The removed part, including null cross-flavor quadratics, as an
actual covariant alternating kernel. -/
@[expose] noncomputable def JetKernel.removedSectors
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) : JetKernel p :=
  K.add (K.retainIrrelevant.smul (-1))

/-- The removed kernel has precisely the complementary word support. -/
theorem JetKernel.removedSectors_value
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (n : ℕ)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    K.removedSectors.value n a x = if jetIrrelevantWord a then 0 else K.value n a x := by
  change K.value n a x + (-1 : ℂ) * (if jetIrrelevantWord a then K.value n a x else 0) = _
  split_ifs <;> ring

/-- Trimming's unchanged summand and its complementary low rows recover
the entire original kernel as a signed identity before norms. -/
theorem JetKernel.retainIrrelevant_add_removedSectors
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) :
    K.retainIrrelevant.add K.removedSectors = K := by
  apply JetKernel.ext_value
  funext n a x
  change _ + (K.value n a x + (-1 : ℂ) * _) = _
  ring

/-- The complementary low rows can be restored and exterior projected
without changing their actual kernel. -/
theorem JetKernel.removedSectors_eq_ofRelative
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) :
    K.removedSectors = JetKernel.ofRelative p
      (fun n a z => if jetIrrelevantWord a then 0 else K.value (n + 1) a z.val) := by
  rw [← K.removedSectors.ofRelative_value]
  congr 1
  funext n a z
  exact K.removedSectors_value (n + 1) a z.val

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernel.restoreRelative_value`

```lean
theorem JetKernel.restoreRelative_value
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p):
 jetRestoreRelative p (fun n a z => K.value (n + 1) a z.val) = K.value
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.ofRelative_value`

```lean
theorem JetKernel.ofRelative_value
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p):
 JetKernel.ofRelative p (fun n a z => K.value (n + 1) a z.val) = K
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.removedSectors_value`

```lean
theorem JetKernel.removedSectors_value
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (n: ℕ)
 (a: Fin n → JetLeg) (x: Fin n → ℤ × ℤ):
 K.removedSectors.value n a x = if jetIrrelevantWord a then 0 else K.value n a x
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.retainIrrelevant_add_removedSectors`

```lean
theorem JetKernel.retainIrrelevant_add_removedSectors
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p):
 K.retainIrrelevant.add K.removedSectors = K
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.removedSectors_eq_ofRelative`

```lean
theorem JetKernel.removedSectors_eq_ofRelative
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p):
 K.removedSectors = JetKernel.ofRelative p
 (fun n a z => if jetIrrelevantWord a then 0 else K.value (n + 1) a z.val)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
