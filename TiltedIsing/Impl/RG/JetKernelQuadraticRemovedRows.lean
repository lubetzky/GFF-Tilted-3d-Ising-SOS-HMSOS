-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuadraticDefect
public import TiltedIsing.Impl.RG.JetKernelRelativeReconstruction
public import TiltedIsing.Impl.RG.JetKernelTaylorOutputSelection
import Mathlib.Tactic

/-! # The actual complementary quadratic rows
 Null cross-flavor sectors are removed before
the Taylor operation; on every remaining sector the complementary input
has exactly its five low derivative words.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The actual two-field translated product, with the anchor retained. -/
theorem jetTranslatedJetProduct_quadratic
    {R : ℝ} {α : Fin 2 → Fin 4} (φ : (i : Fin 2) → JetLowFunction R (α i))
    (m : Fin 2 → JetMultiIndex) (x : ℂ) (y : ℤ × ℤ) :
    jetTranslatedJetProduct φ m x ![0,y] =
      ((φ 0).jet (m 0)).value x *
        ((φ 1).jet (m 1)).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) := by
  simp only [jetTranslatedJetProduct, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Prod.fst_zero, Prod.snd_zero, Int.cast_zero]
  have hz : x + (⟨0,0⟩ : ℂ) = x := by change x+0=x; exact add_zero x
  rw [hz]

/-- The complementary quadratic rows in a non-null label sector have
exactly total derivative order below two. -/
theorem JetKernel.removedSectors_quadratic_value
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (α : Fin 2 → Fin 4)
    (hnc : ¬ jetCrossQuadratic (fun i => (α i,JetMultiIndex.zero)))
    (m : Fin 2 → JetMultiIndex) (x : Fin 2 → ℤ × ℤ) :
    K.removedSectors.value 2 (fun i => (α i,m i)) x =
      if (∑ i, (m i).order) < 2 then K.value 2 (fun i => (α i,m i)) x else 0 := by
  rw [K.removedSectors_value]
  have hc : ¬ jetCrossQuadratic (fun i => (α i,m i)) := hnc
  have hi : jetIrrelevantWord (fun i => (α i,m i)) ↔ 2 ≤ ∑ i, (m i).order := by
    simp [jetIrrelevantWord, hc, jetWordOrder]
  by_cases hm : (∑ i, (m i).order) < 2
  · rw [if_neg (by rw [hi]; omega), if_pos hm]
  · rw [if_pos (by rw [hi]; omega), if_neg hm]

/-- The complete actual complementary-kernel pairing is exactly the
finite sum of original low input rows. -/
theorem JetKernel.removedSectors_quadratic_pinned_pairing
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) {R : ℝ} (α : Fin 2 → Fin 4)
    (hnc : ¬ jetCrossQuadratic (fun i => (α i,JetMultiIndex.zero)))
    (φ : (i : Fin 2) → JetLowFunction R (α i)) (x : ℂ) :
    K.removedSectors.quadraticPinnedPairing α φ x = K.quadraticLowInputPairing α φ x := by
  simp only [JetKernel.quadraticPinnedPairing, JetKernel.quadraticLowInputPairing,
    K.removedSectors_quadratic_value α hnc, ite_mul, zero_mul]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : (∑ i, (m i).order) < 2
  · simp only [if_pos hm]
    rw [jetQuadratic_tsum_to_lattice (fun z => K.value 2 (fun i => (α i,m i)) z *
      jetTranslatedJetProduct φ m x z)]
    simp only [jetTranslatedJetProduct_quadratic]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro z
    ring
  · simp only [if_neg hm, tsum_zero]

/-- The actual trimmed relative rows in a non-null sector are exactly
the Taylor coefficients already paired, with no additional filter. -/
theorem JetKernel.trimRelativeCoefficients_quadratic_pinned_pairing
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k : ℕ)
    {R : ℝ} (α : Fin 2 → Fin 4)
    (hnc : ¬ jetCrossQuadratic (fun i => (α i,JetMultiIndex.zero)))
    (φ : (i : Fin 2) → JetLowFunction R (α i)) (x : ℂ) :
    (∑ m : Fin 2 → JetMultiIndex, ∑' z : RGAnchoredPositionTuple 1,
      K.trimRelativeCoefficients D k 1 (fun i => (α i,m i)) z *
        jetTranslatedJetProduct φ m x z.val) = K.quadraticTaylorPairing D k α φ x := by
  have hc (m : Fin 2 → JetMultiIndex) : ¬ jetCrossQuadratic (fun i => (α i,m i)) := hnc
  simp only [K.trimRelativeCoefficients_quadratic, if_neg (hc _), JetKernel.quadraticTaylorPairing]

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetTranslatedJetProduct_quadratic`

```lean
theorem jetTranslatedJetProduct_quadratic
 {R: ℝ} {α : Fin 2 → Fin 4} (φ : (i: Fin 2) → JetLowFunction R (α i))
 (m: Fin 2 → JetMultiIndex) (x: ℂ) (y: ℤ × ℤ):
 jetTranslatedJetProduct φ m x ![0,y] =
 ((φ 0).jet (m 0)).value x *
 ((φ 1).jet (m 1)).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ))
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.removedSectors_quadratic_value`

```lean
theorem JetKernel.removedSectors_quadratic_value
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (α : Fin 2 → Fin 4)
 (hnc: ¬ jetCrossQuadratic (fun i => (α i,JetMultiIndex.zero)))
 (m: Fin 2 → JetMultiIndex) (x: Fin 2 → ℤ × ℤ):
 K.removedSectors.value 2 (fun i => (α i,m i)) x =
 if (∑ i, (m i).order) < 2 then K.value 2 (fun i => (α i,m i)) x else 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.removedSectors_quadratic_pinned_pairing`

```lean
theorem JetKernel.removedSectors_quadratic_pinned_pairing
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) {R: ℝ} (α : Fin 2 → Fin 4)
 (hnc: ¬ jetCrossQuadratic (fun i => (α i,JetMultiIndex.zero)))
 (φ : (i: Fin 2) → JetLowFunction R (α i)) (x: ℂ):
 K.removedSectors.quadraticPinnedPairing α φ x = K.quadraticLowInputPairing α φ x
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.trimRelativeCoefficients_quadratic_pinned_pairing`

```lean
theorem JetKernel.trimRelativeCoefficients_quadratic_pinned_pairing
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (D: InfraredShellData) (k: ℕ)
 {R: ℝ} (α : Fin 2 → Fin 4)
 (hnc: ¬ jetCrossQuadratic (fun i => (α i,JetMultiIndex.zero)))
 (φ : (i: Fin 2) → JetLowFunction R (α i)) (x: ℂ):
 (∑ m: Fin 2 → JetMultiIndex, ∑' z: RGAnchoredPositionTuple 1,
 K.trimRelativeCoefficients D k 1 (fun i => (α i,m i)) z *
 jetTranslatedJetProduct φ m x z.val) = K.quadraticTaylorPairing D k α φ x
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
