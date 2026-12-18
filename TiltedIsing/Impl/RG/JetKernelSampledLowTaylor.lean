-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTaylorSamplingIdentity
public import TiltedIsing.Impl.RG.JetKernelTaylorSampling
public import TiltedIsing.Impl.RG.JetKernelLowTranslation
import Mathlib.Tactic

/-!
# Sampled Taylor subtraction on genuine low functions

§5.4.1 [`sec:infrared-scales`].
These identities include arbitrary finite spectral measures. They identify
the sampled derivative rows with the actual field differences, before
kernel summation and normalized exterior projection.
-/

public section
open Classical MeasureTheory
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The first sampled directional row is the exact first field difference.
This is the row used in the quartic telescope. -/
theorem JetLowFunction.sampled_taylor_first {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (D : InfraredShellData) (k : ℕ)
    (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi)
    (z : ℤ × ℤ) :
    (∑' y : ℤ × ℤ, jetTaylorSampling D k 1 z y *
      (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).latticeValue y) =
      φ.latticeValue z - φ.value 0 := by
  rw [(φ.directional _).taylorSampling_pairing D k hd hR hchart]
  simpa only [Nat.sub_self, pow_zero, one_smul, zero_add,
    JetLowFunction.latticeValue] using
      (φ.taylor_first 0 (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).symm

/-- The second sampled directional row is the exact affine subtraction.
Its coordinate expansion has precisely the multi-index factors in the quadratic case. -/
theorem JetLowFunction.sampled_taylor_second {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (D : InfraredShellData) (k : ℕ)
    (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi)
    (z : ℤ × ℤ) :
    (∑' y : ℤ × ℤ, jetTaylorSampling D k 2 z y *
      ((φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).directional
        (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).latticeValue y) =
      φ.latticeValue z - φ.value 0 -
        (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value 0 := by
  rw [((φ.directional _).directional _).taylorSampling_pairing D k hd hR hchart]
  simpa only [show 2 - 1 = (1 : ℕ) from rfl, pow_one, zero_add,
    JetLowFunction.latticeValue] using
      (φ.taylor_second 0 (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).symm

/-- The three sampled rows of the quartic case telescope to the product minus its diagonal
value. The labels may repeat; no arithmetic condition is imposed. -/
theorem jetLowQuartic_sampled_telescope {R : ℝ} (α : Fin 4 → Fin 4)
    (φ : (i : Fin 4) → JetLowFunction R (α i))
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi)
    (z : Fin 4 → ℤ × ℤ) (hz : z 0 = 0) :
    (φ 0).value 0 *
        (∑' y, jetTaylorSampling D k 1 (z 1) y *
          ((φ 1).directional (⟨((z 1).1 : ℝ), ((z 1).2 : ℝ)⟩ : ℂ)).latticeValue y) *
        (φ 2).latticeValue (z 2) * (φ 3).latticeValue (z 3) +
      (φ 0).value 0 * (φ 1).value 0 *
        (∑' y, jetTaylorSampling D k 1 (z 2) y *
          ((φ 2).directional (⟨((z 2).1 : ℝ), ((z 2).2 : ℝ)⟩ : ℂ)).latticeValue y) *
        (φ 3).latticeValue (z 3) +
      (φ 0).value 0 * (φ 1).value 0 * (φ 2).value 0 *
        (∑' y, jetTaylorSampling D k 1 (z 3) y *
          ((φ 3).directional (⟨((z 3).1 : ℝ), ((z 3).2 : ℝ)⟩ : ℂ)).latticeValue y) =
      (∏ i, (φ i).latticeValue (z i)) - ∏ i, (φ i).value 0 := by
  rw [(φ 1).sampled_taylor_first D k hd hR hchart,
    (φ 2).sampled_taylor_first D k hd hR hchart,
    (φ 3).sampled_taylor_first D k hd hR hchart]
  simp only [Fin.prod_univ_four, hz, JetLowFunction.latticeValue,
    Prod.fst_zero, Prod.snd_zero, Int.cast_zero,
    show (⟨0, 0⟩ : ℂ) = 0 from rfl]
  ring

/-- The two differences of the repeated-label case are exact sampled derivative rows, even for
independent low functions at the repeated label. -/
theorem JetLowFunction.sampled_pauli_difference {R : ℝ} {α : Fin 4}
    (φ ψ : JetLowFunction R α) (D : InfraredShellData) (k : ℕ)
    (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi)
    (z : ℤ × ℤ) :
    φ.value 0 *
        (∑' y, jetTaylorSampling D k 1 z y *
          (ψ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).latticeValue y) -
      (∑' y, jetTaylorSampling D k 1 z y *
        (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).latticeValue y) * ψ.value 0 =
      φ.value 0 * ψ.latticeValue z - φ.latticeValue z * ψ.value 0 := by
  rw [ψ.sampled_taylor_first D k hd hR hchart,
    φ.sampled_taylor_first D k hd hR hchart]
  ring

/-- The statement at a freely translated anchor. Only the sampling row uses
relative coordinates; the actual field keeps its unpinned argument. -/
theorem JetLowFunction.sampled_taylor_first_at {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (D : InfraredShellData) (k : ℕ)
    (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi)
    (x : ℂ) (z : ℤ × ℤ) :
    (∑' y : ℤ × ℤ, jetTaylorSampling D k 1 z y *
      (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value
        (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ))) =
      φ.value (x + (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)) - φ.value x := by
  simpa only [translate_directional, latticeValue, translate_value, add_zero]
    using (φ.translate x).sampled_taylor_first D k hd hR hchart z

/-- The quadratic case at a freely translated anchor, with both directional jets acting
on the actual low field. -/
theorem JetLowFunction.sampled_taylor_second_at {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (D : InfraredShellData) (k : ℕ)
    (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi)
    (x : ℂ) (z : ℤ × ℤ) :
    (∑' y : ℤ × ℤ, jetTaylorSampling D k 2 z y *
      ((φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).directional
        (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value
          (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ))) =
      φ.value (x + (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)) - φ.value x -
        (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value x := by
  simpa only [translate_directional, latticeValue, translate_value, add_zero]
    using (φ.translate x).sampled_taylor_second D k hd hR hchart z

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetLowFunction.sampled_taylor_first`

```lean
theorem JetLowFunction.sampled_taylor_first {R: ℝ} {α : Fin 4}
 (φ : JetLowFunction R α) (D: InfraredShellData) (k: ℕ)
 (hd: JetSamplingKernel.Valid D k)
 (hR: R ≤ JetSamplingKernel.plateau D k) (hchart: R ≤ Real.pi)
 (z: ℤ × ℤ):
 (∑' y: ℤ × ℤ, jetTaylorSampling D k 1 z y *
 (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).latticeValue y) =
 φ.latticeValue z - φ.value 0
```

Quantifiers: every displayed binder, in its displayed order.
Low carrier: `φ` (and `ψ` when present) has support radius `R`; the quartic clause uses the displayed four actual low fields.
Sampling scale: `D,k,hd`; plateau and no-alias bounds: `hR,hchart`.
Positions: `z` is arbitrary; `hz` fixes the relative quartic anchor, while `x` is the arbitrary translated anchor when present.
Conclusion: the entire proposition after the final binder colon.

### `JetLowFunction.sampled_taylor_second`

```lean
theorem JetLowFunction.sampled_taylor_second {R: ℝ} {α : Fin 4}
 (φ : JetLowFunction R α) (D: InfraredShellData) (k: ℕ)
 (hd: JetSamplingKernel.Valid D k)
 (hR: R ≤ JetSamplingKernel.plateau D k) (hchart: R ≤ Real.pi)
 (z: ℤ × ℤ):
 (∑' y: ℤ × ℤ, jetTaylorSampling D k 2 z y *
 ((φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).directional
 (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).latticeValue y) =
 φ.latticeValue z - φ.value 0 -
 (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value 0
```

Quantifiers: every displayed binder, in its displayed order.
Low carrier: `φ` (and `ψ` when present) has support radius `R`; the quartic clause uses the displayed four actual low fields.
Sampling scale: `D,k,hd`; plateau and no-alias bounds: `hR,hchart`.
Positions: `z` is arbitrary; `hz` fixes the relative quartic anchor, while `x` is the arbitrary translated anchor when present.
Conclusion: the entire proposition after the final binder colon.

### `jetLowQuartic_sampled_telescope`

```lean
theorem jetLowQuartic_sampled_telescope {R: ℝ} (α : Fin 4 → Fin 4)
 (φ : (i: Fin 4) → JetLowFunction R (α i))
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (hR: R ≤ JetSamplingKernel.plateau D k) (hchart: R ≤ Real.pi)
 (z: Fin 4 → ℤ × ℤ) (hz: z 0 = 0):
 (φ 0).value 0 *
 (∑' y, jetTaylorSampling D k 1 (z 1) y *
 ((φ 1).directional (⟨((z 1).1 : ℝ), ((z 1).2 : ℝ)⟩ : ℂ)).latticeValue y) *
 (φ 2).latticeValue (z 2) * (φ 3).latticeValue (z 3) +
 (φ 0).value 0 * (φ 1).value 0 *
 (∑' y, jetTaylorSampling D k 1 (z 2) y *
 ((φ 2).directional (⟨((z 2).1 : ℝ), ((z 2).2 : ℝ)⟩ : ℂ)).latticeValue y) *
 (φ 3).latticeValue (z 3) +
 (φ 0).value 0 * (φ 1).value 0 * (φ 2).value 0 *
 (∑' y, jetTaylorSampling D k 1 (z 3) y *
 ((φ 3).directional (⟨((z 3).1 : ℝ), ((z 3).2 : ℝ)⟩ : ℂ)).latticeValue y) =
 (∏ i, (φ i).latticeValue (z i)) - ∏ i, (φ i).value 0
```

Quantifiers: every displayed binder, in its displayed order.
Low carrier: `φ` (and `ψ` when present) has support radius `R`; the quartic clause uses the displayed four actual low fields.
Sampling scale: `D,k,hd`; plateau and no-alias bounds: `hR,hchart`.
Positions: `z` is arbitrary; `hz` fixes the relative quartic anchor, while `x` is the arbitrary translated anchor when present.
Conclusion: the entire proposition after the final binder colon.

### `JetLowFunction.sampled_pauli_difference`

```lean
theorem JetLowFunction.sampled_pauli_difference {R: ℝ} {α : Fin 4}
 (φ ψ : JetLowFunction R α) (D: InfraredShellData) (k: ℕ)
 (hd: JetSamplingKernel.Valid D k)
 (hR: R ≤ JetSamplingKernel.plateau D k) (hchart: R ≤ Real.pi)
 (z: ℤ × ℤ):
 φ.value 0 *
 (∑' y, jetTaylorSampling D k 1 z y *
 (ψ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).latticeValue y) -
 (∑' y, jetTaylorSampling D k 1 z y *
 (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).latticeValue y) * ψ.value 0 =
 φ.value 0 * ψ.latticeValue z - φ.latticeValue z * ψ.value 0
```

Quantifiers: every displayed binder, in its displayed order.
Low carrier: `φ` (and `ψ` when present) has support radius `R`; the quartic clause uses the displayed four actual low fields.
Sampling scale: `D,k,hd`; plateau and no-alias bounds: `hR,hchart`.
Positions: `z` is arbitrary; `hz` fixes the relative quartic anchor, while `x` is the arbitrary translated anchor when present.
Conclusion: the entire proposition after the final binder colon.

### `JetLowFunction.sampled_taylor_first_at`

```lean
theorem JetLowFunction.sampled_taylor_first_at {R: ℝ} {α : Fin 4}
 (φ : JetLowFunction R α) (D: InfraredShellData) (k: ℕ)
 (hd: JetSamplingKernel.Valid D k)
 (hR: R ≤ JetSamplingKernel.plateau D k) (hchart: R ≤ Real.pi)
 (x: ℂ) (z: ℤ × ℤ):
 (∑' y: ℤ × ℤ, jetTaylorSampling D k 1 z y *
 (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value
 (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ))) =
 φ.value (x + (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)) - φ.value x
```

Quantifiers: every displayed binder, in its displayed order.
Low carrier: `φ` (and `ψ` when present) has support radius `R`; the quartic clause uses the displayed four actual low fields.
Sampling scale: `D,k,hd`; plateau and no-alias bounds: `hR,hchart`.
Positions: `z` is arbitrary; `hz` fixes the relative quartic anchor, while `x` is the arbitrary translated anchor when present.
Conclusion: the entire proposition after the final binder colon.

### `JetLowFunction.sampled_taylor_second_at`

```lean
theorem JetLowFunction.sampled_taylor_second_at {R: ℝ} {α : Fin 4}
 (φ : JetLowFunction R α) (D: InfraredShellData) (k: ℕ)
 (hd: JetSamplingKernel.Valid D k)
 (hR: R ≤ JetSamplingKernel.plateau D k) (hchart: R ≤ Real.pi)
 (x: ℂ) (z: ℤ × ℤ):
 (∑' y: ℤ × ℤ, jetTaylorSampling D k 2 z y *
 ((φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).directional
 (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value
 (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ))) =
 φ.value (x + (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)) - φ.value x -
 (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value x
```

Quantifiers: every displayed binder, in its displayed order.
Low carrier: `φ` (and `ψ` when present) has support radius `R`; the quartic clause uses the displayed four actual low fields.
Sampling scale: `D,k,hd`; plateau and no-alias bounds: `hR,hchart`.
Positions: `z` is arbitrary; `hz` fixes the relative quartic anchor, while `x` is the arbitrary translated anchor when present.
Conclusion: the entire proposition after the final binder colon.
-/
