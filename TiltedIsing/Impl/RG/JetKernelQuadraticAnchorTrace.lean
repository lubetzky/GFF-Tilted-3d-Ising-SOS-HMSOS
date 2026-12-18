-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuadraticRemovedRows
public import TiltedIsing.Impl.RG.JetKernelOrderedTraceLinearTransfer
import Mathlib.Tactic

/-! # Summation of the exact quadratic subtraction defect
 A total product derivative has zero complete
anchor trace. Either occurrence may supply the actual summable low field.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Product differentiation sums to zero when either actual occurrence
supplies summability for its coordinate jets. -/
theorem JetLowFunction.summationByParts_either
    {R : ℝ} {α β : Fin 4} (φ : JetLowFunction R α) (ψ : JetLowFunction R β)
    (hR : 0 < R) (hRπ : R < Real.pi)
    (h : (∀ m, Summable (fun x : ℤ × ℤ => ‖(φ.jet m).latticeValue x‖)) ∨
      (∀ m, Summable (fun x : ℤ × ℤ => ‖(ψ.jet m).latticeValue x‖))) (e : Fin 2) :
    HasSum (fun x : ℤ × ℤ =>
      (φ.jet (JetMultiIndex.unit e)).latticeValue x * ψ.latticeValue x +
        φ.latticeValue x * (ψ.jet (JetMultiIndex.unit e)).latticeValue x) 0 := by
  rcases h with h | h
  · exact φ.summationByParts_general ψ hR hRπ (by simpa only [φ.jet_zero] using h JetMultiIndex.zero) e (h _)
  · have hh := ψ.summationByParts_general φ hR hRπ
      (by simpa only [ψ.jet_zero] using h JetMultiIndex.zero) e (h _)
    convert hh using 1
    funext x
    ring

/-- A finite weighted sum of the genuine product derivatives still has
zero anchor trace, with its literal complex kernel coefficients. -/
theorem jetQuadratic_weighted_parts_hasSum
    {R : ℝ} {α : Fin 2 → Fin 4} (φ : (i : Fin 2) → JetLowFunction R (α i))
    (hparts : ∀ e : Fin 2, HasSum (fun x : ℤ × ℤ =>
      ((φ 0).jet (JetMultiIndex.unit e)).latticeValue x * (φ 1).latticeValue x +
        (φ 0).latticeValue x * ((φ 1).jet (JetMultiIndex.unit e)).latticeValue x) 0)
    (c : Fin 2 → ℂ) :
    HasSum (fun x : ℤ × ℤ => -∑ e : Fin 2, c e *
      (((φ 0).jet (JetMultiIndex.unit e)).latticeValue x * (φ 1).latticeValue x +
        (φ 0).latticeValue x * ((φ 1).jet (JetMultiIndex.unit e)).latticeValue x)) 0 := by
  simpa only [Fin.sum_univ_two, mul_zero, zero_add, neg_zero] using
    (((hparts 0).mul_left (c 0)).add ((hparts 1).mul_left (c 1))).neg

/-- A convergent actual subtraction defect with zero total sum gives
the exact subtraction of the complete three anchor traces. -/
theorem jetQuadratic_trace_sub_of_defect
    (F G L : ℤ × ℤ → ℂ) (hF : Summable F) (hG : Summable G) (hL : Summable L)
    (hD : HasSum (fun x => F x - G x + L x) 0) :
    (∑' x, F x) = (∑' x, G x) - ∑' x, L x := by
  have hh := hD.tsum_eq
  rw [(hF.sub hG).tsum_add hL, hF.tsum_sub hG] at hh
  linear_combination hh

/-- Canonical quadratic subtraction on the complete anchor trace.
The hypotheses on the three traces are supplied by their actual full
coefficient absolute sums in the exterior assembly. -/
theorem JetKernel.FiniteAt.quadratic_canonical_anchor_subtraction_of_parts
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (w : Fin 2) (φ : (i : Fin 2) → JetLowFunction R (jetQuadraticLabels w i))
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi)
    (hparts : ∀ e : Fin 2, HasSum (fun x : ℤ × ℤ =>
      ((φ 0).jet (JetMultiIndex.unit e)).latticeValue x * (φ 1).latticeValue x +
        (φ 0).latticeValue x * ((φ 1).jet (JetMultiIndex.unit e)).latticeValue x) 0)
    (hF : Summable (fun x : ℤ × ℤ => K.quadraticTaylorPairing D k (jetQuadraticLabels w) φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ)))
    (hG : Summable (fun x : ℤ × ℤ => K.quadraticLowInputPairing (jetQuadraticLabels w) φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ)))
    (hL : Summable (fun x : ℤ × ℤ =>
      (JetKernel.localize p (infraredScale D k) (K.localReadout (infraredScale D k))).quadraticPinnedPairing
        (jetQuadraticLabels w) φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ))) :
    (∑' x : ℤ × ℤ, K.quadraticTaylorPairing D k (jetQuadraticLabels w) φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ)) =
    (∑' x : ℤ × ℤ, K.quadraticLowInputPairing (jetQuadraticLabels w) φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ)) -
    ∑' x : ℤ × ℤ,
      (JetKernel.localize p (infraredScale D k) (K.localReadout (infraredScale D k))).quadraticPinnedPairing
        (jetQuadraticLabels w) φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ) := by
  apply jetQuadratic_trace_sub_of_defect _ _ _ hF hG hL
  have hh := jetQuadratic_weighted_parts_hasSum φ hparts (fun e =>
    ∑' z : ℤ × ℤ, K.value 2 ![(jetBlackLabel w,JetMultiIndex.unit e),
      (jetWhiteLabel w,JetMultiIndex.zero)] ![0,z])
  convert hh using 1
  funext x
  exact hK.quadratic_canonical_subtraction_defect hκ hρ hs w φ D k hd hR hchart _

/-- Reverse quadratic subtraction on the complete anchor trace. -/
theorem JetKernel.FiniteAt.quadratic_reverse_anchor_subtraction_of_parts
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (w : Fin 2) (φ : (i : Fin 2) → JetLowFunction R ((![jetWhiteLabel w,jetBlackLabel w] : Fin 2 → Fin 4) i))
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi)
    (hparts : ∀ e : Fin 2, HasSum (fun x : ℤ × ℤ =>
      ((φ 0).jet (JetMultiIndex.unit e)).latticeValue x * (φ 1).latticeValue x +
        (φ 0).latticeValue x * ((φ 1).jet (JetMultiIndex.unit e)).latticeValue x) 0)
    (hF : Summable (fun x : ℤ × ℤ => K.quadraticTaylorPairing D k ![jetWhiteLabel w,jetBlackLabel w] φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ)))
    (hG : Summable (fun x : ℤ × ℤ => K.quadraticLowInputPairing ![jetWhiteLabel w,jetBlackLabel w] φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ)))
    (hL : Summable (fun x : ℤ × ℤ =>
      (JetKernel.localize p (infraredScale D k) (K.localReadout (infraredScale D k))).quadraticPinnedPairing
        ![jetWhiteLabel w,jetBlackLabel w] φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ))) :
    (∑' x : ℤ × ℤ, K.quadraticTaylorPairing D k ![jetWhiteLabel w,jetBlackLabel w] φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ)) =
    (∑' x : ℤ × ℤ, K.quadraticLowInputPairing ![jetWhiteLabel w,jetBlackLabel w] φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ)) -
    ∑' x : ℤ × ℤ,
      (JetKernel.localize p (infraredScale D k) (K.localReadout (infraredScale D k))).quadraticPinnedPairing
        ![jetWhiteLabel w,jetBlackLabel w] φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ) := by
  apply jetQuadratic_trace_sub_of_defect _ _ _ hF hG hL
  have hh := jetQuadratic_weighted_parts_hasSum φ hparts (fun e =>
    (∑' z : ℤ × ℤ, K.value 2 ![(jetWhiteLabel w,JetMultiIndex.zero),
      (jetBlackLabel w,JetMultiIndex.zero)] ![0,z] *
        (jetMomentumCoordinate (rgIntegerDisplacement z) e : ℂ)) +
      (∑' z : ℤ × ℤ, K.value 2 ![(jetWhiteLabel w,JetMultiIndex.zero),
        (jetBlackLabel w,JetMultiIndex.unit e)] ![0,z]))
  convert hh using 1
  funext x
  exact hK.quadratic_reverse_subtraction_defect hκ hρ hs w φ D k hd hR hchart _

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetLowFunction.summationByParts_either`

```lean
theorem JetLowFunction.summationByParts_either
 {R: ℝ} {α β : Fin 4} (φ : JetLowFunction R α) (ψ : JetLowFunction R β)
 (hR: 0 < R) (hRπ : R < Real.pi)
 (h: (∀ m, Summable (fun x: ℤ × ℤ => ‖(φ.jet m).latticeValue x‖)) ∨
 (∀ m, Summable (fun x: ℤ × ℤ => ‖(ψ.jet m).latticeValue x‖))) (e: Fin 2):
 HasSum (fun x: ℤ × ℤ =>
 (φ.jet (JetMultiIndex.unit e)).latticeValue x * ψ.latticeValue x +
 φ.latticeValue x * (ψ.jet (JetMultiIndex.unit e)).latticeValue x) 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetQuadratic_weighted_parts_hasSum`

```lean
theorem jetQuadratic_weighted_parts_hasSum
 {R: ℝ} {α : Fin 2 → Fin 4} (φ : (i: Fin 2) → JetLowFunction R (α i))
 (hparts: ∀ e: Fin 2, HasSum (fun x: ℤ × ℤ =>
 ((φ 0).jet (JetMultiIndex.unit e)).latticeValue x * (φ 1).latticeValue x +
 (φ 0).latticeValue x * ((φ 1).jet (JetMultiIndex.unit e)).latticeValue x) 0)
 (c: Fin 2 → ℂ):
 HasSum (fun x: ℤ × ℤ => -∑ e: Fin 2, c e *
 (((φ 0).jet (JetMultiIndex.unit e)).latticeValue x * (φ 1).latticeValue x +
 (φ 0).latticeValue x * ((φ 1).jet (JetMultiIndex.unit e)).latticeValue x)) 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetQuadratic_trace_sub_of_defect`

```lean
theorem jetQuadratic_trace_sub_of_defect
 (F G L: ℤ × ℤ → ℂ) (hF: Summable F) (hG: Summable G) (hL: Summable L)
 (hD: HasSum (fun x => F x - G x + L x) 0):
 (∑' x, F x) = (∑' x, G x) - ∑' x, L x
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.FiniteAt.quadratic_canonical_anchor_subtraction_of_parts`

```lean
theorem JetKernel.FiniteAt.quadratic_canonical_anchor_subtraction_of_parts
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s R: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (w: Fin 2) (φ : (i: Fin 2) → JetLowFunction R (jetQuadraticLabels w i))
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (hR: R ≤ JetSamplingKernel.plateau D k) (hchart: R ≤ Real.pi)
 (hparts: ∀ e: Fin 2, HasSum (fun x: ℤ × ℤ =>
 ((φ 0).jet (JetMultiIndex.unit e)).latticeValue x * (φ 1).latticeValue x +
 (φ 0).latticeValue x * ((φ 1).jet (JetMultiIndex.unit e)).latticeValue x) 0)
 (hF: Summable (fun x: ℤ × ℤ => K.quadraticTaylorPairing D k (jetQuadraticLabels w) φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ)))
 (hG: Summable (fun x: ℤ × ℤ => K.quadraticLowInputPairing (jetQuadraticLabels w) φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ)))
 (hL: Summable (fun x: ℤ × ℤ =>
 (JetKernel.localize p (infraredScale D k) (K.localReadout (infraredScale D k))).quadraticPinnedPairing
 (jetQuadraticLabels w) φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ))):
 (∑' x: ℤ × ℤ, K.quadraticTaylorPairing D k (jetQuadraticLabels w) φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ)) =
 (∑' x: ℤ × ℤ, K.quadraticLowInputPairing (jetQuadraticLabels w) φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ)) -
 ∑' x: ℤ × ℤ,
 (JetKernel.localize p (infraredScale D k) (K.localReadout (infraredScale D k))).quadraticPinnedPairing
 (jetQuadraticLabels w) φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.FiniteAt.quadratic_reverse_anchor_subtraction_of_parts`

```lean
theorem JetKernel.FiniteAt.quadratic_reverse_anchor_subtraction_of_parts
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s R: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (w: Fin 2) (φ : (i: Fin 2) → JetLowFunction R ((![jetWhiteLabel w,jetBlackLabel w]: Fin 2 → Fin 4) i))
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (hR: R ≤ JetSamplingKernel.plateau D k) (hchart: R ≤ Real.pi)
 (hparts: ∀ e: Fin 2, HasSum (fun x: ℤ × ℤ =>
 ((φ 0).jet (JetMultiIndex.unit e)).latticeValue x * (φ 1).latticeValue x +
 (φ 0).latticeValue x * ((φ 1).jet (JetMultiIndex.unit e)).latticeValue x) 0)
 (hF: Summable (fun x: ℤ × ℤ => K.quadraticTaylorPairing D k ![jetWhiteLabel w,jetBlackLabel w] φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ)))
 (hG: Summable (fun x: ℤ × ℤ => K.quadraticLowInputPairing ![jetWhiteLabel w,jetBlackLabel w] φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ)))
 (hL: Summable (fun x: ℤ × ℤ =>
 (JetKernel.localize p (infraredScale D k) (K.localReadout (infraredScale D k))).quadraticPinnedPairing
 ![jetWhiteLabel w,jetBlackLabel w] φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ))):
 (∑' x: ℤ × ℤ, K.quadraticTaylorPairing D k ![jetWhiteLabel w,jetBlackLabel w] φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ)) =
 (∑' x: ℤ × ℤ, K.quadraticLowInputPairing ![jetWhiteLabel w,jetBlackLabel w] φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ)) -
 ∑' x: ℤ × ℤ,
 (JetKernel.localize p (infraredScale D k) (K.localReadout (infraredScale D k))).quadraticPinnedPairing
 ![jetWhiteLabel w,jetBlackLabel w] φ (⟨(x.1:ℝ),(x.2:ℝ)⟩:ℂ)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
