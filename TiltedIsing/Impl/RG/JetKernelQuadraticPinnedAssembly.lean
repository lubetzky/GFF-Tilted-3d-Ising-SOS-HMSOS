-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuadraticRowSubtraction
public import TiltedIsing.Impl.RG.JetKernelQuadraticReversal
import Mathlib.Tactic

/-! # Every admitted quadratic input row at a free anchor
 The finite derivative-word assembly retains
all five low input words, before the global summation by parts.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The admitted input derivative words are exactly the zero word and
one coordinate derivative on either occurrence, with multiplicity one. -/
theorem jetQuadratic_low_word_sum (F : (Fin 2 → JetMultiIndex) → ℂ) :
    (∑ b : Fin 2 → JetMultiIndex, if (∑ i, (b i).order) < 2 then F b else 0) =
      F ![JetMultiIndex.zero,JetMultiIndex.zero] +
      F ![JetMultiIndex.unit 0,JetMultiIndex.zero] +
      F ![JetMultiIndex.unit 1,JetMultiIndex.zero] +
      F ![JetMultiIndex.zero,JetMultiIndex.unit 0] +
      F ![JetMultiIndex.zero,JetMultiIndex.unit 1] := by
  let S : Finset (Fin 2 → JetMultiIndex) :=
    {![JetMultiIndex.zero,JetMultiIndex.zero],
      ![JetMultiIndex.unit 0,JetMultiIndex.zero],
      ![JetMultiIndex.unit 1,JetMultiIndex.zero],
      ![JetMultiIndex.zero,JetMultiIndex.unit 0],
      ![JetMultiIndex.zero,JetMultiIndex.unit 1]}
  have hS : Finset.univ.filter (fun b : Fin 2 → JetMultiIndex => (∑ i, (b i).order) < 2) = S := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hb
      exact jetQuadratic_derivative_word_cases b (by simpa only [Fin.sum_univ_two] using Nat.le_of_lt_succ hb)
    · intro hb
      rcases hb with rfl | rfl | rfl | rfl | rfl <;>
        norm_num [Fin.sum_univ_two, JetMultiIndex.order, JetMultiIndex.zero, JetMultiIndex.unit]
  rw [← Finset.sum_filter, hS]
  simp only [S]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- Pairing the complete constructed coefficient is exactly the finite
sum of the original low input rows with their constant and affine
Taylor terms removed. No local-readout replacement is assumed. -/
theorem JetKernel.FiniteAt.quadraticTrimCoefficient_pinned_rows
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (α : Fin 2 → Fin 4) (φ : (i : Fin 2) → JetLowFunction R (α i))
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi) (x : ℂ) :
    (∑ m : Fin 2 → JetMultiIndex, ∑' z : RGAnchoredPositionTuple 1,
      K.quadraticTrimCoefficient D k (fun i => (α i,m i)) (z.val 1) *
        jetTranslatedJetProduct φ m x z.val) =
    ∑ b : Fin 2 → JetMultiIndex, if (∑ i, (b i).order) < 2 then
      ((φ 0).jet (b 0)).value x *
        ((∑' z : ℤ × ℤ, K.value 2 (fun i => (α i,b i)) ![0,z] *
            ((φ 1).jet (b 1)).value (x + (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ))) -
          (∑' z : ℤ × ℤ, K.value 2 (fun i => (α i,b i)) ![0,z]) * ((φ 1).jet (b 1)).value x -
          (if (∑ i, (b i).order) = 0 then
            ∑' z : ℤ × ℤ, K.value 2 (fun i => (α i,b i)) ![0,z] *
              (((φ 1).jet (b 1)).directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value x else 0)) else 0 := by
  let F := fun (m : Fin 2 → JetMultiIndex) (y : ℤ × ℤ) => jetTranslatedJetProduct φ m x ![0,y]
  let M := fun (m : Fin 2 → JetMultiIndex) =>
    ∏ i, ∫ q, ‖((φ i).jet (m i)).density q‖ ∂((φ i).jet (m i)).spectralMeasure
  have hM (m) : 0 ≤ M m := Finset.prod_nonneg (fun i _ => integral_nonneg (fun _ => norm_nonneg _))
  have hF (m) (y) : ‖F m y‖ ≤ M m := jetTranslatedJetProduct_norm_le φ m x ![0,y]
  have he (m : Fin 2 → JetMultiIndex) :
      (∑' z : RGAnchoredPositionTuple 1,
        K.quadraticTrimCoefficient D k (fun i => (α i,m i)) (z.val 1) *
          jetTranslatedJetProduct φ m x z.val) =
      ∑' y : ℤ × ℤ, K.quadraticTrimCoefficient D k (fun i => (α i,m i)) y * F m y :=
    (jetQuadraticRelativeEquiv.symm.tsum_eq (fun z =>
      K.quadraticTrimCoefficient D k (fun i => (α i,m i)) (z.val 1) *
        jetTranslatedJetProduct φ m x z.val)).symm
  simp_rw [he]
  rw [hK.quadraticTrimCoefficient_pairing_rows hκ hρ hs α D k hd F M hM hF]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : (∑ i, (b i).order) < 2
  · simp only [dif_pos hb, if_pos hb]
    exact hK.quadraticTaylor_input_word_subtraction hκ hρ hs α φ b hb D k hd hR hchart x
  · simp only [dif_neg hb, if_neg hb]

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetQuadratic_low_word_sum`

```lean
theorem jetQuadratic_low_word_sum (F: (Fin 2 → JetMultiIndex) → ℂ):
 (∑ b: Fin 2 → JetMultiIndex, if (∑ i, (b i).order) < 2 then F b else 0) =
 F ![JetMultiIndex.zero,JetMultiIndex.zero] +
 F ![JetMultiIndex.unit 0,JetMultiIndex.zero] +
 F ![JetMultiIndex.unit 1,JetMultiIndex.zero] +
 F ![JetMultiIndex.zero,JetMultiIndex.unit 0] +
 F ![JetMultiIndex.zero,JetMultiIndex.unit 1]
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.FiniteAt.quadraticTrimCoefficient_pinned_rows`

```lean
theorem JetKernel.FiniteAt.quadraticTrimCoefficient_pinned_rows
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s R: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (α : Fin 2 → Fin 4) (φ : (i: Fin 2) → JetLowFunction R (α i))
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (hR: R ≤ JetSamplingKernel.plateau D k) (hchart: R ≤ Real.pi) (x: ℂ):
 (∑ m: Fin 2 → JetMultiIndex, ∑' z: RGAnchoredPositionTuple 1,
 K.quadraticTrimCoefficient D k (fun i => (α i,m i)) (z.val 1) *
 jetTranslatedJetProduct φ m x z.val) =
 ∑ b: Fin 2 → JetMultiIndex, if (∑ i, (b i).order) < 2 then
 ((φ 0).jet (b 0)).value x *
 ((∑' z: ℤ × ℤ, K.value 2 (fun i => (α i,b i)) ![0,z] *
 ((φ 1).jet (b 1)).value (x + (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ))) -
 (∑' z: ℤ × ℤ, K.value 2 (fun i => (α i,b i)) ![0,z]) * ((φ 1).jet (b 1)).value x -
 (if (∑ i, (b i).order) = 0 then
 ∑' z: ℤ × ℤ, K.value 2 (fun i => (α i,b i)) ![0,z] *
 (((φ 1).jet (b 1)).directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value x else 0)) else 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
