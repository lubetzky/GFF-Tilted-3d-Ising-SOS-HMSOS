-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuarticDirectionalAssembly
import Mathlib.Tactic

/-! # Complete quartic subtraction at every free anchor

All derivative labels, all telescope terms and
both infinite position indices of the actual trimming coefficient are
assembled. The ordered diagonal remains for the exterior step.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The full finite-jet quartic coefficient pairing equals its sampled
telescope remainder, before any exterior projection or norm. -/
theorem JetKernel.FiniteAt.quarticTrimCoefficient_pairing_eq_sampled_remainder
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (α : Fin 4 → Fin 4) (φ : (i : Fin 4) → JetLowFunction R (α i))
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k) (b : ℂ) :
    (∑ m : Fin 4 → JetMultiIndex, ∑' x : RGAnchoredPositionTuple 3,
      K.quarticTrimCoefficient D k (fun i => (α i, m i)) x.val * jetTranslatedJetProduct φ m b x.val) =
      ∑' z : RGAnchoredPositionTuple 3,
        K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val * jetQuarticSampledRemainder φ D k b z := by
  let A := fun z : RGAnchoredPositionTuple 3 => K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val
  let F := fun m (x : RGAnchoredPositionTuple 3) => jetTranslatedJetProduct φ m b x.val
  let M := fun m : Fin 4 → JetMultiIndex =>
    ∏ i, ∫ q, ‖((φ i).jet (m i)).density q‖ ∂((φ i).jet (m i)).spectralMeasure
  let T := fun (j : Fin 3) (e : Fin 2) (z : RGAnchoredPositionTuple 3) =>
    A z * jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
      ∑' y : ℤ × ℤ, jetTaylorSampling D k 1 (z.val j.succ) y * F (jetQuarticTaylorWord j e) (jetQuarticTaylorOutput z j y)
  have hF (m) (x) : ‖F m x‖ ≤ M m := jetTranslatedJetProduct_norm_le φ m b x.val
  have hMom (j : Fin 3) (e : Fin 2) : Summable (fun z =>
      ‖A z * jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e)‖) :=
    hK.quartic_monomial_summable hκ hρ hs _ j.succ _
  have hT (j : Fin 3) (e : Fin 2) : Summable (T j e) :=
    (jetQuarticTaylorTerm_input_pairing_summable_norm D k hd A j e (hMom j e)
      (F (jetQuarticTaylorWord j e)) (M (jetQuarticTaylorWord j e)) (hF _)).of_norm
  have hcol (z : RGAnchoredPositionTuple 3) :
      (∑ j : Fin 3, ∑ e : Fin 2, T j e z) = A z * jetQuarticSampledRemainder φ D k b z := by
    rw [← jetQuartic_coordinate_rows_eq_sampled_remainder φ D k hd b z, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    dsimp only [T, F]
    ring
  rw [hK.quarticTrimCoefficient_pairing hκ hρ hs α φ D k hd b]
  change (∑ j : Fin 3, ∑ e : Fin 2, ∑' z : RGAnchoredPositionTuple 3, T j e z) = _
  calc
    _ = ∑' z : RGAnchoredPositionTuple 3, ∑ j : Fin 3, ∑ e : Fin 2, T j e z := by
      rw [Summable.tsum_finsetSum (fun j _ => summable_sum (fun e _ => hT j e))]
      apply Finset.sum_congr rfl
      intro j _
      exact (Summable.tsum_finsetSum (fun e _ => hT j e)).symm
    _ = _ := by simp only [hcol, A]

/-- The actual quartic coefficient satisfies the complete ordered
subtraction at every free anchor and on every flavor word. -/
theorem JetKernel.FiniteAt.quarticTrimCoefficient_pinned_subtraction
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (α : Fin 4 → Fin 4) (φ : (i : Fin 4) → JetLowFunction R (α i))
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi) (b : ℂ) :
    (∑ m : Fin 4 → JetMultiIndex, ∑' x : RGAnchoredPositionTuple 3,
      K.quarticTrimCoefficient D k (fun i => (α i, m i)) x.val * jetTranslatedJetProduct φ m b x.val) =
      (∑' z : RGAnchoredPositionTuple 3,
        K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val *
          ∏ i, (φ i).value (b + (⟨((z.val i).1 : ℝ), ((z.val i).2 : ℝ)⟩ : ℂ))) -
            K.symbol 3 α 0 * ∏ i, (φ i).value b := by
  rw [hK.quarticTrimCoefficient_pairing_eq_sampled_remainder hκ hρ hs α φ D k hd b]
  exact hK.quartic_sampled_subtraction_symbol hκ.le hρ hs α φ D k hd hR hchart b

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernel.FiniteAt.quarticTrimCoefficient_pairing_eq_sampled_remainder`

```lean
theorem JetKernel.FiniteAt.quarticTrimCoefficient_pairing_eq_sampled_remainder
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s R: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (α : Fin 4 → Fin 4) (φ : (i: Fin 4) → JetLowFunction R (α i))
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k) (b: ℂ):
 (∑ m: Fin 4 → JetMultiIndex, ∑' x: RGAnchoredPositionTuple 3,
 K.quarticTrimCoefficient D k (fun i => (α i, m i)) x.val * jetTranslatedJetProduct φ m b x.val) =
 ∑' z: RGAnchoredPositionTuple 3,
 K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val * jetQuarticSampledRemainder φ D k b z
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.FiniteAt.quarticTrimCoefficient_pinned_subtraction`

```lean
theorem JetKernel.FiniteAt.quarticTrimCoefficient_pinned_subtraction
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s R: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (α : Fin 4 → Fin 4) (φ : (i: Fin 4) → JetLowFunction R (α i))
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (hR: R ≤ JetSamplingKernel.plateau D k) (hchart: R ≤ Real.pi) (b: ℂ):
 (∑ m: Fin 4 → JetMultiIndex, ∑' x: RGAnchoredPositionTuple 3,
 K.quarticTrimCoefficient D k (fun i => (α i, m i)) x.val * jetTranslatedJetProduct φ m b x.val) =
 (∑' z: RGAnchoredPositionTuple 3,
 K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val *
 ∏ i, (φ i).value (b + (⟨((z.val i).1 : ℝ), ((z.val i).2 : ℝ)⟩ : ℂ))) -
 K.symbol 3 α 0 * ∏ i, (φ i).value b
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
