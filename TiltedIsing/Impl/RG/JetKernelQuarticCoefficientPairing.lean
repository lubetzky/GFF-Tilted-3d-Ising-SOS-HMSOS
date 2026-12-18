-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuarticFiniteJetAssembly
public import TiltedIsing.Impl.RG.JetKernelTranslatedJetProduct
import Mathlib.Tactic

/-! # Complete derivative-word pairing of the actual quartic remainder

All output words and positions are assembled
before identifying the directional sampled telescope. Every exchange
uses the norm-derived absolute masses of the actual coefficients.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The complete output pairing is the six actual sampled telescope
rows, on every flavor word and at every translated anchor. -/
theorem JetKernel.FiniteAt.quarticTrimCoefficient_pairing
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (α : Fin 4 → Fin 4) (φ : (i : Fin 4) → JetLowFunction R (α i))
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k) (b : ℂ) :
    (∑ m : Fin 4 → JetMultiIndex, ∑' x : RGAnchoredPositionTuple 3,
      K.quarticTrimCoefficient D k (fun i => (α i, m i)) x.val * jetTranslatedJetProduct φ m b x.val) =
      ∑ j : Fin 3, ∑ e : Fin 2, ∑' z : RGAnchoredPositionTuple 3,
        K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val *
          jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
            ∑' y : ℤ × ℤ, jetTaylorSampling D k 1 (z.val j.succ) y *
              jetTranslatedJetProduct φ (jetQuarticTaylorWord j e) b (jetQuarticTaylorOutput z j y).val := by
  let A := fun z : RGAnchoredPositionTuple 3 => K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val
  let F := fun m (x : RGAnchoredPositionTuple 3) => jetTranslatedJetProduct φ m b x.val
  let M := fun m : Fin 4 → JetMultiIndex =>
    ∏ i, ∫ q, ‖((φ i).jet (m i)).density q‖ ∂((φ i).jet (m i)).spectralMeasure
  have hF (m) (x) : ‖F m x‖ ≤ M m := jetTranslatedJetProduct_norm_le φ m b x.val
  have hOut (m : Fin 4 → JetMultiIndex) : Summable (fun x : RGAnchoredPositionTuple 3 =>
      K.quarticTrimCoefficient D k (fun i => (α i, m i)) x.val * F m x) := by
    apply Summable.of_norm
    apply ((hK.quarticTrimCoefficient_summable_norm hκ hρ hs D k hd (fun i => (α i, m i))).mul_right (M m)).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hF m x) (norm_nonneg _)
  have hMom (j : Fin 3) (e : Fin 2) : Summable (fun z =>
      ‖A z * jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e)‖) :=
    hK.quartic_monomial_summable hκ hρ hs _ j.succ _
  have hTerm (j : Fin 3) (e : Fin 2) : Summable (fun x : RGAnchoredPositionTuple 3 =>
      jetQuarticTaylorTerm A D k j e x * F (jetQuarticTaylorWord j e) x) := by
    apply Summable.of_norm
    apply ((jetQuarticTaylorTerm_summable_norm D k hd A j e (hMom j e)).mul_right (M (jetQuarticTaylorWord j e))).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hF _ _) (norm_nonneg _)
  calc
    _ = ∑' x : RGAnchoredPositionTuple 3, ∑ m : Fin 4 → JetMultiIndex,
        K.quarticTrimCoefficient D k (fun i => (α i, m i)) x.val * F m x :=
      (Summable.tsum_finsetSum (fun m _ => hOut m)).symm
    _ = ∑' x : RGAnchoredPositionTuple 3, ∑ j : Fin 3, ∑ e : Fin 2,
        jetQuarticTaylorTerm A D k j e x * F (jetQuarticTaylorWord j e) x := by
      apply tsum_congr
      intro x
      exact K.quarticTrimCoefficient_finite_jet_sum D k α x (fun m => F m x)
    _ = ∑ j : Fin 3, ∑ e : Fin 2, ∑' x : RGAnchoredPositionTuple 3,
        jetQuarticTaylorTerm A D k j e x * F (jetQuarticTaylorWord j e) x := by
      rw [Summable.tsum_finsetSum (fun j _ => summable_sum (fun e _ => hTerm j e))]
      apply Finset.sum_congr rfl
      intro j _
      exact Summable.tsum_finsetSum (fun e _ => hTerm j e)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro e _
      exact jetQuarticTaylorTerm_pairing D k hd A j e (hMom j e)
        (F (jetQuarticTaylorWord j e)) (M (jetQuarticTaylorWord j e)) (hF _)

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernel.FiniteAt.quarticTrimCoefficient_pairing`

```lean
theorem JetKernel.FiniteAt.quarticTrimCoefficient_pairing
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s R: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (α : Fin 4 → Fin 4) (φ : (i: Fin 4) → JetLowFunction R (α i))
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k) (b: ℂ):
 (∑ m: Fin 4 → JetMultiIndex, ∑' x: RGAnchoredPositionTuple 3,
 K.quarticTrimCoefficient D k (fun i => (α i, m i)) x.val * jetTranslatedJetProduct φ m b x.val) =
 ∑ j: Fin 3, ∑ e: Fin 2, ∑' z: RGAnchoredPositionTuple 3,
 K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val *
 jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
 ∑' y: ℤ × ℤ, jetTaylorSampling D k 1 (z.val j.succ) y *
 jetTranslatedJetProduct φ (jetQuarticTaylorWord j e) b (jetQuarticTaylorOutput z j y).val
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
