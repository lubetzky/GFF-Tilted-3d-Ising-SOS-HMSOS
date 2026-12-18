-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSymbolJets
public import TiltedIsing.Impl.RG.JetKernelTaylorJetAssembly
public import TiltedIsing.Impl.RG.JetKernelSlopeReadoutBound
public import TiltedIsing.Impl.RG.JetKernelLowSummationByParts
import Mathlib.Tactic

/-! # Quadratic slope assembly with the actual first-leg contribution

§5.4.1 [`sec:infrared-scales`]. The source
slope is read from the full symbol. Its first-leg derivative enters
with the opposite sign from its second-leg derivative, as required
by summation by parts. The white local embedding remains +i v.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A quadratic derivative word of total order at most one has precisely
the zero word or one coordinate derivative on one of its two legs. -/
theorem jetQuadratic_derivative_word_cases (m : Fin 2 → JetMultiIndex)
    (hm : (m 0).order + (m 1).order ≤ 1) :
    m = ![JetMultiIndex.zero, JetMultiIndex.zero] ∨
    m = ![JetMultiIndex.unit 0, JetMultiIndex.zero] ∨
    m = ![JetMultiIndex.unit 1, JetMultiIndex.zero] ∨
    m = ![JetMultiIndex.zero, JetMultiIndex.unit 0] ∨
    m = ![JetMultiIndex.zero, JetMultiIndex.unit 1] := by
  have h0 : (m 0).order = 0 ∨ (m 0).order = 1 := by omega
  have h1 : (m 1).order = 0 ∨ (m 1).order = 1 := by omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · have h0 := (JetMultiIndex.order_eq_zero_iff (m 0)).mp h0
    have h1 := (JetMultiIndex.order_eq_zero_iff (m 1)).mp h1
    left
    funext i
    fin_cases i <;> simp [h0, h1]
  · have h0 := (JetMultiIndex.order_eq_zero_iff (m 0)).mp h0
    rcases (jetMultiIndex_order_one_iff (m 1)).mp h1 with h1 | h1
    · right; right; right; left
      funext i
      fin_cases i <;> simp [h0, h1]
    · right; right; right; right
      funext i
      fin_cases i <;> simp [h0, h1]
  · have h1 := (JetMultiIndex.order_eq_zero_iff (m 1)).mp h1
    rcases (jetMultiIndex_order_one_iff (m 0)).mp h0 with h0 | h0
    · right; left
      funext i
      fin_cases i <;> simp [h0, h1]
    · right; right; left
      funext i
      fin_cases i <;> simp [h0, h1]
  · omega

set_option backward.isDefEq.respectTransparency false in
/-- The full source slope consists of the zero-jet spatial moment and
both one-jet coefficient sums, before summation by parts is applied.
Finiteness of the original norm supplies every derivative-series premise. -/
theorem JetKernel.FiniteAt.localReadout_slope_eq_three_terms
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (w e : Fin 2) :
    (K.localReadout s).slope w e =
      -Complex.I * (∑' x : RGAnchoredPositionTuple 1,
        K.value 2 (jetQuadraticWord w JetMultiIndex.zero) x.val *
          (jetMomentumCoordinate (rgIntegerDisplacement (x.val 1)) e : ℂ)) +
      Complex.I * (∑' x : RGAnchoredPositionTuple 1,
        K.value 2 ![(jetBlackLabel w, JetMultiIndex.unit e),
          (jetWhiteLabel w, JetMultiIndex.zero)] x.val) -
      Complex.I * (∑' x : RGAnchoredPositionTuple 1,
        K.value 2 (jetQuadraticWord w (JetMultiIndex.unit e)) x.val) := by
  let α := jetQuadraticLabels w
  let q : Fin 2 → ℝ × ℝ := fun _ => jetMomentumBasis e
  let T := fun m : Fin 2 → JetMultiIndex =>
    ((∑' x : RGAnchoredPositionTuple 1,
        K.value 2 (fun i => (α i, m i)) x.val *
          (Complex.I * (jetFourierDirection α q x.val : ℂ))) *
        (0 : ℂ) ^ (∑ i, (m i).order) +
      (∑' x : RGAnchoredPositionTuple 1,
        K.value 2 (fun i => (α i, m i)) x.val) *
        ((∑ i, (m i).order : ℕ) : ℂ) *
        (0 : ℂ) ^ ((∑ i, (m i).order) - 1)) * jetWordMultiplier α m q
  have he : (K.localReadout s).slope w e = ∑ m, T m :=
    (K.symbolLine_hasDerivAt_zero 1 α q
      (fun m => hK.pinned_summable hκ.le hρ hs 0 (fun i => (α i, m i)))
      (fun m => hK.fourier_moment_summable hκ hρ hs 0 (fun i => (α i, m i)) q)).deriv
  let S : Finset (Fin 2 → JetMultiIndex) :=
    {![JetMultiIndex.zero, JetMultiIndex.zero],
      ![JetMultiIndex.unit e, JetMultiIndex.zero],
      ![JetMultiIndex.zero, JetMultiIndex.unit e]}
  have hsupport (m : Fin 2 → JetMultiIndex) (_ : m ∈ Finset.univ) (hm : m ∉ S) :
      T m = 0 := by
    by_cases hd : (m 0).order + (m 1).order ≤ 1
    · rcases jetQuadratic_derivative_word_cases m hd with rfl | rfl | rfl | rfl | rfl
      all_goals
        fin_cases e <;> solve
        | exfalso; apply hm; simp [S]
        | simp [T, q, JetMultiIndex.order, JetMultiIndex.zero,
            JetMultiIndex.unit, jetWordMultiplier, jetLegMultiplier,
            jetMomentumBasis, jetMomentumCoordinate]
    · have h0 : (∑ i, (m i).order) ≠ 0 := by rw [Fin.sum_univ_two]; omega
      have h1 : (∑ i, (m i).order) - 1 ≠ 0 := by rw [Fin.sum_univ_two]; omega
      simp only [T, zero_pow h0, zero_pow h1, mul_zero, zero_add, zero_mul]
  rw [he, ← Finset.sum_subset (Finset.subset_univ S) hsupport]
  have hunit : JetMultiIndex.unit e ≠ JetMultiIndex.zero := by
    intro h
    have hh := congrArg (fun m : JetMultiIndex => m.val e) h
    simp [JetMultiIndex.unit, JetMultiIndex.zero] at hh
  have h01 : (![JetMultiIndex.zero, JetMultiIndex.zero] : Fin 2 → JetMultiIndex) ≠
      ![JetMultiIndex.unit e, JetMultiIndex.zero] := by
    intro h
    exact hunit (congrFun h 0).symm
  have h02 : (![JetMultiIndex.zero, JetMultiIndex.zero] : Fin 2 → JetMultiIndex) ≠
      ![JetMultiIndex.zero, JetMultiIndex.unit e] := by
    intro h
    exact hunit (congrFun h 1).symm
  have h12 : (![JetMultiIndex.unit e, JetMultiIndex.zero] : Fin 2 → JetMultiIndex) ≠
      ![JetMultiIndex.zero, JetMultiIndex.unit e] := by
    intro h
    exact hunit (congrFun h 0)
  change (∑ m ∈ {![JetMultiIndex.zero, JetMultiIndex.zero],
    ![JetMultiIndex.unit e, JetMultiIndex.zero],
    ![JetMultiIndex.zero, JetMultiIndex.unit e]}, T m) = _
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
  have hphase (x : RGAnchoredPositionTuple 1) :
      jetFourierDirection α q x.val =
        -jetMomentumCoordinate (rgIntegerDisplacement (x.val 1)) e := by
    have hx := x.property
    fin_cases w <;> fin_cases e <;>
      simp [α, q, jetFourierDirection, jetQuadraticLabels, jetBlackLabel, jetWhiteLabel,
        jetLabelSign, jetMomentumBasis, jetMomentumCoordinate, momentumPairing,
        sourceMomentumDot, rgIntegerDisplacement, hx]
  have hword (m : Fin 2 → JetMultiIndex) :
      (fun i => (α i, m i)) =
        ![(jetBlackLabel w, m 0), (jetWhiteLabel w, m 1)] := by
    funext i
    fin_cases i <;> rfl
  have hi (a b : ℂ) : a * (Complex.I * -b) = -Complex.I * (a * b) := by ring
  simp only [T, hphase, hword, Complex.ofReal_neg, hi, tsum_mul_left]
  fin_cases w <;> fin_cases e <;>
    simp [α, q, JetMultiIndex.order, JetMultiIndex.zero, JetMultiIndex.unit,
      jetWordMultiplier, jetLegMultiplier, jetMomentumBasis, jetMomentumCoordinate,
      jetQuadraticLabels, jetQuadraticWord, jetBlackLabel, jetWhiteLabel,
      jetLabelSign, Fin.sum_univ_two, tsum_mul_left, tsum_mul_right, mul_assoc]
  all_goals ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetQuadratic_derivative_word_cases`

```lean
theorem jetQuadratic_derivative_word_cases (m: Fin 2 → JetMultiIndex)
 (hm: (m 0).order + (m 1).order ≤ 1):
 m = ![JetMultiIndex.zero, JetMultiIndex.zero] ∨
 m = ![JetMultiIndex.unit 0, JetMultiIndex.zero] ∨
 m = ![JetMultiIndex.unit 1, JetMultiIndex.zero] ∨
 m = ![JetMultiIndex.zero, JetMultiIndex.unit 0] ∨
 m = ![JetMultiIndex.zero, JetMultiIndex.unit 1]
```

Quantifiers and hypotheses: all displayed binders, in their displayed order.
Kernel finiteness and positivity, where displayed, supply actual coefficient
convergence. Low functions, where displayed, have their genuine spectral
carrier; summable-field hypotheses justify the lattice sums. The reciprocal
condition, where displayed, is exactly the symbol carrier condition.
Conclusion: the complete proposition after the final binder colon.
Source role: the preceding docstring; an internal assembly ingredient of
§5.4.1 [`sec:infrared-scales`], not a source node.

### `JetKernel.FiniteAt.localReadout_slope_eq_three_terms`

```lean
theorem JetKernel.FiniteAt.localReadout_slope_eq_three_terms
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (w e: Fin 2):
 (K.localReadout s).slope w e =
 -Complex.I * (∑' x: RGAnchoredPositionTuple 1,
 K.value 2 (jetQuadraticWord w JetMultiIndex.zero) x.val *
 (jetMomentumCoordinate (rgIntegerDisplacement (x.val 1)) e: ℂ)) +
 Complex.I * (∑' x: RGAnchoredPositionTuple 1,
 K.value 2 ![(jetBlackLabel w, JetMultiIndex.unit e),
 (jetWhiteLabel w, JetMultiIndex.zero)] x.val) -
 Complex.I * (∑' x: RGAnchoredPositionTuple 1,
 K.value 2 (jetQuadraticWord w (JetMultiIndex.unit e)) x.val)
```

Quantifiers and hypotheses: all displayed binders, in their displayed order.
Kernel finiteness and positivity, where displayed, supply actual coefficient
convergence. Low functions, where displayed, have their genuine spectral
carrier; summable-field hypotheses justify the lattice sums. The reciprocal
condition, where displayed, is exactly the symbol carrier condition.
Conclusion: the complete proposition after the final binder colon.
-/
