-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuarticSubtraction
public import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
public import TiltedIsing.Impl.RG.JetKernelLocalReadout
import Mathlib.Tactic

/-! # The actual quartic readout in every conserving label sector

§5.4.1 [`sec:infrared-scales`]. The canonical quartic readout
extends to every ordered word by the exact exterior sign. Repeated
labels cancel before any absolute value; no additional quartic local
coefficient is introduced.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The actual local quartic readout is the entire constant quartic
symbol on the conserving carrier, including all repeated-label sectors.
The two kernels below have the same Fermi momenta, so their reciprocal
carrier condition is literally the same proposition. -/
theorem JetKernel.localize_quartic_symbol_zero_eq
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (s : ℝ)
    (α : Fin 4 → Fin 4)
    (hc : InfraredReciprocalMomentum
      (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero)) + jetQuasiMomentum α 0)) :
    (JetKernel.localize p s (K.localReadout s)).symbol 3 α 0 = K.symbol 3 α 0 := by
  let L := JetKernel.localize p s (K.localReadout s)
  by_cases hα : Function.Injective α
  · let π : Equiv.Perm (Fin 4) := Equiv.ofBijective α
      ⟨hα, Finite.surjective_of_injective hα⟩
    have hzero : InfraredReciprocalMomentum
        (jetWordMomentum p (fun i => (id i, JetMultiIndex.zero)) +
          jetQuasiMomentum id (0 : Fin 4 → ℝ × ℝ)) := by
      rw [show (fun i : Fin 4 => (id i, JetMultiIndex.zero)) = jetQuarticWord from rfl,
        jetQuarticWord_momentum]
      simpa [jetQuasiMomentum] using
        (show InfraredReciprocalMomentum (0 : ℝ × ℝ) from ⟨0, 0, by ext <;> simp⟩)
    have hK := K.symbol_permute 3 id 0 hzero π
    have hL := L.symbol_permute 3 id 0 hzero π
    have he : L.symbol 3 id 0 = K.symbol 3 id 0 :=
      JetKernel.localize_quartic_symbol p s (K.localReadout s) 0
    change L.symbol 3 α 0 = (Equiv.Perm.sign π : ℂ) * L.symbol 3 id 0 at hL
    change K.symbol 3 α 0 = (Equiv.Perm.sign π : ℂ) * K.symbol 3 id 0 at hK
    exact hL.trans ((congrArg (fun c => (Equiv.Perm.sign π : ℂ) * c) he).trans hK.symm)
  · simp only [Function.Injective, not_forall, not_imp] at hα
    obtain ⟨i, j, heq, hij⟩ := hα
    rw [L.symbol_eq_zero_of_repeated 3 α 0 hc i j hij heq rfl,
      K.symbol_eq_zero_of_repeated 3 α 0 hc i j hij heq rfl]

/-- The quartic case on every ordered conserving label word. The removed diagonal
coefficient is the actual local readout; repeated labels are included. -/
theorem JetKernel.FiniteAt.quartic_sampled_subtraction_all_labels
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (α : Fin 4 → Fin 4) (φ : (i : Fin 4) → JetLowFunction R (α i))
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi)
    (hc : InfraredReciprocalMomentum
      (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero)) + jetQuasiMomentum α 0))
    (x : ℂ) :
    (∑' z : RGAnchoredPositionTuple 3,
      K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val *
        jetQuarticSampledRemainder φ D k x z) =
      (∑' z : RGAnchoredPositionTuple 3,
        K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val *
          ∏ i, (φ i).value
            (x + (⟨((z.val i).1 : ℝ), ((z.val i).2 : ℝ)⟩ : ℂ))) -
        (JetKernel.localize p s (K.localReadout s)).symbol 3 α 0 * ∏ i, (φ i).value x := by
  let a : Fin 4 → JetLeg := fun i => (α i, JetMultiIndex.zero)
  let M : ℝ := ∏ i, ∫ q, ‖(φ i).density q‖ ∂(φ i).spectralMeasure
  have hrow (z : RGAnchoredPositionTuple 3) :
      jetQuarticSampledRemainder φ D k x z =
        (∏ i, (φ i).value
          (x + (⟨((z.val i).1 : ℝ), ((z.val i).2 : ℝ)⟩ : ℂ))) -
          ∏ i, (φ i).value x := by
    have hh := jetLowQuartic_sampled_telescope α (fun i => (φ i).translate x)
      D k hd hR hchart z.val z.property
    simpa only [JetLowFunction.translate_value, JetLowFunction.translate_directional,
      JetLowFunction.latticeValue, add_zero, jetQuarticSampledRemainder] using hh
  have hp := hK.pinned_summable hκ hρ hs 2 a
  have hprod : Summable (fun z : RGAnchoredPositionTuple 3 =>
      K.value 4 a z.val * ∏ i, (φ i).value
        (x + (⟨((z.val i).1 : ℝ), ((z.val i).2 : ℝ)⟩ : ℂ))) := by
    apply (hp.mul_right M).of_norm_bounded
    intro z
    rw [norm_mul, norm_prod]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => (φ i).norm_value_le _)
  have hconst : Summable (fun z : RGAnchoredPositionTuple 3 =>
      K.value 4 a z.val * ∏ i, (φ i).value x) := hp.of_norm.mul_right _
  simp_rw [hrow, mul_sub]
  rw [hprod.tsum_sub hconst, tsum_mul_right]
  congr 2
  rw [K.localize_quartic_symbol_zero_eq s α hc]
  exact (K.symbol_at_zero 3 α).symm

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernel.localize_quartic_symbol_zero_eq`

```lean
theorem JetKernel.localize_quartic_symbol_zero_eq
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (s: ℝ)
 (α : Fin 4 → Fin 4)
 (hc: InfraredReciprocalMomentum
 (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero)) + jetQuasiMomentum α 0)):
 (JetKernel.localize p s (K.localReadout s)).symbol 3 α 0 = K.symbol 3 α 0
```

Quantifiers and hypotheses: all displayed binders, in their displayed order.
Kernel finiteness and positivity, where displayed, supply actual coefficient
convergence. Low functions, where displayed, have their genuine spectral
carrier; summable-field hypotheses justify the lattice sums. The reciprocal
condition, where displayed, is exactly the symbol carrier condition.
Conclusion: the complete proposition after the final binder colon.
Source role: the preceding docstring; an internal assembly ingredient of
§5.4.1 [`sec:infrared-scales`], not a source node.

### `JetKernel.FiniteAt.quartic_sampled_subtraction_all_labels`

```lean
theorem JetKernel.FiniteAt.quartic_sampled_subtraction_all_labels
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s R: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs: 0 < s)
 (α : Fin 4 → Fin 4) (φ : (i: Fin 4) → JetLowFunction R (α i))
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (hR: R ≤ JetSamplingKernel.plateau D k) (hchart: R ≤ Real.pi)
 (hc: InfraredReciprocalMomentum
 (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero)) + jetQuasiMomentum α 0))
 (x: ℂ):
 (∑' z: RGAnchoredPositionTuple 3,
 K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val *
 jetQuarticSampledRemainder φ D k x z) =
 (∑' z: RGAnchoredPositionTuple 3,
 K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val *
 ∏ i, (φ i).value
 (x + (⟨((z.val i).1 : ℝ), ((z.val i).2 : ℝ)⟩ : ℂ))) -
 (JetKernel.localize p s (K.localReadout s)).symbol 3 α 0 * ∏ i, (φ i).value x
```

Quantifiers and hypotheses: all displayed binders, in their displayed order.
Kernel finiteness and positivity, where displayed, supply actual coefficient
convergence. Low functions, where displayed, have their genuine spectral
carrier; summable-field hypotheses justify the lattice sums. The reciprocal
condition, where displayed, is exactly the symbol carrier condition.
Conclusion: the complete proposition after the final binder colon.
-/
