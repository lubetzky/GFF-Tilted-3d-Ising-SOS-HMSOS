-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuarticRelativeRows
public import TiltedIsing.Impl.RG.JetKernelOrderedLabelLinearTransfer
import Mathlib.Tactic

/-! # Full exterior quartic subtraction on actual low families

§5.4.1 [`sec:infrared-scales`]. Every field
and derivative word is retained. The collapsed diagonal is projected
before norms and is exactly the actual source quartic readout.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The actual exterior-restored quartic remainder equals the entire
removed quartic input minus its actual local quartic on every low family. -/
theorem JetKernel.FiniteAt.quartic_trimRemainder_lowForm_subtraction
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hRπ : R ≤ Real.pi)
    (φ : JetLowFamily R 4) (hφ : φ.SummableFirst) :
    (JetKernel.ofRelative p (K.trimRelativeCoefficients D k)).lowForm 2 φ =
      K.removedSectors.lowForm 2 φ -
        (jetLocalQuartic p (K.localReadout (infraredScale D k)).quartic).lowForm 2 φ := by
  let g := fun (n : ℕ) (a : Fin (n + 1) → JetLeg) (z : RGAnchoredPositionTuple n) =>
    K.removedSectors.value (n + 1) a z.val
  have hg (a : Fin 4 → JetLeg) :
      Summable (fun z : RGAnchoredPositionTuple 3 => ‖g 3 a z‖) := by
    apply (hK.pinned_summable hκ.le hρ hs 2 a).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro z
    dsimp only [g]
    rw [K.removedSectors_value]
    split_ifs
    · rw [norm_zero]; exact norm_nonneg _
    · exact le_rfl
  have hh := JetKernel.ofRelative_lowForm_sub_of_anchor_pairings p
    (K.trimRelativeCoefficients D k) g K.quarticDiagonalRelative 2 φ hφ
    (hK.trimRelativeCoefficients_summable_norm hκ hρ hs D k hd 3) hg
    K.quarticDiagonalRelative_summable_norm
    (by
      intro π α _ b
      let ψ := fun i : Fin 4 => φ (π i) (α i)
      change (∑ m : Fin 4 → JetMultiIndex, ∑' z : RGAnchoredPositionTuple 3,
          K.trimRelativeCoefficients D k 3 (fun i => (α i, m i)) z *
            jetTranslatedJetProduct ψ m b z.val) =
        (∑ m : Fin 4 → JetMultiIndex, ∑' z : RGAnchoredPositionTuple 3,
          K.removedSectors.value 4 (fun i => (α i, m i)) z.val *
            jetTranslatedJetProduct ψ m b z.val) -
        (∑ m : Fin 4 → JetMultiIndex, ∑' z : RGAnchoredPositionTuple 3,
          K.quarticDiagonalRelative 3 (fun i => (α i, m i)) z *
            jetTranslatedJetProduct ψ m b z.val)
      simp_rw [K.trimRelativeCoefficients_quartic]
      rw [K.removedSectors_quartic_pairing α, K.quarticDiagonalRelative_pairing α]
      have hz : b + (⟨0, 0⟩ : ℂ) = b := by change b + 0 = b; exact add_zero b
      have hdiag : jetTranslatedJetProduct ψ (fun _ => JetMultiIndex.zero) b jetQuarticZeroRelative.val =
          ∏ i, (ψ i).value b := by
        simp [jetTranslatedJetProduct_zero, jetQuarticZeroRelative, hz]
      rw [hdiag]
      simp only [jetTranslatedJetProduct_zero]
      exact hK.quarticTrimCoefficient_pinned_subtraction hκ hρ hs α ψ D k hd hR hRπ b)
  change (JetKernel.ofRelative p (K.trimRelativeCoefficients D k)).lowForm 2 φ =
    (JetKernel.ofRelative p (fun n a z => K.removedSectors.value (n + 1) a z.val)).lowForm 2 φ -
      K.quarticDiagonal.lowForm 2 φ at hh
  rw [K.removedSectors.ofRelative_value, K.quarticDiagonal_eq_localReadout (infraredScale D k)] at hh
  exact hh

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernel.FiniteAt.quartic_trimRemainder_lowForm_subtraction`

```lean
theorem JetKernel.FiniteAt.quartic_trimRemainder_lowForm_subtraction
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s R: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (hR: R ≤ JetSamplingKernel.plateau D k) (hRπ : R ≤ Real.pi)
 (φ : JetLowFamily R 4) (hφ : φ.SummableFirst):
 (JetKernel.ofRelative p (K.trimRelativeCoefficients D k)).lowForm 2 φ =
 K.removedSectors.lowForm 2 φ -
 (jetLocalQuartic p (K.localReadout (infraredScale D k)).quartic).lowForm 2 φ
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
