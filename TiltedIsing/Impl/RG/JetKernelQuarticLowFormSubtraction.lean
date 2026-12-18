-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuarticExteriorSubtraction
public import TiltedIsing.Impl.RG.JetKernelLowFormAbsoluteAlgebra
import Mathlib.Tactic

/-! # Complete quartic low-form subtraction

§5.4.1 [`sec:infrared-scales`]. The actual
trimming map is compared with the original full input minus the actual
local readout, on every independent low family with a summable anchor.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The full quartic low-form equality, with every
field word and derivative label, the actual local readout and Pauli
cancellation before absolute values. -/
theorem JetKernel.FiniteAt.trim_quartic_lowForm_subtraction
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hRπ : R ≤ Real.pi)
    (φ : JetLowFamily R 4) (hφ : φ.SummableFirst) :
    (K.trim D k).lowForm 2 φ =
      (K.add ((JetKernel.localize p (infraredScale D k)
        (K.localReadout (infraredScale D k))).smul (-1))).lowForm 2 φ := by
  let T := JetKernel.ofRelative p (K.trimRelativeCoefficients D k)
  let L := JetKernel.localize p (infraredScale D k) (K.localReadout (infraredScale D k))
  let Q := jetLocalQuartic p (K.localReadout (infraredScale D k)).quartic
  have hform (a : Fin 4 → JetLeg) := hK.lowForm_sector_summable hκ.le hρ hs 2 φ hφ a
  have hret (a : Fin 4 → JetLeg) : Summable (fun x : Fin 4 → ℤ × ℤ =>
      K.retainIrrelevant.value 4 a x * ∏ i, φ.jetValue i (a i) (x i)) := by
    by_cases ha : jetIrrelevantWord a
    · simpa only [JetKernel.retainIrrelevant, if_pos ha] using (hform a).of_norm
    · simp only [JetKernel.retainIrrelevant, if_neg ha, zero_mul]
      exact summable_zero
  have hremoved (a : Fin 4 → JetLeg) : Summable (fun x : Fin 4 → ℤ × ℤ =>
      K.removedSectors.value 4 a x * ∏ i, φ.jetValue i (a i) (x i)) := by
    by_cases ha : jetIrrelevantWord a
    · simp only [K.removedSectors_value, if_pos ha, zero_mul]
      exact summable_zero
    · simpa only [K.removedSectors_value, if_neg ha] using (hform a).of_norm
  have hT (a : Fin 4 → JetLeg) : Summable (fun x : Fin 4 → ℤ × ℤ =>
      T.value 4 a x * ∏ i, φ.jetValue i (a i) (x i)) :=
    (JetKernel.ofRelative_lowForm_sector_summable p (K.trimRelativeCoefficients D k) 2 φ hφ
      (hK.trimRelativeCoefficients_summable_norm hκ hρ hs D k hd 3) a).of_norm
  have hKt : (K.trim D k).lowForm 2 φ = K.retainIrrelevant.lowForm 2 φ + T.lowForm 2 φ :=
    JetKernel.lowForm_add_of_sector_summable K.retainIrrelevant T 2 φ hret hT
  have hKu : K.lowForm 2 φ = K.retainIrrelevant.lowForm 2 φ + K.removedSectors.lowForm 2 φ := by
    simpa only [K.retainIrrelevant_add_removedSectors] using
      JetKernel.lowForm_add_of_sector_summable K.retainIrrelevant K.removedSectors 2 φ hret hremoved
  have hsub : (K.trim D k).lowForm 2 φ = K.lowForm 2 φ - Q.lowForm 2 φ := by
    rw [hKt, hK.quartic_trimRemainder_lowForm_subtraction hκ hρ hs D k hd hR hRπ φ hφ, hKu]
    ring
  have hsout : 0 < infraredScale D k := div_pos D.dStar.property (by positivity)
  have hL (a : Fin 4 → JetLeg) :=
    (JetKernel.localize_finiteAt p κ ρ (infraredScale D k) (K.localReadout (infraredScale D k))).lowForm_sector_summable
      hκ.le hρ hsout 2 φ hφ a
  have hLneg (a : Fin 4 → JetLeg) : Summable (fun x : Fin 4 → ℤ × ℤ =>
      (L.smul (-1)).value 4 a x * ∏ i, φ.jetValue i (a i) (x i)) := by
    apply ((hL a).of_norm.mul_left (-1 : ℂ)).congr
    intro x
    change (-1 : ℂ) * (L.value 4 a x * _) = (-1 : ℂ) * L.value 4 a x * _
    ring
  rw [JetKernel.lowForm_add_of_sector_summable K (L.smul (-1)) 2 φ
    (fun a => (hform a).of_norm) hLneg, JetKernel.lowForm_smul, JetKernel.localize_lowForm_quartic]
  rw [hsub]
  ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernel.FiniteAt.trim_quartic_lowForm_subtraction`

```lean
theorem JetKernel.FiniteAt.trim_quartic_lowForm_subtraction
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s R: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (hR: R ≤ JetSamplingKernel.plateau D k) (hRπ : R ≤ Real.pi)
 (φ : JetLowFamily R 4) (hφ : φ.SummableFirst):
 (K.trim D k).lowForm 2 φ =
 (K.add ((JetKernel.localize p (infraredScale D k)
 (K.localReadout (infraredScale D k))).smul (-1))).lowForm 2 φ
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
