-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTrimLinearity
public import TiltedIsing.Impl.RG.JetKernelSampledLowTaylor
import Mathlib.Tactic

/-! # Pairing the actual quadratic Taylor coefficients

§5.4.1 [`sec:infrared-scales`].
The input-position sum in `jetQuadraticTaylorTerm` is exchanged with
the output-position sum by a joint absolute-mass estimate. This is the
coefficient-level Fubini step needed to apply the sampled Taylor identities.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Joint absolute convergence for an integrated sampling row against
a bounded field, with a summable coefficient on its input positions. -/
theorem jetTaylorSampling_joint_summable
    (D : InfraredShellData) (k r : ℕ) (hd : JetSamplingKernel.Valid D k)
    (A : ℤ × ℤ → ℂ) (hA : Summable (fun z => ‖A z‖))
    (f : ℤ × ℤ → ℂ) (M : ℝ) (_hM : 0 ≤ M) (hf : ∀ y, ‖f y‖ ≤ M) :
    Summable (fun zy : (ℤ × ℤ) × (ℤ × ℤ) =>
      ‖A zy.1 * jetTaylorSampling D k r zy.1 zy.2 * f zy.2‖) := by
  obtain ⟨C, c, hC, hc, hb⟩ := jetTaylorSampling_output_mass_le
  have hrow (z : ℤ × ℤ) :
      (∑' y : ℤ × ℤ, ‖jetTaylorSampling D k r z y‖ₑ) ≤ ENNReal.ofReal C := by
    have hh := hb D k hd 0 (by norm_num) hc.le 1
      (jetQuadraticRelativeEquiv.symm z) 1 r
    have hz : (jetQuadraticRelativeEquiv.symm z).val 1 = z := rfl
    simpa only [jetPositionWeight, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
      one_mul, hz, mul_one] using hh
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  apply ne_top_of_le_ne_top
    (b := ENNReal.ofReal M * ENNReal.ofReal C * ∑' z, ‖A z‖ₑ)
  · exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (tsum_enorm_ne_top_iff_summable_norm.mpr hA)
  · rw [ENNReal.tsum_prod']
    calc
      _ ≤ ∑' z, ‖A z‖ₑ * (ENNReal.ofReal M * ∑' y, ‖jetTaylorSampling D k r z y‖ₑ) := by
        apply ENNReal.tsum_le_tsum
        intro z
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        apply ENNReal.tsum_le_tsum
        intro y
        simp only [enorm_mul]
        have hh : ‖f y‖ₑ ≤ ENNReal.ofReal M := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hf y)
        calc
          _ ≤ ‖A z‖ₑ * ‖jetTaylorSampling D k r z y‖ₑ * ENNReal.ofReal M :=
            mul_le_mul_right hh _
          _ = _ := by ac_rfl
      _ ≤ ∑' z, ‖A z‖ₑ * (ENNReal.ofReal M * ENNReal.ofReal C) :=
        ENNReal.tsum_le_tsum (fun z =>
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (hrow z)))
      _ = _ := by rw [ENNReal.tsum_mul_right]; ac_rfl

/-- Pairing a literal quadratic coefficient with a genuine low function
is its input-position sum of sampled rows. Absolute convergence is
proved before exchanging the sums; both Taylor factorials are retained. -/
theorem jetQuadraticTaylorTerm_pairing
    {R : ℝ} {α : Fin 4} (φ : JetLowFunction R α)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (A : ℤ × ℤ → ℂ) (m : JetMultiIndex)
    (hA : Summable (fun z => ‖A z * jetTaylorMonomial z m‖)) :
    (∑' y : ℤ × ℤ, jetQuadraticTaylorTerm A D k m y * φ.latticeValue y) =
      ∑' z : ℤ × ℤ, A z * jetTaylorMonomial z m *
        (Nat.factorial m.order : ℂ) *
          ∑' y : ℤ × ℤ, jetTaylorSampling D k m.order z y * φ.latticeValue y := by
  let B := fun z => A z * jetTaylorMonomial z m * (Nat.factorial m.order : ℂ)
  have hB : Summable (fun z => ‖B z‖) := by
    simpa only [B, norm_mul] using hA.mul_right ‖(Nat.factorial m.order : ℂ)‖
  have hj := jetTaylorSampling_joint_summable D k m.order hd B hB φ.latticeValue
    (∫ q, ‖φ.density q‖ ∂φ.spectralMeasure)
    (integral_nonneg (fun _ => norm_nonneg _)) (fun _ => φ.norm_value_le _)
  calc
    _ = ∑' y : ℤ × ℤ, ∑' z : ℤ × ℤ,
        B z * jetTaylorSampling D k m.order z y * φ.latticeValue y := by
      simp only [jetQuadraticTaylorTerm, B, tsum_mul_right]
    _ = ∑' z : ℤ × ℤ, ∑' y : ℤ × ℤ,
        B z * jetTaylorSampling D k m.order z y * φ.latticeValue y := by
      have hs : Summable (Function.uncurry (fun z y : ℤ × ℤ =>
          B z * jetTaylorSampling D k m.order z y * φ.latticeValue y)) := hj.of_norm
      have he := hs.tsum_comm
      exact he
    _ = _ := by simp only [B, mul_assoc, tsum_mul_left]

set_option backward.isDefEq.respectTransparency false in
/-- The input-moment premise in the coefficient pairing is supplied by
the actual finite kernel norm. It is not a premise on a source node. -/
theorem JetKernel.FiniteAt.quadratic_monomial_summable
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (a : Fin 2 → JetLeg) (m : JetMultiIndex) :
    Summable (fun z : ℤ × ℤ =>
      ‖K.value 2 a ![0, z] * jetTaylorMonomial z m‖) := by
  have hm := hK.diameter_moment_summable hκ hρ hs 0 a m.order m.property
  have hh : Summable (fun x : RGAnchoredPositionTuple 1 =>
      ‖K.value 2 a x.val * jetTaylorMonomial (x.val 1) m‖) := by
    apply hm.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (jetTaylorMonomial_norm_le_diameter x 1 m)
      (norm_nonneg _)
  convert hh.comp_injective jetQuadraticRelativeEquiv.symm.injective using 1
  rfl

/-- Every actual finite-kernel quadratic Taylor branch pairs as its
integral remainder on a low field at an arbitrary unpinned anchor.
The field may already carry input derivatives; its spectrum is unchanged.
This identifies the coefficient series, rather than just a single row. -/
theorem JetKernel.FiniteAt.quadraticTaylorTerm_pairing
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    {α : Fin 4} (φ : JetLowFunction R α) (a : Fin 2 → JetLeg)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi)
    (m : JetMultiIndex) (x : ℂ) :
    (∑' y : ℤ × ℤ,
      jetQuadraticTaylorTerm (fun z => K.value 2 a ![0, z]) D k m y *
        φ.value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ))) =
      ∑' z : ℤ × ℤ, K.value 2 a ![0, z] * jetTaylorMonomial z m *
        (Nat.factorial m.order : ℂ) *
          ∫ t in (0 : ℝ)..1, ((1 - t) ^ (m.order - 1) : ℝ) •
            φ.value (x + t • (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)) := by
  have hh := jetQuadraticTaylorTerm_pairing (φ.translate x) D k hd
    (fun z => K.value 2 a ![0, z]) m
    (hK.quadratic_monomial_summable hκ hρ hs a m)
  simp only [JetLowFunction.latticeValue, JetLowFunction.translate_value] at hh
  rw [hh]
  apply tsum_congr
  intro z
  congr 1
  simpa only [JetLowFunction.latticeValue, JetLowFunction.translate_value]
    using (φ.translate x).taylorSampling_pairing D k hd hR hchart m.order z

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetTaylorSampling_joint_summable`

```lean
theorem jetTaylorSampling_joint_summable
    (D : InfraredShellData) (k r : ℕ) (hd : JetSamplingKernel.Valid D k)
    (A : ℤ × ℤ → ℂ) (hA : Summable (fun z => ‖A z‖))
    (f : ℤ × ℤ → ℂ) (M : ℝ) (_hM : 0 ≤ M) (hf : ∀ y, ‖f y‖ ≤ M) :
    Summable (fun zy : (ℤ × ℤ) × (ℤ × ℤ) =>
      ‖A zy.1 * jetTaylorSampling D k r zy.1 zy.2 * f zy.2‖)
```

Quantifiers: all displayed binders, in their displayed order.
Kernel and convergence hypotheses: exactly the displayed `FiniteAt`, positivity,
or summability binders. Low fields: the displayed spectral carrier and its
sampling-plateau and chart conditions. The anchor and all positions are free
where displayed. Conclusion: the entire proposition after the final binder.
This internal ordered identity does not assert the full LowEquivalent formula
or a source-node theorem.

### `jetQuadraticTaylorTerm_pairing`

```lean
theorem jetQuadraticTaylorTerm_pairing
    {R : ℝ} {α : Fin 4} (φ : JetLowFunction R α)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (A : ℤ × ℤ → ℂ) (m : JetMultiIndex)
    (hA : Summable (fun z => ‖A z * jetTaylorMonomial z m‖)) :
    (∑' y : ℤ × ℤ, jetQuadraticTaylorTerm A D k m y * φ.latticeValue y) =
      ∑' z : ℤ × ℤ, A z * jetTaylorMonomial z m *
        (Nat.factorial m.order : ℂ) *
          ∑' y : ℤ × ℤ, jetTaylorSampling D k m.order z y * φ.latticeValue y
```

Quantifiers: all displayed binders, in their displayed order.
Kernel and convergence hypotheses: exactly the displayed `FiniteAt`, positivity,
or summability binders. Low fields: the displayed spectral carrier and its
sampling-plateau and chart conditions. The anchor and all positions are free
where displayed. Conclusion: the entire proposition after the final binder.
This internal ordered identity does not assert the full LowEquivalent formula
or a source-node theorem.

### `JetKernel.FiniteAt.quadratic_monomial_summable`

```lean
theorem JetKernel.FiniteAt.quadratic_monomial_summable
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (a : Fin 2 → JetLeg) (m : JetMultiIndex) :
    Summable (fun z : ℤ × ℤ =>
      ‖K.value 2 a ![0, z] * jetTaylorMonomial z m‖)
```

Quantifiers: all displayed binders, in their displayed order.
Kernel and convergence hypotheses: exactly the displayed `FiniteAt`, positivity,
or summability binders. Low fields: the displayed spectral carrier and its
sampling-plateau and chart conditions. The anchor and all positions are free
where displayed. Conclusion: the entire proposition after the final binder.
This internal ordered identity does not assert the full LowEquivalent formula
or a source-node theorem.

### `JetKernel.FiniteAt.quadraticTaylorTerm_pairing`

```lean
theorem JetKernel.FiniteAt.quadraticTaylorTerm_pairing
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s R : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    {α : Fin 4} (φ : JetLowFunction R α) (a : Fin 2 → JetLeg)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi)
    (m : JetMultiIndex) (x : ℂ) :
    (∑' y : ℤ × ℤ,
      jetQuadraticTaylorTerm (fun z => K.value 2 a ![0, z]) D k m y *
        φ.value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ))) =
      ∑' z : ℤ × ℤ, K.value 2 a ![0, z] * jetTaylorMonomial z m *
        (Nat.factorial m.order : ℂ) *
          ∫ t in (0 : ℝ)..1, ((1 - t) ^ (m.order - 1) : ℝ) •
            φ.value (x + t • (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ))
```

Quantifiers: all displayed binders, in their displayed order.
Kernel and convergence hypotheses: exactly the displayed `FiniteAt`, positivity,
or summability binders. Low fields: the displayed spectral carrier and its
sampling-plateau and chart conditions. The anchor and all positions are free
where displayed. Conclusion: the entire proposition after the final binder.
This internal ordered identity does not assert the full LowEquivalent formula. -/
