-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20UVGaussianTransfer
public import TiltedIsing.Impl.Reference.GMT20Inputs
public import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic

/-! # Native reference route for the density

The reference run uses the UV-integrated potential and its own shell recursion.
The target propositions concern its normalized readouts in §5.7.1 [`sec:sharp-source-flow`].
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The reference dispersion and unit bare field normalization of the selected chart.
The two rows of the oriented matrix give the real and imaginary coefficients. -/
noncomputable def packet7Parameters (D : AdaptedInfraredCutoffData) : GMT20Parameters :=
  let A := referenceLatticeOrientedMatrix D
  gmt20ProjectParameters (A 0 0) (A 1 0) (A 0 1) (A 1 1) 1
    (by simpa only [Matrix.det_fin_two, mul_comm] using referenceLatticeOriented_det_pos D) zero_lt_one

/-- Outer radius of the first retained band in determinant-one adapted momenta.
The plateau radius is half the outer radius. -/
noncomputable def packet7InitialRadius (D : AdaptedInfraredCutoffData) : ℝ :=
  2 * D.shell.dStar.val / Real.sqrt (referenceLatticeOrientedMatrix D).det

/-- Unit-width Gaussian in the determinant-one adapted position coordinates. -/
noncomputable def packet7Gaussian : GMT20NativePotential :=
  gmt20NativeUVWidthGaussian 1 zero_lt_one

/-- The native outgoing quartic in original dimer coupling units.
The native recursion uses fields with covariance symbol `D̄_ω`, so its bare
coupling equals `lam` in the GMT20 separated-point input and the unit-symbol coupling is `g / Δ`. -/
noncomputable def packet7Quartic (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) : ℂ :=
  gmt20NativeQuartic (packet7Parameters D) gmt20ProjectNativeUVProfile
    (packet7InitialRadius D) packet7Gaussian g j

/-- The native running field factor on the same restart as `packet7Quartic`. -/
noncomputable def packet7Field (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) : ℂ :=
  gmt20NativeField (packet7Parameters D) gmt20ProjectNativeUVProfile
    (packet7InitialRadius D) packet7Gaussian g j

/-- The local coefficient of the native unit density in outgoing field units.
The native chirality is in the oriented chart. -/
noncomputable def packet7OutgoingDensity (D : AdaptedInfraredCutoffData) (g : ℝ)
    (j : ℕ) (w : ℤˣ) : ℂ :=
  gmt20NativeRawSource (packet7Parameters D) gmt20ProjectNativeUVProfile
    (packet7InitialRadius D) packet7Gaussian g w w j / packet7Field D g (j + 1)

/-- The native density calibrated by its initial outgoing readout. -/
noncomputable def packet7Density (D : AdaptedInfraredCutoffData) (g : ℝ)
    (j : ℕ) (w : ℤˣ) : ℂ :=
  packet7OutgoingDensity D g j w / packet7OutgoingDensity D g 0 w

/-- R0 for the chart family `D` on the fixed compact parameter set.
The inverse is evaluated at the selected flow's limiting quartic in the same units. -/
def Packet7NativeCouplingSelection {ι : Type*} (D : ι → AdaptedInfraredCutoffData) : Prop :=
  ∃ r s C : ℝ, 0 < r ∧ 0 < s ∧ 0 < C ∧
    ∀ i, ∃ F G : ℝ → ℝ,
      AnalyticOnNhd ℝ F (Ioo (-r) r) ∧
      AnalyticOnNhd ℝ G (Ioo (-s) s) ∧
      InjOn F (Ioo (-r) r) ∧
      (∀ g, |g| < r → |F g - g| ≤ C * |g| ^ 2 ∧
        (∀ j, (packet7Quartic (D i) g j).im = 0) ∧
        Tendsto (packet7Quartic (D i) g) atTop (𝓝 (F g : ℂ))) ∧
      ∀ ell, |ell| < s → |G ell| < r ∧ |G ell| ≤ C * |ell| ∧ F (G ell) = ell ∧
        Tendsto (packet7Quartic (D i) (G ell)) atTop (𝓝 (ell : ℂ))

/-- R1 for the native one-source recursion. `rho` is the multiplier to be
measured using the separated correlation. The same interval serves every chart. -/
def Packet7NativeOneSourceHalfRate {ι : Type*} (D : ι → AdaptedInfraredCutoffData)
    (r : ℝ) (rho : ι → ℤˣ → ℝ → ℝ) : Prop :=
  0 < r ∧ ∃ C : ℝ, 0 < C ∧ ∀ i w,
    AnalyticOnNhd ℝ (rho i w) (Ioo (-r) r) ∧ ∀ g, |g| < r →
      (∀ j, 0 < (packet7Field (D i) g j).re ∧ (packet7Field (D i) g j).im = 0) ∧
      packet7OutgoingDensity (D i) g 0 w ≠ 0 ∧
      |rho i w g - 1| < 1 ∧ |rho i w g - 1| ≤ C * |g| ∧
      ∃ b : ℂ, b ≠ 0 ∧ ‖b - 1‖ ≤ C * |g| ∧
        ∃ e : ℕ → ℂ, ∀ j,
          packet7Density (D i) g j w = b * (rho i w g : ℂ) ^ j * (1 + e j) ∧
          ‖e j‖ ≤ C * |g| * (2 : ℝ) ^ (-(j : ℝ) / 2)

/-- R2 on the exact same-chirality observable in the GMT20 separated-point input.
The ray `ξ` is in the position coordinates of `GMT20Parameters.densityCorrelation`.
The coupling is the same bare coupling used by `packet7Quartic` and `packet7Density`.
The coefficient and error retain the complex Wick sign. -/
def Packet7NativeSignedDyadicCoefficient {ι : Type*} (D : ι → AdaptedInfraredCutoffData)
    (r : ℝ) (rho : ι → ℤˣ → ℝ → ℝ) : Prop :=
  ∃ r' : ℝ, 0 < r' ∧ r' ≤ r ∧
    ∀ i w (ξ : ℝ × ℝ), ξ ≠ 0 → ∀ g, |g| < r' →
      let P := packet7Parameters (D i)
      let x (j : ℕ) := (2 : ℝ) ^ j • ξ
      ∃ (S e : ℕ → ℂ) (B : ℂ), B ≠ 0 ∧ Tendsto e atTop (𝓝 0) ∧
        (∀ j, 1 ≤ GMT20Parameters.planeNorm (x j) → P.IteratedCutoffLimit g
          (fun L N => P.densityCorrelation L N g 0 w w (x j) 0) (S j)) ∧
        ∀ᶠ j : ℕ in atTop, (4 : ℂ) ^ j * S j = (rho i w g : ℂ) ^ (2 * j) * (B + e j)

/-- Two nonzero dyadic limits force the real multiplier close to one to equal one. -/
theorem packet7_rho_eq_one_of_dyadic_limits {a e : ℕ → ℂ} {A B : ℂ} {rho : ℝ}
    (ha : Tendsto a atTop (𝓝 A)) (hA : A ≠ 0) (he : Tendsto e atTop (𝓝 0)) (hB : B ≠ 0)
    (hfactor : ∀ᶠ j : ℕ in atTop, a j = (rho : ℂ) ^ (2 * j) * (B + e j))
    (hrho : |rho - 1| < 1) : rho = 1 := by
  have hb : Tendsto (fun j => B + e j) atTop (𝓝 B) := by
    simpa only [add_zero] using tendsto_const_nhds.add he
  have hshift := tendsto_add_atTop_nat 1
  have heq : (fun j : ℕ => a (j + 1) * (B + e j)) =ᶠ[atTop]
      (fun j : ℕ => (rho : ℂ) ^ 2 * a j * (B + e (j + 1))) := by
    filter_upwards [hshift.eventually hfactor, hfactor] with j hnext hj
    rw [hnext, hj, Nat.mul_add, Nat.mul_one, pow_add]
    ring
  have hlim : A * B = (rho : ℂ) ^ 2 * A * B :=
    tendsto_nhds_unique ((ha.comp hshift).mul hb) (((ha.const_mul _).mul (hb.comp hshift)).congr' heq.symm)
  have hsquare : (rho : ℂ) ^ 2 = 1 := by
    apply mul_right_cancel₀ (mul_ne_zero hA hB)
    simpa only [mul_assoc, one_mul] using hlim.symm
  have hsquareReal : rho ^ 2 = 1 := by exact_mod_cast hsquare
  have hpos : 0 < rho := by linarith [(abs_lt.mp hrho).1]
  nlinarith

/-- A neighborhood of pointwise dyadic limits is enough to identify an analytic
multiplier on the entire common interval. -/
theorem packet7_rho_eq_one_on_interval_of_dyadic_limits {rho : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hρ : AnalyticOnNhd ℝ rho (Ioo (-r) r))
    (hlocal : ∀ᶠ g in 𝓝 (0 : ℝ), |rho g - 1| < 1 ∧
      ∃ (a e : ℕ → ℂ) (A B : ℂ), Tendsto a atTop (𝓝 A) ∧ A ≠ 0 ∧
        Tendsto e atTop (𝓝 0) ∧ B ≠ 0 ∧
        ∀ᶠ j : ℕ in atTop, a j = (rho g : ℂ) ^ (2 * j) * (B + e j)) :
    EqOn rho (fun _ => 1) (Ioo (-r) r) := by
  apply hρ.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_Ioo _ _).isPreconnected ⟨neg_lt_zero.mpr hr, hr⟩
  filter_upwards [hlocal] with g ⟨hclose, a, e, A, B, ha, hA, he, hB, hfactor⟩
  exact packet7_rho_eq_one_of_dyadic_limits ha hA he hB hfactor hclose

end TiltedIsing.Impl.Reference
