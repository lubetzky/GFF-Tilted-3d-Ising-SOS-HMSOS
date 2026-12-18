-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeRoute
public import TiltedIsing.Impl.Reference.GMT17NativeCutoffScalar
public import TiltedIsing.Impl.RG.ReferenceDensityHistory
import Mathlib.Tactic

/-! # Appendix C.3 reference run

The oriented dispersion and the unit bare field factor are those of the
selected chart. The Appendix C.3 profile is shared by the UV regulator and
the retained IR covariance. The IR radius carries the scale conversion.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The oriented velocities of the native chart with unit bare field factor
and the normalized Appendix C.3 profile. -/
noncomputable def packet7C3Parameters (G : AdaptedInfraredCutoffData) : GMT20Parameters :=
  { packet7Parameters G with chi := GMT17Native.chartProfile }

/-- The discriminant in the reference field and coupling conversions
is the determinant of the oriented selected dispersion. -/
theorem packet7C3_discriminant_eq (G : AdaptedInfraredCutoffData) :
    (packet7C3Parameters G).discriminant = (referenceLatticeOrientedMatrix G).det := by
  simp only [packet7C3Parameters, packet7Parameters, gmt20ProjectParameters,
    GMT20Parameters.discriminant, Matrix.det_fin_two]
  ring

/-- The bare fields in the native vertex and the GMT20 separated-point input have the same unit factor. -/
theorem packet7C3_bareField_eq_one (G : AdaptedInfraredCutoffData) :
    (packet7C3Parameters G).Z = 1 := rfl

/-- The same Appendix C.3 profile in the native UV interface. -/
noncomputable def packet7C3UVProfile : GMT20NativeUVProfile where
  toFun := GMT17Native.chartProfile
  smooth := GMT17Native.chartProfile.smooth
  range r := ⟨GMT17Native.chartProfile.nonneg r, GMT17Native.chartProfile.le_one r⟩
  eq_one := GMT17Native.chartProfile.eq_one
  eq_zero := GMT17Native.chartProfile.eq_zero

/-- The restart and the GMT20 separated-point input put the same multiplier on each UV mode. -/
theorem packet7C3_uvCutoff_eq (G : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ) (n : ℤ × ℤ) :
    packet7C3UVProfile.cutoff (packet7C3Parameters G) L N n =
      (packet7C3Parameters G).uvCutoff L N n := rfl

/-- The IR dilation is in the radius and leaves the scalar profile normalized. -/
theorem packet7C3_irProfile_eq (G : AdaptedInfraredCutoffData) (r : ℝ) :
    (packet7C3Parameters G).irProfile (packet7InitialRadius G) r =
      GMT17Native.chartProfile (Real.sqrt (referenceLatticeOrientedMatrix G).det * r /
        G.shell.dStar.val) := by
  change GMT17Native.chartProfile (2 * r / (2 * G.shell.dStar.val / _)) = _
  congr 1
  field_simp [G.shell.dStar.property.ne',
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos G)).ne']

/-- Evaluating the native scale-zero profile at a reduced radius gives
the cumulative profile at the corresponding infrared depth. -/
theorem packet7C3_irCutoff_at_radius (G : AdaptedInfraredCutoffData)
    (k : ℕ) (q : ℝ × ℝ) :
    (packet7C3Parameters G).irCutoff (packet7InitialRadius G / (2 : ℝ)^k) 0 q =
      (packet7C3Parameters G).irCutoff (packet7InitialRadius G) k q := by
  unfold GMT20Parameters.irCutoff GMT20Parameters.irProfile
  simp only [pow_zero, one_mul]
  congr 1
  have hpow : (2 : ℝ)^k ≠ 0 := by positivity
  have hradius : packet7InitialRadius G ≠ 0 := by
    unfold packet7InitialRadius
    exact (div_pos (mul_pos (by norm_num) G.shell.dStar.property)
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos G))).ne'
  field_simp

/-- The unit-width native potential in the adapted coordinate of the GMT20 separated-point input. -/
theorem packet7C3_gaussian_eq (G : AdaptedInfraredCutoffData) (x : ℝ × ℝ) :
    packet7Gaussian.toFun ((packet7C3Parameters G).chartTranspose x) =
      (packet7C3Parameters G).adaptedPotential x := by
  simp [packet7Gaussian, gmt20NativeUVWidthGaussian, referenceLatticeWardDilatedGaussian,
    GMT20Parameters.adaptedPotential, gaussianPotential, gmt20GaussianPotential]

/-- The native outgoing quartic in original dimer coupling units.
The native recursion uses fields with covariance symbol `D̄_ω`, so its bare
coupling equals `lam` in the GMT20 separated-point input and the unit-symbol coupling is `g / Δ`. -/
noncomputable def packet7C3Quartic (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) : ℂ :=
  gmt20NativeQuartic (packet7C3Parameters D) packet7C3UVProfile
    (packet7InitialRadius D) packet7Gaussian g j

/-- The native running field factor on the same restart as `packet7C3Quartic`. -/
noncomputable def packet7C3Field (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) : ℂ :=
  gmt20NativeField (packet7C3Parameters D) packet7C3UVProfile
    (packet7InitialRadius D) packet7Gaussian g j

/-- The raw diagonal coefficient before division by the outgoing field. -/
noncomputable def packet7C3RawDensity (D : AdaptedInfraredCutoffData) (g : ℝ)
    (j : ℕ) (w : ℤˣ) : ℂ :=
  gmt20NativeRawSource (packet7C3Parameters D) packet7C3UVProfile
    (packet7InitialRadius D) packet7Gaussian g w w j

/-- The local coefficient of the native unit density in outgoing field units.
The native chirality is in the oriented chart. -/
noncomputable def packet7C3OutgoingDensity (D : AdaptedInfraredCutoffData) (g : ℝ)
    (j : ℕ) (w : ℤˣ) : ℂ :=
  packet7C3RawDensity D g j w / packet7C3Field D g (j + 1)

/-- The native density calibrated by its initial outgoing readout. -/
noncomputable def packet7C3Density (D : AdaptedInfraredCutoffData) (g : ℝ)
    (j : ℕ) (w : ℤˣ) : ℂ :=
  packet7C3OutgoingDensity D g j w / packet7C3OutgoingDensity D g 0 w

/-- R0 for the chart family `D` on the fixed compact parameter set.
The inverse is evaluated at the selected flow's limiting quartic in the same units. -/
def Packet7C3NativeCouplingSelection {ι : Type*} (D : ι → AdaptedInfraredCutoffData) : Prop :=
  ∃ r s C : ℝ, 0 < r ∧ 0 < s ∧ 0 < C ∧
    ∀ i, ∃ F G : ℝ → ℝ,
      AnalyticOnNhd ℝ F (Ioo (-r) r) ∧
      AnalyticOnNhd ℝ G (Ioo (-s) s) ∧
      InjOn F (Ioo (-r) r) ∧
      (∀ g, |g| < r → |F g - g| ≤ C * |g| ^ 2 ∧
        (∀ j, (packet7C3Quartic (D i) g j).im = 0) ∧
        Tendsto (packet7C3Quartic (D i) g) atTop (𝓝 (F g : ℂ))) ∧
      ∀ ell, |ell| < s → |G ell| < r ∧ |G ell| ≤ C * |ell| ∧ F (G ell) = ell ∧
        Tendsto (packet7C3Quartic (D i) (G ell)) atTop (𝓝 (ell : ℂ))

/-- R1 for the native one-source recursion. `rho` is the multiplier to be
measured using the separated correlation. The same interval serves every chart. -/
def Packet7C3NativeOneSourceHalfRate {ι : Type*} (D : ι → AdaptedInfraredCutoffData)
    (r : ℝ) (rho : ι → ℤˣ → ℝ → ℝ) : Prop :=
  0 < r ∧ ∃ C : ℝ, 0 < C ∧ ∀ i w,
    AnalyticOnNhd ℝ (rho i w) (Ioo (-r) r) ∧ ∀ g, |g| < r →
      (∀ j, 0 < (packet7C3Field (D i) g j).re ∧ (packet7C3Field (D i) g j).im = 0) ∧
      packet7C3OutgoingDensity (D i) g 0 w ≠ 0 ∧
      |rho i w g - 1| < 1 ∧ |rho i w g - 1| ≤ C * |g| ∧
      ∃ b : ℂ, b ≠ 0 ∧ ‖b - 1‖ ≤ C * |g| ∧
        ∃ e : ℕ → ℂ, ∀ j,
          packet7C3Density (D i) g j w = b * (rho i w g : ℂ) ^ j * (1 + e j) ∧
          ‖e j‖ ≤ C * |g| * (2 : ℝ) ^ (-(j : ℝ) / 2)

/-- The first oriented flavour is plus and the second is minus. -/
def packet7C3Chirality (ω : Fin 2) : ℤˣ :=
  if ω = 0 then 1 else -1

/-- Package the actual readouts of the run on its analytic interval.
Extend the readouts by evaluation at the free coupling off that interval. -/
noncomputable def packet7C3ReferenceDensityHistory (G : AdaptedInfraredCutoffData)
    (select : ℝ → ℝ) (r : ℝ) (hr : 0 < r)
    (hfield : ∀ g, |g| < r → ∀ j, 0 < (packet7C3Field G g j).re) :
    Packet8ReferenceDensityHistory G := by
  let extend := fun g : ℝ => if |g| < r then g else 0
  have h (g : ℝ) : |extend g| < r := by
    by_cases hg : |g| < r
    · simp [extend, hg]
    · simpa [extend, hg] using hr
  exact {
    coupling := select
    quartic g j := (packet7C3Quartic G (extend g) j).re
    field g j := ⟨(packet7C3Field G (extend g) j).re, hfield _ (h g) j⟩
    rawDensity g j ω := packet7C3RawDensity G (extend g) j (packet7C3Chirality (referenceLatticeOrientedFlavor G ω))
  }

/-- On the common interval the normalized density is the native
normalized density in the corresponding oriented chirality. -/
theorem packet7C3ReferenceDensityHistory_density (G : AdaptedInfraredCutoffData)
    (select : ℝ → ℝ) {r : ℝ} (hr : 0 < r)
    (hfield : ∀ g, |g| < r → ∀ j, 0 < (packet7C3Field G g j).re)
    {g : ℝ} (hg : |g| < r) (hreal : ∀ j, (packet7C3Field G g j).im = 0)
    (j : ℕ) (ω : Fin 2) :
    (packet7C3ReferenceDensityHistory G select r hr hfield).density g j ω =
      packet7C3Density G g j (packet7C3Chirality (referenceLatticeOrientedFlavor G ω)) := by
  have hcast (k : ℕ) : ((packet7C3Field G g k).re : ℂ) = packet7C3Field G g k :=
    Complex.ext (by simp) (by simp [hreal k])
  simp only [Packet8ReferenceDensityHistory.density, packet7C3ReferenceDensityHistory,
    ite_eq_left hg, packet7C3Density, packet7C3OutgoingDensity, hcast]

end TiltedIsing.Impl.Reference
