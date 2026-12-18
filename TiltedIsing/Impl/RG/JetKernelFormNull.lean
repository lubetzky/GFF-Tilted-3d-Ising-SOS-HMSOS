-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSpectralForm
public import TiltedIsing.Impl.RG.JetKernelNormSummability
public import TiltedIsing.Impl.RG.JetKernelNullPairing
import Mathlib.Tactic

/-!
# Cross-flavor nullness of the full kernel form

§5.4.1 [`sec:infrared-scales`]. This is a vanishing of the full
position sum, with arbitrary relative coefficients and arbitrary
remaining spectral measures. It does not assert pointwise vanishing of
the position kernel. Absolute convergence follows from the jet norm.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- Total Fermi momentum in a black/white quadratic sector, with
arbitrary derivative labels on both occurrences. -/
theorem jetWordMomentum_quadratic (p : Fin 2 → ℝ × ℝ) (w w' : Fin 2)
    (m m' : JetMultiIndex) :
    jetWordMomentum p ![(jetBlackLabel w, m), (jetWhiteLabel w', m')] = p w - p w' := by
  fin_cases w <;> fin_cases w' <;>
    simp [jetWordMomentum, Fin.sum_univ_two, jetBlackLabel, jetWhiteLabel,
      infraredLabelFlavor, infraredSignedMomentum, sub_eq_add_neg]

/-- Cross-flavor quadratic sectors have zero full form against one
summable density and a joint low spectral family. `G` may retain any
relative Fourier factors and white-jet multipliers. -/
theorem JetKernel.FiniteAt.crossFlavor_sectorForm_zero {Ω : Type*} [MeasurableSpace Ω]
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (R : ℝ)
    (hsep : ∀ w w', w ≠ w' → 2 * R < momentumTorusDistance (p w) (p w'))
    (w w' : Fin 2) (hne : w ≠ w') (m m' : JetMultiIndex)
    (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0)
    (hsupp : ∀ q, f q ≠ 0 → momentumNorm q ≤ R)
    (Q : Ω → ℝ × ℝ) (hQ : Measurable Q) (μ : Measure Ω)
    (hlow : ∀ᵐ q ∂μ, momentumNorm (Q q) ≤ R)
    (G : RGAnchoredPositionTuple 1 → Ω → ℂ)
    (hG : ∀ z, AEStronglyMeasurable (G z) μ)
    (g : Ω → ℝ) (hg : Integrable g μ)
    (hbound : ∀ z, ∀ᵐ q ∂μ, ‖G z q‖ ≤ g q) :
    K.sectorForm 1 ![(jetBlackLabel w, m), (jetWhiteLabel w', m')]
      (jetDensityLattice f) (jetSpectralRest 1 (fun q => -Q q) μ G) = 0 := by
  rw [K.sectorForm_density_pairing 1 _ (hK.pinned_summable hκ hρ hs 0 _)
    f hf hz (fun q => -Q q) hQ.neg μ G hG g hg hbound]
  rw [jetWordMomentum_quadratic]
  apply integral_eq_zero_of_ae
  filter_upwards [hlow] with q hq
  have hh := jetDensityPeriodization_crossFlavor p R hsep f hsupp w' w
    hne.symm (-(Q q)) (by simpa [momentumNorm] using hq)
  have he : -(Q q) - (p w' - p w) = p w - p w' + -(Q q) := by abel
  rw [he] at hh
  rw [hh, zero_mul]
  rfl

/-- Deleting a cross-flavor sector leaves the full spectral form
unchanged. This is the form identity for N on this ordered sector. -/
theorem JetKernel.FiniteAt.reduce_crossFlavor_sectorForm {Ω : Type*} [MeasurableSpace Ω]
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (R : ℝ)
    (hsep : ∀ w w', w ≠ w' → 2 * R < momentumTorusDistance (p w) (p w'))
    (w w' : Fin 2) (hne : w ≠ w') (m m' : JetMultiIndex)
    (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0)
    (hsupp : ∀ q, f q ≠ 0 → momentumNorm q ≤ R)
    (Q : Ω → ℝ × ℝ) (hQ : Measurable Q) (μ : Measure Ω)
    (hlow : ∀ᵐ q ∂μ, momentumNorm (Q q) ≤ R)
    (G : RGAnchoredPositionTuple 1 → Ω → ℂ)
    (hG : ∀ z, AEStronglyMeasurable (G z) μ)
    (g : Ω → ℝ) (hg : Integrable g μ)
    (hbound : ∀ z, ∀ᵐ q ∂μ, ‖G z q‖ ≤ g q) :
    K.reduce.sectorForm 1 ![(jetBlackLabel w, m), (jetWhiteLabel w', m')]
      (jetDensityLattice f) (jetSpectralRest 1 (fun q => -Q q) μ G) =
    K.sectorForm 1 ![(jetBlackLabel w, m), (jetWhiteLabel w', m')]
      (jetDensityLattice f) (jetSpectralRest 1 (fun q => -Q q) μ G) := by
  rw [hK.crossFlavor_sectorForm_zero hκ hρ hs R hsep w w' hne m m'
    f hf hz hsupp Q hQ μ hlow G hG g hg hbound]
  have hfl : infraredLabelFlavor (jetBlackLabel w) ≠
      infraredLabelFlavor (jetWhiteLabel w') := by
    fin_cases w <;> fin_cases w' <;>
      simp_all [jetBlackLabel, jetWhiteLabel, infraredLabelFlavor]
  have hcross : jetCrossQuadratic ![(jetBlackLabel w, m), (jetWhiteLabel w', m')] :=
    (jetCrossQuadratic_two _).mpr (by simpa using hfl)
  simp only [JetKernel.sectorForm, JetKernel.reduce, if_pos hcross, zero_mul, tsum_zero]

end TiltedIsing.Impl.RG
