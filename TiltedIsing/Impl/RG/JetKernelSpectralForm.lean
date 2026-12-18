-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFormPairing
import Mathlib.Tactic

/-!
# The unpinned form paired against spectral families

The proof of Lemma 5.30 [`lem:source-endpoints-localization`]. A joint spectral parameter represents
all legs except the summable leg. Its total signed momentum is `Q`, and
its relative-position Fourier factor is `G`. The theorem below includes
the full position sum, its change of variables, the Fermi character,
the anchor Fourier series, and the relative-position/spectral Fubini step.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- The lattice values of the summable density, with normalized inverse
Fourier transform. The reflected argument selects `f(Q)` in the pairing. -/
@[expose] noncomputable def jetDensityLattice (f : ℝ × ℝ → ℂ) (b : ℤ × ℤ) : ℂ :=
  shellInverseFourierInterpolation f (-(b.1 : ℝ), -(b.2 : ℝ))

/-- Smooth central-chart densities give a summable field on the lattice. -/
theorem jetDensityLattice_summable (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0) :
    Summable (fun b : ℤ × ℤ => ‖jetDensityLattice f b‖) := by
  exact (finTwoArrowEquiv ℤ).summable_iff.mp (jetDensity_lattice_summable f hf hz)

/-- Lattice Fourier pairing in the position coordinate type of kernels. -/
theorem jetDensityLattice_pairing {Ω : Type*} [MeasurableSpace Ω]
    (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0)
    (Q : Ω → ℝ × ℝ) (hQ : Measurable Q)
    (μ : Measure Ω) (g : Ω → ℂ) (hg : Integrable g μ) :
    HasSum (fun b : ℤ × ℤ => jetDensityLattice f b * ∫ q,
      Complex.exp (Complex.I * (momentumPairing (Q q) (rgIntegerDisplacement b) : ℂ)) *
        g q ∂μ) (∫ q, jetDensityPeriodization f (Q q) * g q ∂μ) := by
  exact (finTwoArrowEquiv ℤ).hasSum_iff.mp (jetDensity_measure_pairing f hf hz Q hQ μ g hg)

/-- The remaining spectral family, in full position coordinates. For
products of low fields `Q` is the total signed momentum and `G` contains
their relative Fourier phases and jet multipliers. -/
@[expose] noncomputable def jetSpectralRest {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (Q : Ω → ℝ × ℝ) (μ : Measure Ω)
    (G : RGAnchoredPositionTuple n → Ω → ℂ)
    (x : Fin (n + 1) → ℤ × ℤ) : ℂ :=
  ∫ q, Complex.exp (Complex.I *
    (momentumPairing (Q q) (rgIntegerDisplacement (x 0)) : ℂ)) *
      G ((jetPositionAnchorEquiv n) x).2 q ∂μ

/-- The relative coordinates really are invariant under translating
the whole configuration; no distinguished position is fixed in the form. -/
theorem jetSpectralRest_translate {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (Q : Ω → ℝ × ℝ) (μ : Measure Ω)
    (G : RGAnchoredPositionTuple n → Ω → ℂ)
    (z : RGAnchoredPositionTuple n) (b : ℤ × ℤ) :
    jetSpectralRest n Q μ G (fun i => z.val i + b) =
      ∫ q, Complex.exp (Complex.I *
        (momentumPairing (Q q) (rgIntegerDisplacement b) : ℂ)) * G z q ∂μ := by
  have hz : z.val 0 = 0 := z.property
  have he : ((jetPositionAnchorEquiv n) (fun i => z.val i + b)).2 = z := by
    apply Subtype.ext
    funext i
    change z.val i + b - (z.val 0 + b) = z.val i
    simp only [hz, zero_add, add_sub_cancel_right]
  simp only [jetSpectralRest, hz, zero_add, he]

/-- Full-position kernel-form pairing with a joint spectral family.
The conserved total Fermi momentum is added before periodization.
The periodized density vanishes automatically on sectors with no
physical spectral point; no selector is assigned by definition. -/
theorem JetKernel.sectorForm_density_pairing {Ω : Type*} [MeasurableSpace Ω]
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (n : ℕ)
    (a : Fin (n + 1) → JetLeg)
    (hK : Summable (fun z : RGAnchoredPositionTuple n => ‖K.value (n + 1) a z.val‖))
    (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0)
    (Q : Ω → ℝ × ℝ) (hQ : Measurable Q) (μ : Measure Ω)
    (G : RGAnchoredPositionTuple n → Ω → ℂ)
    (hG : ∀ z, AEStronglyMeasurable (G z) μ)
    (g : Ω → ℝ) (hg : Integrable g μ)
    (hbound : ∀ z, ∀ᵐ q ∂μ, ‖G z q‖ ≤ g q) :
    K.sectorForm n a (jetDensityLattice f) (jetSpectralRest n Q μ G) =
      ∫ q, jetDensityPeriodization f (jetWordMomentum p a + Q q) *
        (∑' z : RGAnchoredPositionTuple n, K.value (n + 1) a z.val * G z q) ∂μ := by
  have hB (x : Fin (n + 1) → ℤ × ℤ) :
      ‖jetSpectralRest n Q μ G x‖ ≤ ∫ q, g q ∂μ := by
    apply norm_integral_le_of_norm_le hg
    filter_upwards [hbound ((jetPositionAnchorEquiv n) x).2] with q hq
    simpa [norm_mul, Complex.norm_exp] using hq
  rw [K.sectorForm_eq_relative n a hK _ (jetDensityLattice_summable f hf hz)
    _ _ hB]
  have hphase (b : ℤ × ℤ) (q : Ω) :
      renormalizedLatticeCharacter (jetWordMomentum p a) b *
        Complex.exp (Complex.I * (momentumPairing (Q q) (rgIntegerDisplacement b) : ℂ)) =
      Complex.exp (Complex.I *
        (momentumPairing (jetWordMomentum p a + Q q) (rgIntegerDisplacement b) : ℂ)) := by
    simp only [renormalizedLatticeCharacter, ← Complex.exp_add, momentumPairing,
      sourceMomentumDot, Prod.fst_add, Prod.snd_add, add_mul, Complex.ofReal_add, mul_add]
    congr 1
    ring
  have hGi (z : RGAnchoredPositionTuple n) : Integrable (G z) μ :=
    hg.mono' (hG z) (hbound z)
  have hi (z : RGAnchoredPositionTuple n) :
      (∑' b : ℤ × ℤ, renormalizedLatticeCharacter (jetWordMomentum p a) b *
        jetDensityLattice f b * jetSpectralRest n Q μ G (fun i => z.val i + b)) =
        ∫ q, jetDensityPeriodization f (jetWordMomentum p a + Q q) * G z q ∂μ := by
    have hh := jetDensityLattice_pairing f hf hz
      (fun q => jetWordMomentum p a + Q q) (measurable_const.add hQ) μ _ (hGi z)
    rw [← hh.tsum_eq]
    apply tsum_congr
    intro b
    rw [jetSpectralRest_translate]
    calc
      _ = jetDensityLattice f b * (renormalizedLatticeCharacter (jetWordMomentum p a) b *
          ∫ q, Complex.exp (Complex.I *
            (momentumPairing (Q q) (rgIntegerDisplacement b) : ℂ)) * G z q ∂μ) := by ring
      _ = _ := by
        rw [← integral_const_mul]
        congr 1
        apply integral_congr_ae
        filter_upwards with q
        rw [← mul_assoc, hphase]

  simp_rw [hi]
  have hh := K.relative_density_pairing n a hK f hf hz
    (fun q => jetWordMomentum p a + Q q) (measurable_const.add hQ) μ G hG g hg hbound
  simpa only [(jetDensity_measure_pairing f hf hz
    (fun q => jetWordMomentum p a + Q q) (measurable_const.add hQ) μ _ (hGi _)).tsum_eq]
    using hh

end TiltedIsing.Impl.RG
