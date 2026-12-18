-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFirstFourierPairing
public import TiltedIsing.Impl.RG.JetKernelSpectralForm
import Mathlib.Tactic

/-!
# Full kernel-form pairing for an arbitrary summable first family

 This removes the smooth-density restriction from
the freely summed first leg. The remaining spectral parameter can
be a product of arbitrary finite spectral measures.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The full unpinned form paired against a summable first lattice
field and arbitrary remaining spectral measures. Both the Fermi
character and the relative-position Fourier series are retained. -/
theorem JetKernel.sectorForm_firstFourier_pairing {Ω : Type*} [MeasurableSpace Ω]
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (n : ℕ)
    (a : Fin (n + 1) → JetLeg)
    (hK : Summable (fun z : RGAnchoredPositionTuple n => ‖K.value (n + 1) a z.val‖))
    (A : ℤ × ℤ → ℂ) (hA : Summable (fun b => ‖A b‖))
    (Q : Ω → ℝ × ℝ) (hQ : Measurable Q) (μ : Measure Ω)
    (G : RGAnchoredPositionTuple n → Ω → ℂ)
    (hG : ∀ z, AEStronglyMeasurable (G z) μ)
    (g : Ω → ℝ) (hg : Integrable g μ)
    (hbound : ∀ z, ∀ᵐ q ∂μ, ‖G z q‖ ≤ g q) :
    K.sectorForm n a A (jetSpectralRest n Q μ G) =
      ∫ q, jetLatticeFourier A (-(jetWordMomentum p a + Q q)) *
        (∑' z : RGAnchoredPositionTuple n, K.value (n + 1) a z.val * G z q) ∂μ := by
  have hB (x : Fin (n + 1) → ℤ × ℤ) :
      ‖jetSpectralRest n Q μ G x‖ ≤ ∫ q, g q ∂μ := by
    apply norm_integral_le_of_norm_le hg
    filter_upwards [hbound ((jetPositionAnchorEquiv n) x).2] with q hq
    simpa [norm_mul, Complex.norm_exp] using hq
  rw [K.sectorForm_eq_relative n a hK A hA _ _ hB]
  have hphase (b : ℤ × ℤ) (q : Ω) :
      renormalizedLatticeCharacter (jetWordMomentum p a) b *
        Complex.exp (Complex.I * (momentumPairing (Q q) (rgIntegerDisplacement b) : ℂ)) =
      renormalizedLatticeCharacter (jetWordMomentum p a + Q q) b := by
    simp only [renormalizedLatticeCharacter, ← Complex.exp_add,
      momentumPairing, sourceMomentumDot, Prod.fst_add, Prod.snd_add,
      add_mul, Complex.ofReal_add, mul_add]
    congr 1
    ring
  have hGi (z : RGAnchoredPositionTuple n) : Integrable (G z) μ :=
    hg.mono' (hG z) (hbound z)
  have hi (z : RGAnchoredPositionTuple n) :
      (∑' b : ℤ × ℤ, renormalizedLatticeCharacter (jetWordMomentum p a) b *
        A b * jetSpectralRest n Q μ G (fun i => z.val i + b)) =
      ∫ q, jetLatticeFourier A (-(jetWordMomentum p a + Q q)) * G z q ∂μ := by
    have hh := jetFirstFourier_measure_pairing A hA
      (fun q => jetWordMomentum p a + Q q) (measurable_const.add hQ) μ (G z) (hGi z)
    rw [← hh.tsum_eq]
    apply tsum_congr
    intro b
    rw [jetSpectralRest_translate]
    calc
      _ = A b * (renormalizedLatticeCharacter (jetWordMomentum p a) b *
          ∫ q, Complex.exp (Complex.I *
            (momentumPairing (Q q) (rgIntegerDisplacement b) : ℂ)) * G z q ∂μ) := by ring
      _ = _ := by
        rw [← integral_const_mul]
        congr 1
        apply integral_congr_ae
        filter_upwards with q
        rw [← mul_assoc, hphase]
  simp_rw [hi]
  let C := ∑' b : ℤ × ℤ, ‖A b‖
  let F := fun q => jetLatticeFourier A (-(jetWordMomentum p a + Q q))
  have hF : AEStronglyMeasurable F μ :=
    ((jetLatticeFourier_continuous A hA).measurable.comp
      (measurable_const.add hQ).neg).aestronglyMeasurable
  have hFb (z : RGAnchoredPositionTuple n) : ∀ᵐ q ∂μ, ‖F q * G z q‖ ≤ C * g q := by
    filter_upwards [hbound z] with q hq
    rw [norm_mul]
    exact mul_le_mul (jetLatticeFourier_norm_le A hA _) hq
      (norm_nonneg _) (tsum_nonneg (fun _ => norm_nonneg _))
  have hh := jetKernel_relative_integral
    (fun z : RGAnchoredPositionTuple n => K.value (n + 1) a z.val) hK μ
    (fun z q => F q * G z q) (fun z => hF.mul (hG z))
    (fun q => C * g q) (hg.const_mul C) hFb
  rw [hh.tsum_eq]
  apply integral_congr_ae
  filter_upwards with q
  rw [← tsum_mul_left]
  apply tsum_congr
  intro z
  ring

end TiltedIsing.Impl.RG
