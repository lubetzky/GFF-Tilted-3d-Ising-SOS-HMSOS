-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLowRestSpectrum
public import TiltedIsing.Impl.RG.JetKernelFullSymbolPairing
import Mathlib.Tactic

/-!
# Joint Fourier pairing and the finite sum of all derivative words

 The common product measure is independent of
the derivative words. Absolute convergence permits summing these words
inside the joint integral over the original remaining-leg measures.
-/

public section
open Classical MeasureTheory Filter
open scoped BigOperators Topology
namespace TiltedIsing.Impl.RG

/-- A relative kernel series with a common integrable majorant is itself
integrable. This supplies the integrability needed for finite jet sums. -/
theorem jetKernel_relative_integrable {Z Ω : Type*} [Countable Z] [MeasurableSpace Ω]
    (k : Z → ℂ) (hk : Summable (fun z => ‖k z‖))
    (μ : Measure Ω) (G : Z → Ω → ℂ)
    (hG : ∀ z, AEStronglyMeasurable (G z) μ)
    (g : Ω → ℝ) (hg : Integrable g μ)
    (hbound : ∀ z, ∀ᵐ q ∂μ, ‖G z q‖ ≤ g q) :
    Integrable (fun q => ∑' z, k z * G z q) μ := by
  have hb := ae_all_iff.mpr hbound
  have hs : ∀ᵐ q ∂μ, Summable (fun z => ‖k z * G z q‖) := by
    filter_upwards [hb] with q hq
    exact (hk.mul_right (g q)).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun z => by simpa only [norm_mul] using
        mul_le_mul_of_nonneg_left (hq z) (norm_nonneg _))
  have hm : AEStronglyMeasurable (fun q => ∑' z, k z * G z q) μ := by
    apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset Z))
      (fun s => ?_) (hs.mono fun q hq => hq.of_norm.hasSum)
    exact Finset.aestronglyMeasurable_fun_sum _ (fun z _ => (hG z).const_mul (k z))
  apply (hg.const_mul (∑' z, ‖k z‖)).mono' hm
  filter_upwards [hs, hb] with q hsq hq
  apply (norm_tsum_le_tsum_norm hsq).trans
  rw [← tsum_mul_right]
  exact hsq.tsum_le_tsum (fun z => by
    simpa only [norm_mul] using mul_le_mul_of_nonneg_left (hq z) (norm_nonneg _))
    (hk.mul_right (g q))

/-- The integrand after evaluating the freely summed anchor. -/
@[expose] noncomputable def JetKernel.lowSectorFourier {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) {R : ℝ} {n : ℕ} (φ : JetLowFamily R (n + 1))
    (a : Fin (n + 1) → JetLeg) (q : Fin n → ℂ) : ℂ :=
  jetLatticeFourier (fun b => φ.jetValue 0 (a 0) b)
      (-(jetWordMomentum p a + jetRestMomentum (fun i => (a i).1) q)) *
    (∑' z : RGAnchoredPositionTuple n, K.value (n + 1) a z.val * φ.restIntegrand a z q)

/-- Every ordered-sector Fourier integrand is integrable against the
actual original product measure. -/
theorem JetKernel.lowSectorFourier_integrable {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 1))
    (a : Fin (n + 1) → JetLeg)
    (hK : Summable (fun z : RGAnchoredPositionTuple n => ‖K.value (n + 1) a z.val‖))
    (hφ : Summable (fun b => ‖φ.jetValue 0 (a 0) b‖)) :
    Integrable (K.lowSectorFourier φ a) (φ.restMeasure (fun i => (a i).1)) := by
  have hh := jetKernel_relative_integrable (fun z : RGAnchoredPositionTuple n =>
      K.value (n + 1) a z.val) hK (φ.restMeasure (fun i => (a i).1))
      (φ.restIntegrand a) (φ.restIntegrand_aestronglyMeasurable a)
      (φ.restMajorant a) (φ.restMajorant_integrable a)
      (fun z => Filter.Eventually.of_forall (fun q => (φ.restIntegrand_norm a z q).le))
  apply jetLatticeFourier_integrable_mul _ hφ _ ?_ _ _ hh
  fun_prop [jetRestMomentum, jetSignedCoordinates]

/-- All derivative words of a fixed label sector can be summed inside
one joint integral. All tests are derivatives of the same actual fields. -/
theorem JetKernel.jetSum_sectorForm_eq_integral {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 1))
    (α : Fin (n + 1) → Fin 4)
    (hK : ∀ m : Fin (n + 1) → JetMultiIndex,
      Summable (fun z : RGAnchoredPositionTuple n =>
        ‖K.value (n + 1) (fun i => (α i, m i)) z.val‖))
    (hφ : φ.SummableFirst) :
    (∑ m : Fin (n + 1) → JetMultiIndex,
      K.sectorForm n (fun i => (α i, m i))
        (fun b => φ.jetValue 0 (α 0, m 0) b)
        (fun x => ∏ i : Fin n, φ.jetValue i.succ (α i.succ, m i.succ) (x i.succ))) =
    ∫ q, ∑ m : Fin (n + 1) → JetMultiIndex,
      K.lowSectorFourier φ (fun i => (α i, m i)) q ∂φ.restMeasure α := by
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m _
    exact K.sectorForm_lowRest_pairing n φ _ (hK m) (hφ _)
  · intro m _
    exact K.lowSectorFourier_integrable n φ _ (hK m) (hφ _)

end TiltedIsing.Impl.RG
