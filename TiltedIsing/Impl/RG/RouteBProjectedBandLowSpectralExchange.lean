-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedBandSpectralExchange
public import TiltedIsing.Impl.RG.JetKernelLowJetProduct
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedPhase
public import TiltedIsing.Impl.RG.RouteBProjectedPreparedRecursion
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Mixed contact exchange for low-field spectral measures -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Weak51

/-- The mixed-contact exchange applies to the product of the two actual
low-field spectral measures, including their integrable jet densities. -/
theorem routeBBandProfile_mixedLocal_lowSpectral_hasSum_zero
    (D : AdaptedInfraredCutoffData) (j : ℕ) {v u : Fin 2} (hvu : v ≠ u)
    (r R : ℝ) (A : ℤ × ℤ → ℂ) (hA : RouteBBandProfile r A)
    (hr : r ≤ momentumTorusDistance (D.shell.p 0) (D.shell.p 1) / 8)
    (φ : JetLowFamily R 2) (a : Fin 2 → JetLeg)
    (hs : ∀ i, ∀ᵐ q ∂(φ i (a i).1).spectralMeasure,
      momentumNorm ((movingNativeChart D).A (q.re, q.im)) ≤
        2 * infraredScale (movingNativeChart D).shell j) :
    let μ := Measure.pi (fun i => (φ i (a i).1).spectralMeasure)
    HasSum (fun z => A z * ∫ q : Fin 2 → ℂ,
      renormalizedLatticeCharacter ((D.shell.p v - D.shell.p u) +
        (((q 0).re, (q 0).im) - ((q 1).re, (q 1).im)))
        (selectedPatchFourierCoord z) *
      (∏ i, ((φ i (a i).1).jet (a i).2).density (q i)) ∂μ) 0 := by
  intro μ
  let (i : Fin 2) : IsFiniteMeasure (φ i (a i).1).spectralMeasure :=
    (φ i (a i).1).finite
  let g (q : Fin 2 → ℂ) := ∏ i, ((φ i (a i).1).jet (a i).2).density (q i)
  have hg : Integrable g μ := by
    apply Integrable.fintype_prod
      (f := fun i : Fin 2 => ((φ i (a i).1).jet (a i).2).density)
    intro i
    have h := ((φ i (a i).1).jet (a i).2).density_integrable
    rwa [JetLowFunction.jet_spectralMeasure] at h
  apply routeBBandProfile_mixedLocal_spectral_hasSum_zero μ D j hvu r A hA hr
    (fun q => ((q 0).re, (q 0).im)) (fun q => ((q 1).re, (q 1).im)) g hg
  · intro z
    have hc : Continuous (fun q : Fin 2 → ℂ =>
        renormalizedLatticeCharacter ((D.shell.p v - D.shell.p u) +
          (((q 0).re, (q 0).im) - ((q 1).re, (q 1).im)))
          (selectedPatchFourierCoord z)) := by
      unfold renormalizedLatticeCharacter sourceMomentumDot rgIntegerDisplacement
      fun_prop
    exact hc.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · exact (Measure.quasiMeasurePreserving_eval
      (fun i => (φ i (a i).1).spectralMeasure) 0).ae (hs 0)
  · exact (Measure.quasiMeasurePreserving_eval
      (fun i => (φ i (a i).1).spectralMeasure) 1).ae (hs 1)

/-- The two canonical field phases at one anchor carry the difference
of the black and white spectral momenta. -/
theorem routeB_mixedLocal_retainedPhase_eq_character
    (v u : Fin 2) (q : Fin 2 → ℂ) (x : ℤ × ℤ) :
    Complex.exp (Complex.I * (sourceRGRetainedTestAngle
      (fun i => ((![jetBlackLabel v, jetWhiteLabel u] i, JetMultiIndex.zero), x)) q : ℂ)) =
      renormalizedLatticeCharacter
        (((q 0).re, (q 0).im) - ((q 1).re, (q 1).im)) x := by
  congr 2
  simp only [sourceRGRetainedTestAngle, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, jetShellSite, Complex.inner, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, renormalizedLatticeCharacter,
    sourceMomentumDot, rgIntegerDisplacement, Prod.fst_sub, Prod.snd_sub]
  fin_cases v <;> fin_cases u <;> norm_num [jetLabelSign, jetBlackLabel, jetWhiteLabel] <;> ring

/-- Smearing the actual two low jets at the source anchor kills a mixed
contact when their spectral supports lie in the two low-field regions. -/
theorem routeBBandProfile_mixedLocal_lowJets_hasSum_zero
    (D : AdaptedInfraredCutoffData) (j : ℕ) {v u : Fin 2} (hvu : v ≠ u)
    (r R : ℝ) (A : ℤ × ℤ → ℂ) (hA : RouteBBandProfile r A)
    (hr : r ≤ momentumTorusDistance (D.shell.p 0) (D.shell.p 1) / 8)
    (φ : JetLowFamily R 2)
    (hs : ∀ i, ∀ᵐ q ∂(φ i (![jetBlackLabel v, jetWhiteLabel u] i)).spectralMeasure,
      momentumNorm ((movingNativeChart D).A (q.re, q.im)) ≤
        2 * infraredScale (movingNativeChart D).shell j) :
    HasSum (fun z => A z * (renormalizedLatticeCharacter (D.shell.p v - D.shell.p u)
      (selectedPatchFourierCoord z) *
      ∏ i, φ.jetValue i (![jetBlackLabel v, jetWhiteLabel u] i, JetMultiIndex.zero)
        (selectedPatchFourierCoord z))) 0 := by
  let a : Fin 2 → JetLeg := fun i => (![jetBlackLabel v, jetWhiteLabel u] i, JetMultiIndex.zero)
  let μ := Measure.pi (fun i => (φ i (a i).1).spectralMeasure)
  have h := routeBBandProfile_mixedLocal_lowSpectral_hasSum_zero D j hvu r R A hA hr φ a hs
  apply h.congr_fun
  intro z
  let x := selectedPatchFourierCoord z
  have hp : (∏ i, φ.jetValue i (a i) x) =
      ∫ q : Fin 2 → ℂ, renormalizedLatticeCharacter
        (((q 0).re, (q 0).im) - ((q 1).re, (q 1).im)) x *
        (∏ i, ((φ i (a i).1).jet (a i).2).density (q i)) ∂μ := by
    rw [JetLowFamily.jetValue_prod_eq_integral]
    apply integral_congr_ae
    filter_upwards with q
    rw [← routeB_mixedLocal_retainedPhase_eq_character v u q x]
    simp only [a, sourceRGRetainedTestAngle, jetShellSite, Complex.ofReal_sum,
      Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib, JetLowFunction.jet_density]
  change A z * (renormalizedLatticeCharacter (D.shell.p v - D.shell.p u) x *
      ∏ i, φ.jetValue i (a i) x) = _
  rw [hp, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  rw [renormalizedLatticeCharacter_add_momentum]
  ring

namespace Weak51.FiniteWindow.TwoRun

open Packet3

/-- The actual removed native source coefficient, tested on two low jets
at its anchor, has zero absolutely convergent smeared sum. -/
theorem packet8RouteBProjected_removedLocal_lowJets_hasSum_zero
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (t : Fin 3)
    {v u : Fin 2} (hvu : v ≠ u) (r R : ℝ) (A : ℤ × ℤ → ℂ)
    (hA : RouteBBandProfile r A)
    (hr : r ≤ momentumTorusDistance (T.native.shell.p 0) (T.native.shell.p 1) / 8)
    (φ : JetLowFamily R 2)
    (hs : ∀ i, ∀ᵐ q ∂(φ i (![jetBlackLabel v, jetWhiteLabel u] i)).spectralMeasure,
      momentumNorm ((movingNativeChart T.native).A (q.re, q.im)) ≤
        2 * infraredScale (movingNativeChart T.native).shell j) :
    HasSum (fun z => A z * ((packet8NativeRunYPhysical T).source (j + 1) (z, t) v u *
      ∏ i, φ.jetValue i (![jetBlackLabel v, jetWhiteLabel u] i, JetMultiIndex.zero)
        (selectedPatchFourierCoord z))) 0 := by
  have h := (routeBBandProfile_mixedLocal_lowJets_hasSum_zero T.native j hvu r R A hA hr φ hs).mul_left
    ((packet8NativeRunYPhysical T).source (j + 1) (0, t) v u)
  simp only [mul_zero] at h
  apply h.congr_fun
  intro z
  have ht := packet8RouteBProjected_removedLocal_translate T j z t hvu
  dsimp only at ht
  simp only [hvu, ite_false] at ht
  have hm : jetWordMomentum T.native.shell.p
      ![(jetBlackLabel v, JetMultiIndex.zero), (jetWhiteLabel u, JetMultiIndex.zero)] =
      T.native.shell.p v - T.native.shell.p u := by
    fin_cases v <;> fin_cases u <;>
      simp [jetWordMomentum, Fin.sum_univ_two, infraredSignedMomentum,
        infraredLabelFlavor, jetBlackLabel, jetWhiteLabel, sub_eq_add_neg]
  rw [hm] at ht
  rw [ht]
  ring

end Weak51.FiniteWindow.TwoRun

end TiltedIsing.Impl.RG
