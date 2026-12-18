-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AllOrderReferenceCutoffFactors
import Mathlib.Tactic

/-!
# Actual infrared-regulated linear propagators

§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]. The two linear dispersions are L₊ and −conj L₊.
The residue (1−χ(Aq/ρ))/L is smooth at every positive infrared scale ρ. Multiplying
by the adapted outer cutoff gives a genuine `ReferenceCutoffFactor`.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open MeasureTheory Set Filter
open scoped SchwartzMap FourierTransform ContDiff Topology

/-- Physical linear coordinates Aq at a cycles-per-unit frequency p. -/
noncomputable def referenceLinearMomentum (C : AdaptedCutoffConvention)
    (p : ReferenceSamplingPlane) : ℝ × ℝ :=
  C.A (referencePairCoordinates ((2 * Real.pi) • p))

/-- The paired pure linear reference dispersions, after converting frequency to physical
quasi-momentum; the minus flavor is fixed by real reflection (§5.4.1 [`sec:infrared-scales`]). -/
noncomputable def referenceLinearDenominator (C : AdaptedCutoffConvention)
    (flavor : Fin 2) (p : ReferenceSamplingPlane) : ℂ :=
  let q := referenceLinearMomentum C p
  let L : ℂ := (q.1 : ℂ) + Complex.I * q.2
  if flavor = 0 then L else -star L

/-- Positive infrared cutoff, with precisely the adapted coordinate matrix. -/
noncomputable def referenceInnerCutoff (C : AdaptedCutoffConvention) (ρ : ℝ)
    (p : ReferenceSamplingPlane) : ℝ :=
  let q := referenceLinearMomentum C p
  C.chi (q.1 / ρ, q.2 / ρ)

private theorem referenceLinearMomentum_ne_zero (C : AdaptedCutoffConvention)
    {p : ReferenceSamplingPlane} (hp : p ≠ 0) : referenceLinearMomentum C p ≠ 0 := by
  intro h
  have he : referencePairCoordinates ((2 * Real.pi) • p) = 0 :=
    C.A_bijective.1 (by simpa [referenceLinearMomentum] using h)
  have hs : (2 * Real.pi) • p = 0 := referencePairCoordinates.injective (by simpa using he)
  exact hp ((smul_eq_zero.mp hs).resolve_left (by positivity))

/-- The only zero of either reference linear dispersion is momentum zero. -/
theorem referenceLinearDenominator_ne_zero (C : AdaptedCutoffConvention)
    (flavor : Fin 2) {p : ReferenceSamplingPlane} (hp : p ≠ 0) :
    referenceLinearDenominator C flavor p ≠ 0 := by
  have hL : ((referenceLinearMomentum C p).1 : ℂ) +
      Complex.I * (referenceLinearMomentum C p).2 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    have hzero : referenceLinearMomentum C p = 0 := by
      ext
      · simpa using hr
      · simpa using hi
    exact referenceLinearMomentum_ne_zero C hp hzero
  unfold referenceLinearDenominator
  split_ifs
  · exact hL
  · exact neg_ne_zero.mpr (star_ne_zero.mpr hL)

/-- The smooth positive-infrared-cutoff residue of the actual linear propagator. -/
noncomputable def referenceLinearResidue (C : AdaptedCutoffConvention) (ρ : ℝ)
    (flavor : Fin 2) (p : ReferenceSamplingPlane) : ℂ :=
  (1 - (referenceInnerCutoff C ρ p : ℂ)) / referenceLinearDenominator C flavor p

/-- The inner plateau removes the singularity of 1/L at momentum zero. -/
theorem referenceLinearResidue_contDiff (C : AdaptedCutoffConvention)
    (ρ : ℝ) (hρ : 0 < ρ) (flavor : Fin 2) :
    ContDiff ℝ ∞ (referenceLinearResidue C ρ flavor) := by
  have hcut : ContDiff ℝ ∞ (referenceInnerCutoff C ρ) := by
    unfold referenceInnerCutoff referenceLinearMomentum
    exact C.chi_gevreyTwo.1.comp (by fun_prop)
  have hden : ContDiff ℝ ∞ (referenceLinearDenominator C flavor) := by
    have hq : ContDiff ℝ ∞ (referenceLinearMomentum C) := by
      unfold referenceLinearMomentum; fun_prop
    have hplus : ContDiff ℝ ∞ (fun p => ((referenceLinearMomentum C p).1 : ℂ) +
        Complex.I * (referenceLinearMomentum C p).2) :=
      (Complex.ofRealCLM.contDiff.comp hq.fst).add
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hq.snd))
    unfold referenceLinearDenominator
    split_ifs
    · exact hplus
    · exact (Complex.conjCLE.contDiff.comp hplus).neg
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p = 0
  · subst p
    have hc : Continuous (fun p : ReferenceSamplingPlane =>
        momentumNorm (referenceLinearMomentum C p)) := by
      unfold referenceLinearMomentum
      fun_prop [momentumNorm]
    have hU : {p : ReferenceSamplingPlane |
        momentumNorm (referenceLinearMomentum C p) < ρ} ∈ 𝓝 0 := by
      apply (isOpen_lt hc continuous_const).mem_nhds
      simpa [referenceLinearMomentum, momentumNorm] using hρ
    apply (show ContDiffAt ℝ ∞ (fun _ : ReferenceSamplingPlane => (0 : ℂ)) 0 from
      contDiffAt_const).congr_of_eventuallyEq
    filter_upwards [hU] with p hp
    have hn : momentumNorm ((referenceLinearMomentum C p).1 / ρ,
        (referenceLinearMomentum C p).2 / ρ) ≤ 1 := by
      rw [momentumNorm_div _ _ hρ]
      exact (div_le_one hρ).mpr hp.le
    have hone : referenceInnerCutoff C ρ p = 1 := C.chi_one _ hn
    simp [referenceLinearResidue, hone]
  · have hn : ContDiff ℝ ∞ (fun q : ReferenceSamplingPlane =>
        (1 : ℂ) - (referenceInnerCutoff C ρ q : ℂ)) :=
      contDiff_const.sub (Complex.ofRealCLM.contDiff.comp hcut)
    change ContDiffAt ℝ ∞ (fun q =>
      ((1 : ℂ) - (referenceInnerCutoff C ρ q : ℂ)) *
        (referenceLinearDenominator C flavor q)⁻¹) p
    exact hn.contDiffAt.mul (hden.contDiffAt.inv (referenceLinearDenominator_ne_zero C flavor hp))

/-- The actual regulated linear covariance belongs to the source-facing cutoff-factor
carrier, without any assumed support estimate or Schwartz estimate. -/
noncomputable def referenceLinearFactor (C : AdaptedCutoffConvention)
    (ρ : ℝ) (hρ : 0 < ρ) (flavor : Fin 2) : ReferenceCutoffFactor C where
  residue := referenceLinearResidue C ρ flavor
  smooth := referenceLinearResidue_contDiff C ρ hρ flavor

/-- The resulting multiplier is the actual outer-cutoff, infrared-regulated linear
reference multiplier, not an abstract assignment of a Fourier amplitude. -/
theorem referenceLinearFactor_multiplier (C : AdaptedCutoffConvention)
    (ρ : ℝ) (hρ : 0 < ρ) (flavor : Fin 2) (p : ReferenceSamplingPlane) :
    (referenceLinearFactor C ρ hρ flavor).multiplier C p =
      (referenceAdaptedFrequencyCutoff C p : ℂ) *
        (1 - (referenceInnerCutoff C ρ p : ℂ)) / referenceLinearDenominator C flavor p := by
  simp only [ReferenceCutoffFactor.multiplier, referenceLinearFactor, referenceLinearResidue]
  ring

/-- The constructed paired denominators are exactly the linear dispersions, in
physical quasi-momenta, for the convention extracted from the shell data. -/
theorem referenceLinearDenominator_eq_linearDispersion
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (flavor : Fin 2) (p : ReferenceSamplingPlane) :
    referenceLinearDenominator (D.cutoffConvention hdet) flavor p =
      linearDispersion D.shell flavor (referencePairCoordinates ((2 * Real.pi) • p)) := by
  fin_cases flavor
  · change referenceLinearDenominator (D.cutoffConvention hdet) 0 p =
      linearDispersion D.shell 0 (referencePairCoordinates ((2 * Real.pi) • p))
    rw [D.linear_plus_coordinates]
    rfl
  · change referenceLinearDenominator (D.cutoffConvention hdet) 1 p =
      linearDispersion D.shell 1 (referencePairCoordinates ((2 * Real.pi) • p))
    rw [D.linear_minus_reflection, D.linear_plus_coordinates]
    rfl

/-- The outer cutoff in the factor carrier is the actual adapted cutoff, at the initial
scale of the shell construction. -/
theorem referenceAdaptedFrequencyCutoff_eq_adaptedInfraredCutoff
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2) (p : ReferenceSamplingPlane) :
    referenceAdaptedFrequencyCutoff (D.cutoffConvention hdet) p =
      adaptedInfraredCutoff D 0 (referencePairCoordinates ((2 * Real.pi) • p)) := by
  unfold referenceAdaptedFrequencyCutoff
  rw [← allOrderReferenceSampling_cutoffIdentification]
  exact (allOrderReferenceSampling_internalCutoffIdentification D hdet).2.2.2.2 _ _

/-- With a genuinely smaller infrared cutoff, the product regulator is exactly the
usual difference of the outer and inner adapted cutoffs (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem referenceLinearFactor_multiplier_eq_cutoffDifference
    (C : AdaptedCutoffConvention) (ρ : ℝ) (hρ : 0 < ρ)
    (hscale : 2 * ρ ≤ C.s0.1) (flavor : Fin 2) (p : ReferenceSamplingPlane) :
    (referenceLinearFactor C ρ hρ flavor).multiplier C p =
      ((referenceAdaptedFrequencyCutoff C p : ℂ) - (referenceInnerCutoff C ρ p : ℂ)) /
        referenceLinearDenominator C flavor p := by
  have hone : referenceInnerCutoff C ρ p ≠ 0 → referenceAdaptedFrequencyCutoff C p = 1 := by
    intro hn
    have hr : momentumNorm (referenceLinearMomentum C p) < 2 * ρ := by
      by_contra h
      apply hn
      apply C.chi_zero
      rw [momentumNorm_div _ _ hρ]
      exact (le_div_iff₀ hρ).mpr (by linarith)
    have hnorm : momentumNorm ((referenceLinearMomentum C p).1 / C.s0.1,
        (referenceLinearMomentum C p).2 / C.s0.1) ≤ 1 := by
      rw [momentumNorm_div _ _ C.s0.property]
      exact (div_le_one C.s0.property).mpr (by linarith)
    simpa [referenceAdaptedFrequencyCutoff, adaptedDispersionCutoff, referenceLinearMomentum]
      using C.chi_one _ hnorm
  rw [referenceLinearFactor_multiplier]
  congr 1
  by_cases hi : referenceInnerCutoff C ρ p = 0
  · simp [hi]
  · simp [hone hi]

end TiltedIsing.Impl.RG

