-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceUnitSource
import Mathlib.Tactic

/-! # Ordinary limits from the signed smooth Gaussian jets

§5.7.1 [`sec:sharp-source-flow`]. The normalization must use the incoming scalar
increment and the *following* readout in the second coordinate.
The signed pre-trim limit at two successive scales suffices.
-/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

variable {D : AdaptedInfraredCutoffData} {g : ℝ}

/-- The scalar quotient read from the sampled state at scale `j`.
At scale zero the incoming increment is conventionally zero even
if the UV pre-trim jet has a kinetic component. -/
private theorem o4SampledHistory_z_succ (V : JetKernel D.shell.p) (j : ℕ) :
    (o4SampledHistory D V (j+1)).z =
      (((o4SampledHistory D V (j+1)).pretrim.localReadout (infraredScale D.shell (j+1))).slope 0 0 /
        linearDispersion D.shell 0 (jetMomentumBasis 0)).re := rfl

/-- The two signed pre-trim coordinates whose UV limits identify
the finite-square and sampled histories (§5.7.1 [`sec:sharp-source-flow`]). -/
@[expose] def O4PretrimLimits (D : AdaptedInfraredCutoffData) (g : ℝ)
    (V : JetKernel D.shell.p) : Prop :=
  ∀ j : ℕ,
    let a := (o4SampledHistory D V j).pretrim.localReadout (infraredScale D.shell j)
    let u := (a.slope 0 0 / linearDispersion D.shell 0 (jetMomentumBasis 0)).re
    Tendsto (fun N => let b := o4GaussianJets D g N j
      ((o4Det D : ℂ) * b.quartic, (gmt20MatchingParameters D).scalarRatio b))
      atTop (𝓝 (a.quartic, (u : ℂ)))

/-- The cutoff kinetic bound passes to the incoming sampled increments.
It guarantees positivity of every limiting absorption denominator. -/
theorem o4SampledHistory_z_abs_le_of_pretrimLimits (V : JetKernel D.shell.p)
    (hjet : O4PretrimLimits D g V)
    (hsmall : ∀ N j : ℕ, j ≠ 0 →
      ‖(gmt20MatchingParameters D).scalarRatio (o4GaussianJets D g N j)‖ < 1/2) :
    ∀ j, |(o4SampledHistory D V j).z| ≤ 1/2 := by
  intro j
  cases j with
  | zero => norm_num [o4SampledHistory]
  | succ j =>
    rw [o4SampledHistory_z_succ]
    have hs := (hjet (j+1)).snd_nhds.norm
    have h := le_of_tendsto' hs fun N => (hsmall N (j+1) (Nat.succ_ne_zero j)).le
    simpa only [Complex.norm_real, Real.norm_eq_abs] using h

/-- The signed UV limit implies the normalized ordinary pair limit.
The first coordinate uses the current absorption and the second
reads the scalar ratio one shell later. -/
theorem o4CutoffOrdinary_tendsto_of_pretrimLimits (V : JetKernel D.shell.p)
    (hjet : O4PretrimLimits D g V)
    (hpos : ∀ j, 0 < 1 + (o4SampledHistory D V j).z) (j : ℕ) :
    let X := o4SampledHistory D V
    let a := (X j).pretrim.localReadout (infraredScale D.shell j)
    Tendsto (fun N => o4CutoffOrdinary D g N j) atTop
      (𝓝 (a.quartic.re / (1 + (X j).z)^2, (X (j+1)).z)) := by
  intro X a
  let z (N : ℕ) : ℂ := if j = 0 then 0 else
    (gmt20MatchingParameters D).scalarRatio (o4GaussianJets D g N j)
  have hz : Tendsto z atTop (𝓝 ((X j).z : ℂ)) := by
    cases j with
    | zero =>
      simp [z, X, o4SampledHistory]
    | succ k =>
      rw [show (X (k+1)).z = _ from o4SampledHistory_z_succ V k]
      simpa only [z, ite_eq_right (Nat.succ_ne_zero k)] using (hjet (k+1)).snd_nhds
  have hd : (1 + ((X j).z : ℂ)) ^ 2 ≠ 0 := by
    apply pow_ne_zero
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (hpos j).ne'
  have hq := (hjet j).fst_nhds.div ((hz.const_add (1 : ℂ)).pow 2) hd
  have hqRe := (Complex.continuous_re.tendsto _).comp hq
  have hqTarget :
      (a.quartic / (1 + ((X j).z : ℂ)) ^ 2).re =
        a.quartic.re / (1 + (X j).z)^2 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_pow, div_eq_mul_inv,
      ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, ← div_eq_mul_inv]
  have hqInput (N : ℕ) :
      (((o4Det D : ℂ) * (o4GaussianJets D g N j).quartic) / (1 + z N)^2).re =
      (o4CutoffOrdinary D g N j).1 := by
    rw [mul_div_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  have hqNorm : Tendsto (fun N => (o4CutoffOrdinary D g N j).1) atTop
      (𝓝 (a.quartic.re / (1 + (X j).z)^2)) := by
    rw [← hqTarget]
    exact hqRe.congr (fun N => hqInput N)
  have hNext := (Complex.continuous_re.tendsto _).comp (hjet (j+1)).snd_nhds
  have hzNext : Tendsto (fun N => (o4CutoffOrdinary D g N j).2) atTop (𝓝 (X (j+1)).z) := by
    rw [o4SampledHistory_z_succ]
    simpa only [Function.comp_def, Complex.ofReal_re, o4CutoffOrdinary] using hNext
  exact hqNorm.prodMk_nhds hzNext

/-- The normalized pair and positivity clauses of `O4GaussianMatchedReadout`
follow from the signed UV comparison and the finite-cutoff scalar bound.
The remaining hypotheses are the original finite, symmetry, sampled
UV and infrared clauses on the same Gaussian, coupling and member. -/
theorem o4GaussianMatchedReadout_of_pretrimLimits {κ ρ : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κ ρ)
    {ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      MeasureTheory.VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ}
    (hν : ReferencePlanarP115Endpoint D (g : ℂ) ν)
    (hfinite : ∀ N j : ℕ,
      (∀ᶠ L : ℝ in atTop, scalarPart (o4GaussianWeight D g N j L) ≠ 0) ∧
      LocalValuesConverge (o4UVRadius D N) (fun L =>
        logNormalized (o4GaussianWeight D g N j L)) ∧
      (j ≠ 0 → ‖(gmt20MatchingParameters D).scalarRatio (o4GaussianJets D g N j)‖ < 1/2) ∧
      |(o4SampledCutoffOrdinary D g hν N j).2| < 1/2)
    (hjet : O4PretrimLimits D g (o4PretrimEndpoint D ν))
    (hsym : ∀ j : ℕ,
      let X := o4SampledHistory D (o4PretrimEndpoint D ν)
      let a := (X j).pretrim.localReadout (infraredScale D.shell j)
      let u := (a.slope 0 0 / linearDispersion D.shell 0 (jetMomentumBasis 0)).re
      a.nu = 0 ∧ (∀ ω k, a.slope ω k = (u : ℂ) * linearDispersion D.shell ω (jetMomentumBasis k)) ∧
      a.quartic = (a.quartic.re : ℂ))
    (hcut : ∀ j : ℕ, Tendsto (fun N => o4SampledCutoffOrdinary D g hν N j) atTop
      (𝓝 (o4GaussianOrdinary D g j)))
    (hlim : Tendsto (fun j => (o4GaussianOrdinary D g j).1) atTop
      (𝓝 (o4GaussianInfraredCoupling D g)))
    (hmatch : o4GaussianInfraredCoupling D g = O.flow.lambdaLimit) :
    O4GaussianMatchedReadout D O g := by
  have hsmall := o4SampledHistory_z_abs_le_of_pretrimLimits _ hjet
    (fun N j => (hfinite N j).2.2.1)
  have hpos (j : ℕ) : 0 < 1 + (o4SampledHistory D (o4PretrimEndpoint D ν) j).z := by
    linarith [(abs_le.mp (hsmall j)).1]
  refine ⟨ν, hν, hfinite, fun j => ?_, hlim, hmatch⟩
  obtain ⟨hν0, hs, hq⟩ := hsym j
  exact ⟨hν0, hs, hq, hpos j, hjet j, o4CutoffOrdinary_tendsto_of_pretrimLimits _ hjet hpos j, hcut j⟩

/-- The accumulated field coefficient of S5 is positive on each
coupling for which the O4 Gaussian matched readout has been established. -/
theorem o4GaussianField_pos_of_matchedReadout {κ ρ : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κ ρ} (H : O4GaussianMatchedReadout D O g)
    (j : ℕ) : 0 < o4GaussianField D g j := by
  obtain ⟨ν, hν, _, hjet, _, _⟩ := H
  induction j with
  | zero => exact zero_lt_one
  | succ j ih =>
    rw [o4GaussianField]
    have hpair := (hjet j).2.2.2.2.2.1
    have hnorm : (o4GaussianOrdinary D g j).2 =
        (o4SampledHistory D (o4PretrimEndpoint D ν) (j+1)).z :=
      congrArg Prod.snd hpair.limUnder_eq
    rw [hnorm]
    exact mul_pos ih (hjet (j+1)).2.2.2.1

/-- The field coefficient used in the smooth source readout is the
accumulated normalization of the matched Gaussian trajectory. -/
theorem o4GaussianField_eq_sampled_of_pretrimLimits (V : JetKernel D.shell.p)
    (hjet : O4PretrimLimits D g V)
    (hpos : ∀ j, 0 < 1 + (o4SampledHistory D V j).z) (j : ℕ) :
    o4GaussianField D g j =
      (o4SampledHistory D V j).previousZ * (1 + (o4SampledHistory D V j).z) := by
  induction j with
  | zero => norm_num [o4GaussianField, o4SampledHistory]
  | succ j ih =>
    have hpair := o4CutoffOrdinary_tendsto_of_pretrimLimits V hjet hpos j
    have hnorm : (o4GaussianOrdinary D g j).2 = (o4SampledHistory D V (j+1)).z :=
      congrArg Prod.snd hpair.limUnder_eq
    rw [o4GaussianField, ih, hnorm]
    rfl

end TiltedIsing.Impl.RG
