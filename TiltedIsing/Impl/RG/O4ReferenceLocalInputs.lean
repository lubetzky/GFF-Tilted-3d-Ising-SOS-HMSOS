-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
public import TiltedIsing.Impl.RG.ReferencePlanarPhysicalEndpoint
public import TiltedIsing.Impl.RG.ReferencePlanarDefectCarry
public import TiltedIsing.Impl.RG.ReferencePlanarWidthVariation
public import TiltedIsing.Impl.RG.SmoothSourceLocalizedTrees
public import TiltedIsing.Impl.Reference.GMT17ReferenceDictionary

/-! # Ordinary reference histories for the marked source comparison
 The two Gaussian integrations below start with the full
smooth potential. The constant-quartic, zero-remainder integration occurs only in the
contact test. All three use the profile and linearization of the selected member.
-/

public section

open Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace TiltedIsing.Impl.RG

open Lozenge TiltedIsing.Impl.Reference
open GMT20Parameters TwoBlock

/-- The physical-to-isotropic Jacobian, §5.4.1 [`sec:infrared-scales`]; Lemma 5.23 [`lem:reference-localization-comparison`]. -/
@[expose] noncomputable def o4Det (D : AdaptedInfraredCutoffData) : ℝ :=
  |LinearMap.det D.A.toLinearEquiv.toLinearMap|

/-- Upper mode radius in the isotropic chart. Shell index `N+j` on this carrier integrates
physical shell `j` at the same fixed infrared matching radius (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] noncomputable def o4UVRadius (D : AdaptedInfraredCutoffData) (N : ℕ) : ℝ :=
  (2 : ℝ)^N * gmt20MatchingRadius D

/-- Full density-density vertex on the finite antiperiodic modes, GMT20 (4.11),
§5.7.1 [`sec:sharp-source-flow`]; §5.7.2 [`sec:height-covariance`]. In momentum `p = A q` the transfer multiplier is
`exp(-|p₁-p₂|²/(4Δ))` (–), and the coupling is `g/Δ`. Exchanging the two
even densities accounts for the two identical terms of the chirality average. -/
@[expose] noncomputable def o4GaussianVertex (D : AdaptedInfraredCutoffData)
    (g : ℝ) (N : ℕ) (L : ℝ) : Alg (irDim (o4UVRadius D N) L) :=
  let b := o4UVRadius D N
  (((g / o4Det D : ℝ) : ℂ) / (L : ℂ)^6) •
    ∑ a ∈ irModes b L, ∑ d ∈ irModes b L, ∑ k ∈ irModes b L,
      (Real.exp (-(planeNorm (adaptedMode L a - adaptedMode L d))^2 / (4 * o4Det D)) : ℂ) •
        (phiMode b L true a 1 * phiMode b L false d 1 *
          phiMode b L true k (-1) * phiMode b L false (a-d+k) (-1))

/-- The Gaussian integral before taking its vacuum-normalized logarithm.
At zero integrate the UV band of the full smooth vertex. At the first IR step the field
normalization is one and the entire UV action enters without absorbing its scalar jet.
Subsequently absorb the generated bulk quadratic jet and rescale the remaining interaction,
including its quartic, once. The unabsorbed first step is an auxiliary Lean convention: the
paper absorbs the scalar kinetic jet also at the first step (§5.7.1 [`sec:sharp-source-flow`]), and the proof
of Lemma 5.51 [`lem:reference-terminal-tail`] absorbs the entire scalar jet at every step, including the
starting jet.
§5.4.1 [`sec:infrared-scales`]; §5.4.2 [`sec:critical-flow`]; §5.7.1 [`sec:sharp-source-flow`]. -/
@[expose] noncomputable def o4GaussianWeight (D : AdaptedInfraredCutoffData) (g : ℝ) (N : ℕ) :
    ℕ → (L : ℝ) → Alg (irDim (o4UVRadius D N) L)
  | 0 => fun L =>
    let b := o4UVRadius D N
    let P := gmt20MatchingParameters D
    let cov := fun i : Fin (irDim b L) =>
      let a := (irEquiv b L).symm i
      let p := adaptedMode L a.1.val
      (L : ℂ)^2 * ((P.irCutoff b 0 p - P.irCutoff b N p : ℝ) : ℂ) /
        P.dispersion a.2 (P.modeMomentum L a.1.val)
    partialWick cov (expTrunc (substitute (o4GaussianVertex D g N L)))
  | j+1 => fun L =>
    let b := o4UVRadius D N
    let P := gmt20MatchingParameters D
    let V := fun S => logNormalized (o4GaussianWeight D g N j S)
    let a := limitLocalValues b V
    let z := if j = 0 then 0 else P.scalarRatio a
    let input := if j = 0 then V L else
      rescaleEven (1 + z)⁻¹ (V L - localQuadratic b L a.nu a.grad)
    partialWick (P.shellCovariance b L (N+j) z) (expTrunc (substitute input))

/-- The signed bulk Gaussian jets at a finite UV cutoff. The existence and nonzero vacuum
conditions for these limits appear in the first field below (§5.7.1 [`sec:sharp-source-flow`]). -/
@[expose] noncomputable def o4GaussianJets (D : AdaptedInfraredCutoffData) (g : ℝ) (N j : ℕ) :
    LocalValues :=
  limitLocalValues (o4UVRadius D N) (fun L => logNormalized (o4GaussianWeight D g N j L))

/-- The normalized Gaussian quartic in project units and the *following* scalar increment,
at finite UV cutoff. At `j = 0` the scalar ratio is zero, so the first quartic is not divided by a
field-normalization factor; this follows the auxiliary first-step convention of `o4GaussianWeight`,
whereas §5.7.1 [`sec:sharp-source-flow`] absorbs the scalar kinetic jet also at the first step. -/
@[expose] noncomputable def o4CutoffOrdinary (D : AdaptedInfraredCutoffData) (g : ℝ) (N j : ℕ) :
    ℝ × ℝ :=
  let P := gmt20MatchingParameters D
  let a := o4GaussianJets D g N j
  let z := if j = 0 then 0 else P.scalarRatio a
  (o4Det D * (a.quartic / (1+z)^2).re, (P.scalarRatio (o4GaussianJets D g N (j+1))).re)

/-- UV-removed ordinary coefficients at fixed scale (eq. (5.69) [`eq:source-reference-history`]). -/
@[expose] noncomputable def o4GaussianOrdinary (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) :
    ℝ × ℝ := limUnder atTop (fun N => o4CutoffOrdinary D g N j)

/-- The infrared quartic of the full smooth Gaussian, in physical units (§5.7.1 [`sec:sharp-source-flow`]).
The matched-readout clause certifies convergence to this value. -/
@[expose] noncomputable def o4GaussianInfraredCoupling (D : AdaptedInfraredCutoffData) (g : ℝ) : ℝ :=
  limUnder atTop (fun j => (o4GaussianOrdinary D g j).1)

/-- The full endpoint sampled at quasi-particle momenta on the physical jet carrier,
before trimming (§5.7.1 [`sec:sharp-source-flow`]). -/
@[expose] noncomputable def o4PretrimEndpoint (D : AdaptedInfraredCutoffData)
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    JetKernel D.shell.p :=
  JetKernel.ofRelative D.shell.p
    (referencePlanar_markRelative 0
      ((jetF54SamplingKernel D).kernel D.shell 0)
      (referencePlanar_endpointMarks ν))

/-- State entering a physical-chart Gaussian shell, with the full unrescaled kernel, its
absorption increment, and the field normalization before that increment (§5.4.1 [`sec:infrared-scales`]). -/
structure O4GaussianStep (D : AdaptedInfraredCutoffData) where
  pretrim : JetKernel D.shell.p
  z : ℝ
  previousZ : ℝ

/-- Generate the derivative-labelled history from the full sampled Gaussian. Shell zero uses
the complete UV endpoint with scalar ratio zero, so its scalar jet is not absorbed; this is the
auxiliary first-step convention of `o4GaussianWeight`, whereas §5.7.1 [`sec:sharp-source-flow`] absorbs the
scalar kinetic jet also at the first step. Every subsequent input uses its own normalized quartic
and remainder, and every later shell uses its own absorbed propagator (§5.4.1 [`sec:infrared-scales`]; §5.4.2 [`sec:critical-flow`]). -/
@[expose] noncomputable def o4SampledHistory (D : AdaptedInfraredCutoffData)
    (V : JetKernel D.shell.p) : ℕ → O4GaussianStep D
  | 0 => ⟨V, 0, 1⟩
  | j+1 =>
    letI := jetF54SamplingKernel D
    let X := o4SampledHistory D V j
    let s := infraredScale D.shell j
    let ζ : ℂ := 1 + (X.z : ℂ)
    let normalized := X.pretrim.normalize ζ
    let input := if j = 0 then X.pretrim else
      (JetKernel.localize D.shell.p s ⟨0, 0, (normalized.localReadout s).quartic⟩).add
        (normalized.trim D.shell j)
    let m := criticalAbsorbedShell D j X.previousZ X.z true
    let U := (jetKernelCanonicalIntegration (fun _ => sourceRGShellPairing D m)).integration j input
    ⟨U, criticalReferenceScalarReadout D j U, X.previousZ * (1 + X.z)⟩

/-- The genuine finite-cutoff endpoint. The absolute-summability proof is the one
provided by the physical endpoint on its coupling disc. The non-retained sectors are empty
(§5.7.1 [`sec:sharp-source-flow`]; §5.7.3 [`sec:height-gaussianity`]). -/
@[expose] noncomputable def o4FiniteEndpoint (D : AdaptedInfraredCutoffData) (g : ℝ)
    {ν : ∀ f : ℕ, (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ}
    (hν : ReferencePlanarP115Endpoint D (g : ℂ) ν) (N f : ℕ) (α : Fin f → Bool × Bool) :
    VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  if hf : 2 ≤ f ∧ Even f then
    referenceUV_sumCoefficients
      (fun n : ℕ => (g : ℂ)^(n+1) • referencePlanar_p115_chartCoefficient D n N α
        (Sum.inl ⟨0, by omega⟩)) (hν.choose f hf α N)
  else 0

/-- The two ordinary coefficients generated at UV cutoff `N`, with derivative labels.
The measure witness only certifies summability of the explicit finite-cutoff series.
The quartic uses two inverse field-normalization factors (§5.4.1 [`sec:infrared-scales`]; eq. (5.69) [`eq:source-reference-history`]). -/
@[expose] noncomputable def o4SampledCutoffOrdinary (D : AdaptedInfraredCutoffData) (g : ℝ)
    {ν : ∀ f : ℕ, (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ}
    (hν : ReferencePlanarP115Endpoint D (g : ℂ) ν) (N j : ℕ) : ℝ × ℝ :=
  let X := o4SampledHistory D (o4PretrimEndpoint D (o4FiniteEndpoint D g hν N))
  let a := (X j).pretrim.localReadout (infraredScale D.shell j)
  (a.quartic.re / (1 + (X j).z)^2, (X (j+1)).z)

/-- The smooth Gaussian readout and infrared matching at one real bare coupling.
The endpoint witness is constrained by the actual signed series. In each retained
sector the two generated histories are tied by the pre-trim signed quartic and kinetic jet.
The last limit is the statement that λ*ᴿ(g) equals the selected member's limiting quartic,
in its physical units (§5.7.1 [`sec:sharp-source-flow`]). -/
@[expose] def O4GaussianMatchedReadout (D : AdaptedInfraredCutoffData) {κ ρ : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κ ρ) (g : ℝ) : Prop :=
  ∃ ν, ∃ hν : ReferencePlanarP115Endpoint D (g : ℂ) ν,
    let X := o4SampledHistory D (o4PretrimEndpoint D ν)
    (∀ N j : ℕ,
      (∀ᶠ L : ℝ in atTop, scalarPart (o4GaussianWeight D g N j L) ≠ 0) ∧
      LocalValuesConverge (o4UVRadius D N) (fun L => logNormalized (o4GaussianWeight D g N j L)) ∧
      (j ≠ 0 → ‖(gmt20MatchingParameters D).scalarRatio (o4GaussianJets D g N j)‖ < 1/2) ∧
      |(o4SampledCutoffOrdinary D g hν N j).2| < 1/2) ∧
    (∀ j : ℕ,
      let a := ((X j).pretrim).localReadout (infraredScale D.shell j)
      let u := (a.slope 0 0 / linearDispersion D.shell 0 (jetMomentumBasis 0)).re
      a.nu = 0 ∧ (∀ ω k, a.slope ω k = (u : ℂ) * linearDispersion D.shell ω (jetMomentumBasis k)) ∧
      a.quartic = (a.quartic.re : ℂ) ∧ 0 < 1 + (X j).z ∧
      Tendsto (fun N =>
        let b := o4GaussianJets D g N j
        ((o4Det D : ℂ) * b.quartic, (gmt20MatchingParameters D).scalarRatio b))
        atTop (𝓝 (a.quartic, (u : ℂ))) ∧
      Tendsto (fun N => o4CutoffOrdinary D g N j) atTop
        (𝓝 (a.quartic.re / (1 + (X j).z)^2, (X (j+1)).z)) ∧
      Tendsto (fun N => o4SampledCutoffOrdinary D g hν N j) atTop (𝓝 (o4GaussianOrdinary D g j))) ∧
    Tendsto (fun j => (o4GaussianOrdinary D g j).1) atTop (𝓝 (o4GaussianInfraredCoupling D g)) ∧
    o4GaussianInfraredCoupling D g = O.flow.lambdaLimit

/-- The actual matched slices selected from a fixed physical family. The square
comparison below is on the common honeycomb profile (§5.4.1 [`sec:infrared-scales`]). -/
structure O4MatchedMember [LinearOrder FieldOccurrence] (MP : CoefficientRgMatchedFlowParameters)
    (F : RGAdmissible (ℝ × ℝ)) where
  D : AdaptedInfraredCutoffData
  output : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ
  beta_mem : output.beta ∈ F.betaRange
  parameter : ℝ × ℝ
  parameter_mem : parameter ∈ F.parameterRange
  matched : output.IsMatchedFlowMember MP F output.beta beta_mem parameter parameter_mem
    output.dispersionWeights

/-- The square-minus-wrapped-plane estimate in the unit frame (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; §5.7.3 [`sec:height-gaussianity`]). At stopping scale `J` there are `N+J` shells above
`-J`. The square side and the Gaussian width are determined by the physical chart. -/
@[expose] def O4SquareCutoffBound (D : AdaptedInfraredCutoffData)
    (r δ e B c cstop : ℝ) : Prop :=
  let w := infraredScale D.shell 0 / Real.sqrt (o4Det D)
  ∀ (R : ℝ) (hR : 0 < R) (hw : 0 < w), 1 ≤ R → 1 ≤ w*R → ∀ J N : ℕ,
    let L := w*R
    let hL := mul_pos hw hR
    let h := -(J : ℤ)
    let s := (2 : ℝ)^h
    letI : Fact (0 < L) := ⟨hL⟩
    letI : Fact (0 < s*L) := ⟨mul_pos (zpow_pos (by norm_num) _) hL⟩
    cstop ≤ s*L →
      referencePlanar_p115_sourceFreeDefectNorm w L hL
        (referencePlanar_widthTorusPotential R w hR hw) N h (N+J) s δ e (ENNReal.ofReal r) ≤
          ENNReal.ofReal (B * Real.exp (-c * √(s*L)))

/-- Absolute cost of the two ordinary-history marks, eq. (5.69) [`eq:source-reference-history`]; §5.7.3 [`sec:height-gaussianity`].
The second coordinate of the comparison pair is the increment at `j+1`. -/
@[expose] noncomputable def o4OrdinaryMark {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κ ρ) (j : ℕ) (a : ℝ × ℝ) : ℝ :=
  |O.flow.history.lambda j - a.1| +
    |(O.referenceNormalization (j+1) / O.referenceNormalization j - 1) - a.2|

/-- Contact-jet limits on this chart. At fixed `t, j`, the finite-volume transverse-gradient and
quartic readouts of the GMT pure-local recursion `pureLocalPotential` on the contact interaction
converge, as `L → ∞`, to `-√Δ` times the project's scalar readout and to `ρ = (o4Det D)⁻¹` times
its quartic readout. These exact limits are a hypothesis of the Lean argument (the field
`contactJets` of `O4ReferenceLocalInputs`), not a statement of the paper:
Lemma 5.23 [`lem:reference-localization-comparison`] bounds only the difference between the reference beta function
and the full GMT17 increment, eq. (5.16) [`eq:reference-beta-difference`]. -/
@[expose] def O4ContactJetLimits (D : AdaptedInfraredCutoffData) (r : ℝ) : Prop :=
  let P := gmt20MatchingParameters D
  let c₀ := gmt20MatchingRadius D
  let ρ := (o4Det D)⁻¹
  ∀ t : ℝ, |t| < r →
    let l : ℕ → ℝ := fun _ => t
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
    ∀ j : ℕ,
    let K := criticalCanonicalReferenceUnrescaled D l R.z j
    let V := P.pureLocalPotential c₀ (ρ*t) (j+1)
    Tendsto (fun L : ℝ => ((finiteLocalValues c₀ L (V L)).grad 1).2)
      atTop (𝓝 (-(P.sqrtDisc : ℂ) * (criticalReferenceScalarReadout D j K : ℂ))) ∧
    Tendsto (fun L : ℝ => (finiteLocalValues c₀ L (V L)).quartic)
      atTop (𝓝 ((ρ * (K.localReadout (infraredScale D.shell (j+1))).quartic.re : ℝ) : ℂ))

variable [LinearOrder FieldOccurrence] {MP : CoefficientRgMatchedFlowParameters}
    {F : RGAdmissible (ℝ × ℝ)} {ι : Type*}

/-- **Statement.** Obligations on the fixed family `M`.
* §5.4.1 [`sec:infrared-scales`]; §5.7.1 [`sec:sharp-source-flow`]. Fix the family, its profile, positive radius and constants
 before selecting any member, period, UV cutoff, IR index or source order.
* §5.7.1 [`sec:sharp-source-flow`]. Choose one small real `g` per member. Identify the pre-trim local
 coefficients of the full Gaussian and match its limiting normalized quartic.
* eq. (5.69) [`eq:source-reference-history`]; §5.7.3 [`sec:height-gaussianity`]. Estimate the generated normalized history at every UV
 cutoff on that same coupling. One bounded UV error tending to zero works for the family
 and every IR scale, since the match is imposed after removal. The square bound uses the same disc.
* `contactJets`: both signed contact limits of `O4ContactJetLimits` hold on this chart at each
 fixed integration. This is an additional Lean hypothesis; Lemma 5.23 [`lem:reference-localization-comparison`] states
 only the difference bound eq. (5.16) [`eq:reference-beta-difference`].
-/
structure O4ReferenceLocalInputs (M : ι → O4MatchedMember MP F)
    (r C δ e B c : {x : ℝ // 0 < x}) (cstop : Set.Ici (1 : ℝ)) : Prop where
  gaussianReadout : ∀ i, ∃ g : ℝ, |g| < r.val ∧ |g / o4Det (M i).D| < r.val ∧
    |g| ≤ C.val * (M i).output.dBeta ∧ O4GaussianMatchedReadout (M i).D (M i).output g
  normalizedHistory : ∃ u : ℕ → ℝ, (∀ N, u N ∈ Set.Icc 0 1) ∧ Tendsto u atTop (𝓝 0) ∧
    ∀ i g, |g| < r.val → |g / o4Det (M i).D| < r.val →
      |g| ≤ C.val * (M i).output.dBeta → O4GaussianMatchedReadout (M i).D (M i).output g →
      (∀ ν (hν : ReferencePlanarP115Endpoint (M i).D (g : ℂ) ν) N j,
        o4OrdinaryMark (M i).output j (o4SampledCutoffOrdinary (M i).D g hν N j) ≤
          C.val * (M i).output.dBeta * ((2 : ℝ)^(-criticalHistoryExponent * j) + u N)) ∧
      O4SquareCutoffBound (M i).D r.val δ.val e.val B.val c.val cstop.val
  contactJets : ∀ i, O4ContactJetLimits (M i).D r.val

variable {M : ι → O4MatchedMember MP F} {r C δ e B c : {x : ℝ // 0 < x}}
    {cstop : Set.Ici (1 : ℝ)}

/-- **Statement, §5.7.1 [`sec:sharp-source-flow`]; §5.7.3 [`sec:height-gaussianity`].**
For the same small matched coupling, remove the UV cutoff at each fixed scale in the
ordinary-history estimate. This supplies the two ordinary local marks of the parent. -/
theorem ordinaryHistory_of_o4ReferenceLocalInputs
    (H : O4ReferenceLocalInputs M r C δ e B c cstop) (i : ι) :
    ∃ g : ℝ, |g| < r.val ∧ |g / o4Det (M i).D| < r.val ∧
      |g| ≤ C.val * (M i).output.dBeta ∧ O4GaussianMatchedReadout (M i).D (M i).output g ∧
      o4GaussianInfraredCoupling (M i).D g = (M i).output.flow.lambdaLimit ∧
      ∀ j, o4OrdinaryMark (M i).output j (o4GaussianOrdinary (M i).D g j) ≤
        C.val * (M i).output.dBeta * (2 : ℝ)^(-criticalHistoryExponent * j) := by
  obtain ⟨g, hg, hΔ, hsmall, hmatch⟩ := H.gaussianReadout i
  obtain ⟨u, _, hu, hcut⟩ := H.normalizedHistory
  obtain ⟨hfinite, _⟩ := hcut i g hg hΔ hsmall hmatch
  refine ⟨g, hg, hΔ, hsmall, hmatch, ?_⟩
  obtain ⟨ν, hν, _, hjet, _, hlimit⟩ := hmatch
  refine ⟨hlimit, ?_⟩
  intro j
  have hpair := (hjet j).2.2.2.2.2.2
  have hcost : Continuous (o4OrdinaryMark (M i).output j) := by
    unfold o4OrdinaryMark
    fun_prop
  have hrate := hu.const_add ((2 : ℝ)^(-criticalHistoryExponent * j))
  have hbound := hrate.const_mul (C.val * (M i).output.dBeta)
  exact le_of_tendsto_of_tendsto' ((hcost.tendsto _).comp hpair)
    (by simpa only [add_zero] using hbound) (fun N => hfinite ν hν N j)

/-- **Statement, §5.7.3 [`sec:height-gaussianity`].** In the localized marked shell
identity, let `weight k` multiply an ordinary mark at its own insertion scale `k`. The
other marks retain their own budget. The parent supplies the signed readout and the
anchored derivative estimate with these costs. This projection pays the ordinary part.
The later `referenceLatticeSmoothSourceCumulant_of_cutoffComparison` uses the sum after
source testing and the period, UV and finite-support comparison of §5.7.3 [`sec:height-gaussianity`]. -/
theorem smoothSourceScalarShell_of_o4ReferenceLocalInputs
    (H : O4ReferenceLocalInputs M r C δ e B c cstop) (i : ι) :
    ∃ g : ℝ, O4GaussianMatchedReadout (M i).D (M i).output g ∧
    ∀ {E : Finset CoefficientRgEdge} {m : ℕ} {T : Type*}
      (S R : CoefficientRgFiniteSourceFunctional E)
      (_TS : CoefficientRgSourceAnalyticTreeTruncations S)
      (_TR : CoefficientRgSourceAnalyticTreeTruncations R) (j : ℕ)
      (scales : Finset ℕ) (trees : ℕ → Finset T)
      (term : ℕ → T → CoefficientRgFiniteSource E → ℂ) (a : ℝ), 0 < a →
      (∀ k ∈ scales, ∀ t ∈ trees k, AnalyticOnNhd ℂ (term k t) (ball 0 a)) →
      (∀ x ∈ ball 0 a, S.scaleTerm j x - R.scaleTerm j x =
        ∑ k ∈ scales, ∑ t ∈ trees k, term k t x) →
      ∀ (A : Fin (m+1) → CoefficientRgFiniteSource E) (b : ℝ), 0 ≤ b →
      (∀ (l : Fin m) x, ‖A l.succ x‖ ≤ b) →
      ∀ other weight : ℕ → ℝ, (∀ k ∈ scales, 0 ≤ weight k) →
      (∀ k ∈ scales, ∀ x,
        (∑ t ∈ trees k, ∑ y : Fin m → {e // e ∈ E},
          ‖iteratedFDeriv ℂ (m+1) (term k t) 0
            (fun l => Pi.single (Fin.cons (α := fun _ => {e // e ∈ E}) x y l) (1 : ℂ))‖) ≤
          other k + weight k *
            o4OrdinaryMark (M i).output k (o4GaussianOrdinary (M i).D g k)) →
      ‖iteratedFDeriv ℂ (m+1) (S.scaleTerm j) 0 A -
          iteratedFDeriv ℂ (m+1) (R.scaleTerm j) 0 A‖ ≤
        (∑ x : {e // e ∈ E}, ‖A 0 x‖) *
          (∑ k ∈ scales, (other k + weight k *
            (C.val * (M i).output.dBeta * (2 : ℝ)^(-criticalHistoryExponent * k)))) * b^m := by
  obtain ⟨g, _, _, _, hg, _, hmark⟩ := ordinaryHistory_of_o4ReferenceLocalInputs H i
  refine ⟨g, hg, ?_⟩
  intro E m T S R TS TR j scales trees term a ha hAnalytic hReadout A b hb hA
    other weight hw hBudget
  apply smoothSourceScalarShell_sub_le_of_localizedMarks S R TS TR j scales trees term ha
    hAnalytic hReadout A hb hA
  intro k hk x
  exact (hBudget k hk x).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hmark k) (hw k hk)))

end TiltedIsing.Impl.RG
