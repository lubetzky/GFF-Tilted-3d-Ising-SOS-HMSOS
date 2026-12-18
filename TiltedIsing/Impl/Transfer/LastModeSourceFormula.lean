-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingStoppingOrder
public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
public import TiltedIsing.Impl.RG.TorusFirstStepFixedRootOutput
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeIntegration
public import TiltedIsing.Impl.RG.CriticalFlowCausalShells
import TiltedIsing.Impl.Transfer.WitnessLastModeBerezin
import TiltedIsing.Impl.Transfer.WitnessCanonicalNormalizationEstimates

/-! # The unnormalized last-mode formula at zero source -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG Dimers Grassmann
open scoped FirstSourceGaussianBanach

/-- The common Fourier ordering and field normalization for the moving first
integration and the stopped polynomial (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
structure LastModeMovingCoordinates (T : RGTorusShape) (y : Fin 3 → ℂ) where
  family : DressedDispersionSourceFastFamily
  member : DressedSourceParameter family.toSmall.s₀.1 family.toSmall.bStar
  discarded : ℕ
  order : Fin (discarded + 2) ≃ FirstStepConvolutionSlow
    (witnessMovingModeCutoff T y (sourceFastSetup family member))
  J : ℕ
  q : Fin 2 → ℝ × ℝ
  scale : ℂ
  scale_ne : scale ≠ 0

namespace LastModeMovingCoordinates

variable {T : RGTorusShape} {y : Fin 3 → ℂ}

/-- Momentum in the slow Fourier carrier, in the original index order. -/
noncomputable def momentum (S : LastModeMovingCoordinates T y)
    (i : Fin (Fintype.card (FirstStepConvolutionSlow
      (witnessMovingModeCutoff T y (sourceFastSetup S.family S.member))))) : ℝ × ℝ :=
  torusFirstStepActualModeMomentum y ((torusFirstStepCharacterModeIndex T).symm
    ((Fintype.equivFin _).symm i).val)

/-- The physical momentum of a retained flavour. -/
noncomputable def mode (S : LastModeMovingCoordinates T y) (ω : Fin 2) : FourierTorus :=
  rgFourierProjection (S.momentum (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ω))))

/-- The moving first integration with actual physical sources, projected to
the torus by the first-step source map. -/
noncomputable def firstPolynomial (S : LastModeMovingCoordinates T y)
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (F : Finset FirstSourceEdge)
    (A : CoefficientRgFiniteSource F) : WitnessMovingRetainedAlgebra T y S.family S.member :=
  witnessMovingIntegration T y S.family S.member
    (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w y (torusFirstStepProjectSources T F A)))

/-- The physical, unnormalized four-variable polynomial, with the actual
moving compensation and both coordinate Jacobians (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
noncomputable def polynomial (S : LastModeMovingCoordinates T y)
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (F : Finset FirstSourceEdge)
    (A : CoefficientRgFiniteSource F) : Algebra 2 :=
  let hcard := Fintype.card_congr S.order.symm |>.trans (Fintype.card_fin (S.discarded + 2))
  let perm := (finCongr hcard.symm).trans ((Fintype.equivFin _).symm.trans S.order.symm)
  lastModeMovingStoppedPolynomial T y S.family S.member hcard
    (lastModeMovingFieldChange T perm S.scale S.scale_ne) (S.firstPolynomial D β ξ hT w F A)

/-- Source-only connected vacuum increment of the prescribed torus
integration, with its source-free value subtracted. All modes here are on
the first moving slow array. The compensating quadratic subtracts the
absorbed local linear term, and the field map applies the bulk ratio
(Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
noncomputable def sourceShell (S : LastModeMovingCoordinates T y)
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ) (F : Finset FirstSourceEdge)
    (j : ℕ) (A : CoefficientRgFiniteSource F) : ℂ :=
  let n := Fintype.card (FirstStepConvolutionSlow
    (witnessMovingModeCutoff T y (sourceFastSetup S.family S.member)))
  let q (ω : Fin 2) (i : Fin n) :=
    physicalTorusChartDifference (S.momentum i) (M.infrared.shell.p ω)
  let cov k : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i =>
    if ∃ ω : Fin 2, (Fintype.equivFin _).symm i = S.order (Fin.natAdd S.discarded ω) then 0
    else ∑ ω : Fin 2, criticalAbsorbedShell M.infrared k (M.bulk.referenceNormalization k)
      (M.bulk.referenceNormalization (k + 1) / M.bulk.referenceNormalization k - 1)
      false ω (q ω i)
  let f k : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n :=
    (M.torusHistory.fieldScale k : ℂ) • LinearMap.id
  let correction k := bilinearForm n (Matrix.diagonal fun i =>
    ∑ ω : Fin 2, if adaptedInfraredCutoff M.infrared k (q ω i) = 0 then 0 else
      -(M.torusHistory.z (k + 1)) * linearDispersion M.infrared.shell ω (q ω i))
  let initial B := S.firstPolynomial D β ξ hT w F B *
    bilinearExp n (movingSlowJetKernel (fun i => witnessMovingCompensatingJet M.physical (S.momentum i)))
  let vacuum B :=
    let X := initial B
    let Z := finiteVolumeNormalizedPartitionHistory cov f f correction
      ((grassmannScalarPart n X)⁻¹ • X) j
    grassmannScalarPart n (finiteVolumeShellMoment (cov j) (f j) (f j)
      (Z * IsNilpotent.exp (correction j)))
  Complex.log (vacuum A) - Complex.log (vacuum 0)

/-- The sourced connected action in the retained variables, with its
zero-source action subtracted. The normalization uses the scalar of the
same stopped polynomial (Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
noncomputable def mixedSource (S : LastModeMovingCoordinates T y)
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ D.tori) (w : LiquidHoneycombWeights) (F : Finset FirstSourceEdge)
    (A : CoefficientRgFiniteSource F) : Algebra 2 :=
  let action B :=
    let X := S.polynomial D β ξ hT w F B
    finiteVolumeConnectedInteraction ((grassmannScalarPart 2 X)⁻¹ • X)
  action A - action 0

end LastModeMovingCoordinates

/-- The source-only increment of the actual matched bulk shell at zero.
In the marked contraction each nonempty marked set supplies a zero
source-field difference (eq. (5.38) [`eq:source-infrared-tail`]). -/
noncomputable def lastModeBulkSourceShellAtZero
    {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ) (j : ℕ) : ℂ :=
  sourceRGSourceOnlyIncrement (sourceRGPairing M.infrared M.bulk.normalizedShells j)
    (sourceRGSourceFreeInput M.infrared M.bulk.normalizedShells M.bulk.prescribedHistory
      M.bulk.initialInteraction j).value (fun _ _ _ => 0)

/-- The actual torus-to-bulk scalar shell difference at zero source.
Both evaluations have the source-free vacuum subtracted, as in the
positive-source-order convention in eq. (5.40) [`eq:finite-source-shell-difference`]. -/
theorem lastMode_finiteSourceShellDifference_atZero
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (w : LiquidHoneycombWeights)
    {y : Fin 3 → ℂ} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ) (S : LastModeMovingCoordinates T y)
    (F : Finset FirstSourceEdge) (j : ℕ) :
    S.sourceShell D β ξ hT w M F j 0 - lastModeBulkSourceShellAtZero M j = 0 := by
  rw [lastModeBulkSourceShellAtZero, sourceRGSourceOnlyIncrement_zero, sub_zero]
  unfold LastModeMovingCoordinates.sourceShell
  exact sub_self _

private theorem lastModeMoving_polynomial_berezin_atZero
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} (hβ : β ∈ D.betaRange)
    {ξ : Ξ} (hξ : ξ ∈ D.parameterRange) {T : RGTorusShape} {hT : T ∈ D.tori}
    {y : Fin 3 → ℂ} (hy : IsUnitTwist y) {w : LiquidHoneycombWeights}
    (S : LastModeMovingCoordinates T y) (F : Finset FirstSourceEdge)
    (hbare : (sourceFastSetup S.family S.member).mu = kasteleynSymbol w) :
    berezin 2 (S.polynomial D β ξ hT w F 0) =
      rgBerezin D β hβ ξ hξ T hT w y hy.1 (fun _ => 0) := by
  let hcard := Fintype.card_congr S.order.symm |>.trans (Fintype.card_fin (S.discarded + 2))
  let perm := (finCongr hcard.symm).trans ((Fintype.equivFin _).symm.trans S.order.symm)
  have hsource : torusFirstStepProjectSources T F 0 = fun _ => 0 := by
    funext e
    unfold torusFirstStepProjectSources
    apply Finset.sum_eq_zero
    intro i _
    split <;> rfl
  change berezin 2 (lastModeMovingStoppedPolynomial T y S.family S.member hcard
    (lastModeMovingFieldChange T perm S.scale S.scale_ne)
    (witnessMovingIntegration T y S.family S.member
      (IsNilpotent.exp (torusFirstStepRGInsertion D β ξ T hT w y
        (torusFirstStepProjectSources T F 0))))) = _
  rw [hsource]
  exact lastModeMovingStoppedPolynomial_berezin_eq_rgBerezin_of_bareSymbol
    D β hβ ξ hξ T hT y hy w S.family S.member hbare hcard
    (lastModeMovingFieldChange T perm S.scale S.scale_ne)

set_option backward.isDefEq.respectTransparency false in
/-- The source displays at one torus and character (Proposition 5.37 [`prop:last-mode-source-formula`]).
The displacement is the shortest representative of `k_θ^ω - p^ω`.
The bulk match fixes both the Taylor subtraction and `Z_J`. -/
def LastModeZeroSourceAt {β : ℝ} {w : LiquidHoneycombWeights}
    {Dk : FourierTorus → ℂ} {δ : ℝ} (M : LastModeMatchedDispersion β w Dk δ)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (Δ Z₀ : ℂ) (C : ℝ) : Prop :=
  let pp := rgFourierProjection M.bulk.pPlus
  let pm := rgFourierProjection M.bulk.pMinus
  let Bp := pair (n := 2) 0 0
  let Bm := pair (n := 2) 1 1
  let G := rgKasteleynModeBasis T.basis
  let θ := rgKasteleynModeShift T y
  (∀ k, Dk k = 0 ↔ k = pp ∨ k = pm) ∧
  ∃ (kp km : FourierTorus) (J : ℕ) (qp qm : ℝ × ℝ) (up um v P : ℂ) (H : Algebra 2),
    IsNearestRgMomentum G θ pp kp ∧ IsNearestRgMomentum G θ pm km ∧ kp ≠ km ∧
    C⁻¹ ≤ (T.scale : ℝ) * infraredScale M.infrared.shell J ∧
    (T.scale : ℝ) * infraredScale M.infrared.shell J ≤ C ∧
    rgFourierProjection (M.bulk.pPlus + qp) = kp ∧
    rgFourierProjection (M.bulk.pMinus + qm) = km ∧
    ‖qp‖ = dist kp pp ∧ ‖qm‖ = dist km pm ∧
    let ap := lastModeBareCoefficient M.physical T.scale 0 qp (M.torusHistory.Z J)
    let am := lastModeBareCoefficient M.physical T.scale 1 qm (M.torusHistory.Z J)
    H = (ap + up) • Bp + (am + um) • Bm + v • (Bp * Bm) ∧
    ‖ap‖ ≤ C ∧ ‖am‖ ≤ C ∧ ‖up‖ + ‖um‖ + ‖v‖ ≤ C * δ ∧
    P ≠ 0 ∧ IsLastModePrefactor P T.scale (rgTorusVolume T) Δ
      (deletedDeterminant G θ Dk kp km) (C * δ) ∧
    Z₀ = P * berezin 2 (NormedSpace.exp H) ∧
    let b := (ap + up) * (am + um) + v
    ‖b‖ ≤ (2 * C) ^ 2 + C ∧ Z₀ = P * b

/-- The matched flows actually used at the allowed temperatures,
parameters, and liquid weights. This family is fixed before the torus
and its twist are chosen (§5.5.2 [`sec:finite-volume-sources`]). -/
abbrev LastModeMatchingFamily
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (K : Set NormalizedLiquidWeight) (Dsp : RgDispersionFamily Ξ) (dBeta : ℝ → ℝ) :=
  ∀ (β : ℝ), β ∈ D.betaRange → ∀ ξ ∈ D.parameterRange, ∀ w ∈ K,
    LastModeMatchedDispersion β w.toLiquidHoneycombWeights
      (Dsp β ξ w.toLiquidHoneycombWeights) (dBeta β)

/-- Statement for the zero-source part of Proposition 5.37 [`prop:last-mode-source-formula`] in the setup §5.5.2 [`sec:finite-volume-sources`].
The bulk scalar for the given matching is chosen before the finite source
support, threshold, torus and twist. One constant bounds the stated
displays over the whole selected family of flows. -/
def LastModeZeroSourceFormula
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {K : Set NormalizedLiquidWeight} {Dsp : RgDispersionFamily Ξ} {dBeta : ℝ → ℝ}
    (matched : LastModeMatchingFamily D K Dsp dBeta) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in Filter.atTop, ∀ hβ : β ∈ D.betaRange,
    ∃ Δ : Ξ → NormalizedLiquidWeight → ℂ,
    (∀ ξ ∈ D.parameterRange, ∀ w ∈ K, ‖Δ ξ w‖ ≤ C * dBeta β) ∧
    ∀ _F : Finset FirstSourceEdge, ∃ N : ℕ,
      ∀ ξ (hξ : ξ ∈ D.parameterRange), ∀ w (hw : w ∈ K),
        ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ (T.scale : ℕ) →
          ∀ (y : Fin 3 → ℂ) (hy : IsUnitTwist y),
            LastModeZeroSourceAt (matched β hβ ξ hξ w hw) T y (Δ ξ w)
              (rgBerezin D β hβ ξ hξ T hT w.toLiquidHoneycombWeights y hy.1 (fun _ => 0)) C

/-- Proof inputs for the zero-source specialization, in the order of their dependencies.
All zero-source fermionic data refer to the same stopped polynomial, built
from the actual first convolution and a change of coordinates pinned to the
two physical modes. The three positive-source fields are the evaluations of their corresponding
source differences at zero.

The finite-size input is a normalized coefficient expansion with a bound on
the connected interaction; the quadrature input concerns the scalar
coefficient before taking the remaining Berezin integral. Neither supplies
a partition identity. -/
structure LastModeSourceFormulaSteps
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    {Dk : FourierTorus → ℂ} {δ : ℝ} (M : LastModeMatchedDispersion β w Dk δ)
    (S : LastModeMovingCoordinates T y) (C : ℝ) (Δ : ℂ) (F : Finset FirstSourceEdge) : Prop where
  /-- Finite-size kernels, Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
  finiteSizeSourceKernels :
    let X := S.polynomial D β ξ hT w F 0
    let P := grassmannScalarPart 2 X
    let pp := rgFourierProjection M.bulk.pPlus
    let pm := rgFourierProjection M.bulk.pMinus
    let Bp := pair (n := 2) 0 0
    let Bm := pair (n := 2) 1 1
    let ap := lastModeBareCoefficient M.physical T.scale 0 (S.q 0) (M.torusHistory.Z S.J)
    let am := lastModeBareCoefficient M.physical T.scale 1 (S.q 1) (M.torusHistory.Z S.J)
    C⁻¹ ≤ (T.scale : ℝ) * infraredScale M.infrared.shell S.J ∧
    (T.scale : ℝ) * infraredScale M.infrared.shell S.J ≤ C ∧
    IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y) pp (S.mode 0) ∧
    IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y) pm (S.mode 1) ∧
    S.mode 0 ≠ S.mode 1 ∧
    rgFourierProjection (M.bulk.pPlus + S.q 0) = S.mode 0 ∧
    rgFourierProjection (M.bulk.pMinus + S.q 1) = S.mode 1 ∧
    ‖S.q 0‖ = dist (S.mode 0) pp ∧ ‖S.q 1‖ = dist (S.mode 1) pm ∧
    (∀ j ≤ S.J, ∀ ω, adaptedInfraredCutoff M.infrared j (S.q ω) = 1) ∧
    ∃ bp bm bpm : ℂ,
      X = P • (1 + bp • Bp + bm • Bm + bpm • (Bp * Bm)) ∧
      ‖bp - ap‖ + ‖bm - am‖ + ‖bpm - bp * bm‖ ≤ C * δ
  /-- Source-only shell difference on the prescribed torus and matched bulk
  histories, at zero source (eq. (5.40) [`eq:finite-source-shell-difference`]). -/
  finiteSourceShellDifference :
    ∀ j < S.J, S.sourceShell D β ξ hT w M F j 0 - lastModeBulkSourceShellAtZero M j = 0
  /-- Mixed connected kernel on the same four retained variables,
  evaluated at zero source (eq. (5.41) [`eq:finite-mixed-source-kernel`]). -/
  finiteMixedSourceKernel : S.mixedSource D β ξ hT w F 0 = 0
  /-- Omitted source-only terms of the same matched bulk recursion,
  evaluated at zero source (eq. (5.38) [`eq:source-infrared-tail`]). -/
  sourceInfraredTail : (∑' j, lastModeBulkSourceShellAtZero M (S.J + j)) = 0
  /-- The moving first integration uses the matched physical symbol and
  adapted cutoff. The ordering of both colours is built into the stopped
  polynomial (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
  movingFirstIntegration :
    sourceFastSetup S.family S.member = M.physical ∧ M.infrared.shell.chi = M.physical.chi ∧
    ∀ ω, witnessMovingModeCutoff T y (sourceFastSetup S.family S.member)
      (S.order (Fin.natAdd S.discarded ω)).val = 1
  /-- Matched zeros, field change and bare coefficient estimates,
  Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
  matchedBulkFlow :
    (∀ k, Dk k = 0 ↔ k = rgFourierProjection M.bulk.pPlus ∨
      k = rgFourierProjection M.bulk.pMinus) ∧
    S.scale ^ 2 = (T.scale : ℂ) / M.torusHistory.Z S.J ∧
    ‖lastModeBareCoefficient M.physical T.scale 0 (S.q 0) (M.torusHistory.Z S.J)‖ ≤ C ∧
    ‖lastModeBareCoefficient M.physical T.scale 1 (S.q 1) (M.torusHistory.Z S.J)‖ ≤ C
  /-- Scalar coefficient with the uncombined deleted factors and field Jacobian,
  the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. The complex remainder includes the vacuum and
  quadratic-normalization grid errors. -/
  quadratureNormalization :
    ∃ phase r : ℂ, ‖phase‖ = 1 ∧ ‖r‖ ≤ C * δ ∧
      grassmannScalarPart 2
          (S.polynomial D β ξ hT w F 0) =
        phase * Complex.exp ((rgTorusVolume T : ℂ) * Δ) *
          ((∏ j ∈ Finset.range S.J, ((1 + M.torusHistory.z (j + 1)) ^ 2)⁻¹) *
            (M.torusHistory.Z S.J / (T.scale : ℂ)) ^ 2) *
          deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
            Dk (S.mode 0) (S.mode 1) * Complex.exp r

set_option backward.isDefEq.respectTransparency false in
/-- Integrate the actual stopped polynomial to obtain the fixed-torus
formula. Its scalar coefficient is normalized before the final integral. -/
theorem lastMode_zeroSourceAt_of_steps
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} (hβ : β ∈ D.betaRange) {ξ : Ξ} (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} {hT : T ∈ D.tori} {w : LiquidHoneycombWeights}
    {y : Fin 3 → ℂ} (hy : IsUnitTwist y) {Dk : FourierTorus → ℂ} {δ : ℝ}
    {M : LastModeMatchedDispersion β w Dk δ} {S : LastModeMovingCoordinates T y}
    {F : Finset FirstSourceEdge}
    {C : ℝ} {Δ : ℂ} (hC : 0 ≤ C) (hδ : δ ≤ 1)
    (steps : LastModeSourceFormulaSteps D β ξ T hT w y M S C Δ F) :
    LastModeZeroSourceAt M T y Δ (rgBerezin D β hβ ξ hξ T hT w y hy.1 (fun _ => 0)) C := by
  obtain ⟨hlo, hhi, hplus, hminus, hne, hqp, hqm, hdp, hdm, _, bp, bm, bpm, hcoeff, hsmall⟩ :=
    steps.finiteSizeSourceKernels
  obtain ⟨hzeros, _, hap, ham⟩ := steps.matchedBulkFlow
  obtain ⟨phase, r, hphase, hr, hraw⟩ := steps.quadratureNormalization
  let P := grassmannScalarPart 2
    (S.polynomial D β ξ hT w F 0)
  let v := bpm - bp * bm
  let H := bp • pair (n := 2) 0 0 + bm • pair (n := 2) 1 1 +
    v • (pair (n := 2) 0 0 * pair (n := 2) 1 1)
  have hnormalized := lastMode_prefactor_of_normalizationCancellation M.torusHistory
    S.J T.scale (rgTorusVolume T) P Δ _ phase r (C * δ) hphase hr hraw
  have hdeleted := lastMode_deletedDeterminant_ne_zero_of_nearest hzeros hplus hminus
  have hP := lastMode_prefactor_ne_zero_of_deletedDeterminant (Nat.ne_of_gt T.scale.pos)
    hdeleted hnormalized
  have hbare : (sourceFastSetup S.family S.member).mu = kasteleynSymbol w :=
    (congrArg PhysicalDispersionSetup.mu steps.movingFirstIntegration.1).trans M.bare_eq
  have hfirst := lastModeMoving_polynomial_berezin_atZero (hT := hT) hβ hξ hy S F hbare
  have hpartition : rgBerezin D β hβ ξ hξ T hT w y hy.1 (fun _ => 0) =
      P * berezin 2 (NormedSpace.exp H) := by
    dsimp only [H, v]
    rw [← hfirst, hcoeff, lastMode_exp_eq_of_coefficients, map_smul, smul_eq_mul]
  refine ⟨hzeros, S.mode 0, S.mode 1, S.J, S.q 0, S.q 1, bp - _, bm - _, v, P, H,
    hplus, hminus, hne, hlo, hhi, hqp, hqm, hdp, hdm, ?_, hap, ham, hsmall,
    hP, hnormalized, hpartition, ?_, ?_⟩
  · simp only [H, add_sub_cancel]
  · exact lastMode_scalarBound_of_coefficients hC hap ham
      (hsmall.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ hC))
  · simpa only [H, v, witnessLastMode_berezin_exp, add_sub_cancel] using hpartition

/-- Read the insertion datum and its action bound from the source displays. -/
theorem lastMode_readout_of_zeroSourceAt
    {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    {M : LastModeMatchedDispersion β w Dk δ} {T : RGTorusShape} {y : Fin 3 → ℂ}
    {Δ Z₀ : ℂ} {C : ℝ} (h : LastModeZeroSourceAt M T y Δ Z₀ C) :
    ∃ data : WitnessLastModeZeroSource T y Dk Δ Z₀ (C * δ),
      data.prefactor ≠ 0 ∧
      data.plusZero = rgFourierProjection M.bulk.pPlus ∧
      data.minusZero = rgFourierProjection M.bulk.pMinus ∧
      ‖data.action‖ ≤ (C + C * δ) * (‖pair (n := 2) 0 0‖ +
        ‖pair (n := 2) 1 1‖ + ‖pair (n := 2) 0 0 * pair (n := 2) 1 1‖) := by
  obtain ⟨hz, kp, km, J, qp, qm, up, um, v, P, H, hp, hm, hne,
    -, -, -, -, -, -, hH, hap, ham, hu, hP, hnorm, hZ, -, -⟩ := h
  let data : WitnessLastModeZeroSource T y Dk Δ Z₀ (C * δ) :=
    ⟨_, _, hz, kp, km, hp, hm, hne, P, H, ⟨_, _, v, hH⟩, hnorm, hZ⟩
  exact ⟨data, hP, rfl, rfl, lastMode_actionBound_of_sourceCoefficientBounds data
    _ _ up um v C (C * δ) hH hap ham hu⟩

/-- Uniform assembly of the zero-source proposition from the seven steps.
The bulk scalar and its bound are shared across all finite-volume histories
of the given matching. -/
theorem lastModeZeroSourceFormula_of_steps
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {K : Set NormalizedLiquidWeight} {Dsp : RgDispersionFamily Ξ} {dBeta : ℝ → ℝ}
    {matched : LastModeMatchingFamily D K Dsp dBeta}
    (hsteps : ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in Filter.atTop,
      dBeta β ≤ 1 ∧ ∀ hβ : β ∈ D.betaRange,
      ∃ Δ : Ξ → NormalizedLiquidWeight → ℂ,
      (∀ ξ ∈ D.parameterRange, ∀ w ∈ K, ‖Δ ξ w‖ ≤ C * dBeta β) ∧
      ∀ F : Finset FirstSourceEdge, ∃ N : ℕ,
        ∀ ξ (hξ : ξ ∈ D.parameterRange), ∀ w (hw : w ∈ K),
        ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ (T.scale : ℕ) →
          ∀ (y : Fin 3 → ℂ), IsUnitTwist y →
            ∃ S : LastModeMovingCoordinates T y,
              LastModeSourceFormulaSteps D β ξ T hT w.toLiquidHoneycombWeights y
                (matched β hβ ξ hξ w hw) S C (Δ ξ w) F) :
    LastModeZeroSourceFormula matched := by
  obtain ⟨C, hC, h⟩ := hsteps
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with β hβ hmem
  obtain ⟨Δ, hΔ, h⟩ := hβ.2 hmem
  refine ⟨Δ, hΔ, fun F => ?_⟩
  obtain ⟨N, h⟩ := h F
  refine ⟨N, ?_⟩
  intro ξ hξ w hw T hT hN y hy
  obtain ⟨S, hS⟩ := h ξ hξ w hw T hT hN y hy
  exact lastMode_zeroSourceAt_of_steps hmem hξ hy hC.le hβ.1 hS

/-- The zero-source formula supplies the common datum and its action bound
at every allowed torus and twist. -/
theorem lastMode_zeroSource_and_actionBound_of_formula
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {K : Set NormalizedLiquidWeight} {Dsp : RgDispersionFamily Ξ} {dBeta : ℝ → ℝ}
    {matched : LastModeMatchingFamily D K Dsp dBeta}
    (cutOf : RgCutoffFamily Ξ) (h : LastModeZeroSourceFormula matched)
    (hcut : ∀ β ξ T w y, (cutOf β ξ T w y).cutoff.weights = w) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in Filter.atTop, β ∈ D.betaRange →
      ∃ Δ : Ξ → NormalizedLiquidWeight → ℂ, ∃ N : ℕ,
        ∀ ξ ∈ D.parameterRange, ∀ w ∈ K,
        ‖Δ ξ w‖ ≤ C * dBeta β ∧
          ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ (T.scale : ℕ) →
            ∀ (y : Fin 3 → ℂ), IsUnitTwist y →
              ∃ data : WitnessLastModeZeroSource T y (Dsp β ξ w.toLiquidHoneycombWeights)
                (Δ ξ w) (firstIntegratedInsertionBerezin D β ξ T hT
                  (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y 1) (C * dBeta β),
                data.prefactor ≠ 0 ∧
                ‖data.action‖ ≤ (C + C * dBeta β) * (‖pair (n := 2) 0 0‖ +
                  ‖pair (n := 2) 1 1‖ + ‖pair (n := 2) 0 0 * pair (n := 2) 1 1‖) := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with β hβ hβmem
  obtain ⟨Δ, hΔ, h⟩ := hβ hβmem
  obtain ⟨N, hN⟩ := h ∅
  refine ⟨Δ, N, ?_⟩
  intro ξ hξ w hw
  refine ⟨hΔ ξ hξ w hw, ?_⟩
  intro T hmem hsize y hy
  obtain ⟨data, hpref, -, -, haction⟩ :=
    lastMode_readout_of_zeroSourceAt (hN ξ hξ w hw T hmem hsize y hy)
  have heq := firstIntegratedInsertionBerezin_one_eq_rgBerezin D β hβmem ξ hξ T hmem
    (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y hy
  rw [hcut] at heq
  rw [heq]
  exact ⟨data, hpref, haction⟩

/-- A common action constant follows from the zero-source coefficient bounds
when the decay scale is eventually at most one. -/
theorem lastMode_uniformAction_of_formula
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {K : Set NormalizedLiquidWeight} {Dsp : RgDispersionFamily Ξ} {dBeta : ℝ → ℝ}
    {matched : LastModeMatchingFamily D K Dsp dBeta}
    (cutOf : RgCutoffFamily Ξ) (h : LastModeZeroSourceFormula matched)
    (hcut : ∀ β ξ T w y, (cutOf β ξ T w y).cutoff.weights = w)
    (hsmall : ∀ᶠ β : ℝ in Filter.atTop, dBeta β ≤ 1) :
    ∃ Bnd : ℝ, 0 ≤ Bnd ∧ ∀ᶠ β : ℝ in Filter.atTop, β ∈ D.betaRange →
      ∃ Δ : Ξ → NormalizedLiquidWeight → ℂ, ∃ N : ℕ,
        ∀ ξ ∈ D.parameterRange, ∀ w ∈ K,
          ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ (T.scale : ℕ) →
            ∀ (y : Fin 3 → ℂ), IsUnitTwist y →
              ∃ data : WitnessLastModeZeroSource T y (Dsp β ξ w.toLiquidHoneycombWeights)
                (Δ ξ w) (firstIntegratedInsertionBerezin D β ξ T hT
                  (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y 1)
                (Classical.choose h * dBeta β),
                data.prefactor ≠ 0 ∧ ‖data.action‖ ≤ Bnd := by
  let C := Classical.choose h
  have hC : 0 < C := (Classical.choose_spec h).1
  have hs := (Classical.choose_spec h).2
  let B : ℝ := ‖pair (n := 2) 0 0‖ + ‖pair (n := 2) 1 1‖ +
    ‖pair (n := 2) 0 0 * pair (n := 2) 1 1‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨2 * C * B, by positivity, ?_⟩
  filter_upwards [hs, hsmall] with β hβ hd hβmem
  obtain ⟨Δ, _, h⟩ := hβ hβmem
  obtain ⟨N, hN⟩ := h ∅
  refine ⟨Δ, N, ?_⟩
  intro ξ hξ w hw T hT hsize y hy
  obtain ⟨data, hpref, -, -, haction⟩ :=
    lastMode_readout_of_zeroSourceAt (hN ξ hξ w hw T hT hsize y hy)
  have heq := firstIntegratedInsertionBerezin_one_eq_rgBerezin D β hβmem ξ hξ T hT
    (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y hy
  rw [hcut] at heq
  rw [heq]
  refine ⟨data, hpref, ?_⟩
  have hle : C + C * dBeta β ≤ 2 * C := by nlinarith
  exact haction.trans (mul_le_mul_of_nonneg_right hle hB)

end TiltedIsing.Impl.Transfer
