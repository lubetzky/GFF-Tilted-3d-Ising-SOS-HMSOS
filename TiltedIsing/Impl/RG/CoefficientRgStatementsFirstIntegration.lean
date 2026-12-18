-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesUniformStatements
public import TiltedIsing.Impl.RG.CriticalFlowPrescribedBetaStatements
public import TiltedIsing.Impl.RG.CoefficientRgStatementCarriers
public import TiltedIsing.Impl.RG.CoefficientRgStatementsWitnesses
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesStatements
public import TiltedIsing.Impl.RG.CriticalFlowDefs
public import TiltedIsing.Impl.RG.CriticalFlowHistoryNorms
public import TiltedIsing.Impl.RG.CriticalFlowFixedDispersionStatement
public import TiltedIsing.Impl.RG.TorusFirstStepActualBerezin
public import TiltedIsing.Impl.RG.TorusFirstStepFixedRootOutput
public import TiltedIsing.Impl.RG.TorusFirstStepImageIdentification
public import TiltedIsing.Impl.RG.TorusFirstStepTwistedKernels
public import TiltedIsing.Impl.RG.TorusFirstStepTorusGram
public import TiltedIsing.Impl.RG.TorusFirstStepSingularTwist
public import TiltedIsing.Impl.RG.TorusFirstStepModeSplit
public import TiltedIsing.Impl.RG.TorusFirstTreesSpatialActivity
public import TiltedIsing.Impl.RG.FirstSourcesFreeEdges
public import TiltedIsing.Impl.RG.BulkFirstStepRates

/-!
# First-integration discharge interface for coefficient-RG

Source: the proof of Theorem 5.1 [`thm:coefficient-rg`], §5.8 [`sec:rg-proof-completion`]. The lines
§5.8 [`sec:rg-proof-completion`] assert that the first-step kernels satisfy the initial-data,
local-coefficient, normalization, and propagator hypotheses of the two flow
theorems. The proposition below records those requirements separately; it is
not a premise of any source node.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Lozenge.TorusPatterns
open TiltedIsing.Impl.Grassmann
open scoped ENNReal
open scoped ComplexConjugate
open scoped BigOperators

noncomputable local instance coefficientRgFirstStepTorusVerticesFintype (T : RGTorusShape) :
    Fintype (QuotientHexVertex (rgPeriodLattice T.basis)) := Fintype.ofFinite _

/-! ### Source-indexed torus kernel carriers, Theorem 5.15 [`thm:torus-first-step`] -/

/-- A slow-field occurrence on the finite torus, retaining the four field
labels and the quotient position. -/
abbrev CoefficientRgTorusFirstStepOccurrence (T : RGTorusShape) :=
  Fin 4 × QuotientHexVertex (rgPeriodLattice T.basis)

noncomputable local instance coefficientRgFirstStepTorusOccurrenceDecidableEq
    (T : RGTorusShape) : DecidableEq (CoefficientRgTorusFirstStepOccurrence T) :=
  Classical.decEq _

/-- The finite source multi-index in the torus first-step expansion. -/
abbrev CoefficientRgTorusFirstStepMultiIndex (T : RGTorusShape) :=
  RGTorusEdgeOrbit T →₀ ℕ

/-- The source multi-index before passing to a torus quotient. -/
abbrev CoefficientRgFirstStepPlanarMultiIndex := FirstSourceEdge →₀ ℕ

/-- Spatial positions supporting a fermion monomial and its source marks.
The source endpoints are added whenever the corresponding source degree is
positive (Theorem 5.13 [`thm:bulk-first-step`]). -/
noncomputable def coefficientRgTorusFirstStepSpatialFootprint
    (T : RGTorusShape)
    (S : Finset (CoefficientRgTorusFirstStepOccurrence T))
    (m : CoefficientRgTorusFirstStepMultiIndex T) :
    Finset (QuotientHexVertex (rgPeriodLattice T.basis)) := by
  classical
  exact (S.image Prod.snd) ∪ m.support.biUnion rgTorusEdgeOrbitSupport

/-- The stretched quotient distance between two torus positions, used as
the edge cost in the source's minimum spanning-tree length. -/
noncomputable def coefficientRgTorusFirstStepEdgeCost
    (T : RGTorusShape) (x y : QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ :=
  Real.sqrt (1 + max
    (infraredTorusDistance (rgPeriodLattice T.basis) (x.1 - y.1))
    (infraredTorusDistance (rgPeriodLattice T.basis) (y.1 - x.1)))

/-- The minimum spanning-tree length of a finite torus support. This is the
quotient version of the source length in §5.3 [`sec:first-integration`], with the
torus distance from Corollary 5.35 [`cor:infrared-torus`] (Theorem 5.15 [`thm:torus-first-step`]). -/
noncomputable def coefficientRgTorusFirstStepSupportLength (T : RGTorusShape)
    (S : Finset (QuotientHexVertex (rgPeriodLattice T.basis))) : ℝ := by
  classical
  exact if hS : S.Nonempty then
    sInf {r : ℝ | ∃ G : SimpleGraph {x // x ∈ S}, G.IsTree ∧
      r = ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun x y => coefficientRgTorusFirstStepEdgeCost T x.1 y.1,
          by intro x y; simp [coefficientRgTorusFirstStepEdgeCost, max_comm]⟩ e}
  else 0

/-- The spatially weighted norm of the actual nonconstant torus kernels,
rooted at quotient positions, with the source field-degree weight `c`. -/
noncomputable def coefficientRgTorusFirstStepKernelNorm (T : RGTorusShape)
    (K : Finset (CoefficientRgTorusFirstStepOccurrence T) → ℂ)
    (a : ℝ) (c : {x : ℝ // 0 < x}) : ℝ≥0∞ := by
  classical
  exact ⨆ x : QuotientHexVertex (rgPeriodLattice T.basis),
    ∑' S : Finset (CoefficientRgTorusFirstStepOccurrence T),
      if x ∈ S.image Prod.snd then
        ENNReal.ofReal (‖K S‖ * c.val ^ S.card *
          Real.exp (a * coefficientRgTorusFirstStepSupportLength T
            (S.image Prod.snd)))
      else 0

/-- Evaluate the source monomial in the coefficient convention of
Theorem 5.13 [`thm:bulk-first-step`]: the coefficient of `A^m` already includes `1/m!`, so this
monomial contributes only the powers of the source variables. -/
noncomputable def coefficientRgTorusFirstStepSourceMonomial
    {T : RGTorusShape} (A : RGTorusEdgeOrbit T →₀ ℂ)
    (m : CoefficientRgTorusFirstStepMultiIndex T) : ℂ := by
  classical
  exact ∏ e ∈ m.support, A e ^ m e

/-- Evaluate the source-marked kernel series at a finite source assignment. -/
noncomputable def coefficientRgTorusFirstStepKernelAt
    {T : RGTorusShape}
    (K : Finset (CoefficientRgTorusFirstStepOccurrence T) →
      CoefficientRgTorusFirstStepMultiIndex T → ℂ)
    (A : RGTorusEdgeOrbit T →₀ ℂ)
    (S : Finset (CoefficientRgTorusFirstStepOccurrence T)) : ℂ :=
  ∑' m, K S m * coefficientRgTorusFirstStepSourceMonomial A m

/-- The scalar source series generated by the empty slow-field support. -/
noncomputable def coefficientRgTorusFirstStepScalarValue
    {T : RGTorusShape}
    (J : CoefficientRgTorusFirstStepMultiIndex T → ℂ)
    (A : RGTorusEdgeOrbit T →₀ ℂ) : ℂ :=
  ∑' m, J m * coefficientRgTorusFirstStepSourceMonomial A m

/-- The marked spatial norm keeps source locations in the footprint, as
required by eq. (5.10) [`eq:source-marked-norm`] (Theorem 5.13 [`thm:bulk-first-step`]). -/
noncomputable def coefficientRgTorusFirstStepMarkedNorm (T : RGTorusShape)
    (K : Finset (CoefficientRgTorusFirstStepOccurrence T) →
      CoefficientRgTorusFirstStepMultiIndex T → ℂ)
    (a : ℝ) (c : {x : ℝ // 0 < x}) (ρ : {x : ℝ // 0 ≤ x}) : ℝ≥0∞ := by
  classical
  exact ⨆ x : QuotientHexVertex (rgPeriodLattice T.basis),
    ∑' S : Finset (CoefficientRgTorusFirstStepOccurrence T),
      ∑' m : CoefficientRgTorusFirstStepMultiIndex T,
        if x ∈ coefficientRgTorusFirstStepSpatialFootprint T S m then
          ENNReal.ofReal (‖K S m‖ * c.val ^ S.card *
            ρ.val ^ m.sum (fun _ k => k) *
            Real.exp (a * coefficientRgTorusFirstStepSupportLength T
              (coefficientRgTorusFirstStepSpatialFootprint T S m)))
        else 0

/-! ### Output carriers for the first-integration completion -/

/-- The actual unnormalized slow Berezin integral after the Fourier and
mode-split changes of variables. Both determinants are retained, so this
identity makes no division at a vanishing mode. This is the equality clause
of the `torusFirstStep_zeroMode_actual_unnormalizedSlowIntegral`
(Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
def CoefficientRgTorusFirstStepSlowIntegralIdentity
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) (hT : T ∈ F.tori) (C : FirstIntegrationCutoff)
    (y : Fin 3 → ℂ) (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (A : RGTorusEdgeOrbit T → ℂ) : Prop :=
  ((LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * Fintype.card
      (HexCoord ⧸ rgPeriodLattice T.basis))))
      (Pi.basisFun ℂ (Fin (2 * Fintype.card
        (HexCoord ⧸ rgPeriodLattice T.basis))))
      (torusFirstStepActualModeSplitGrassmannEquiv (T := T) C y).toLinearMap).det *
      (LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * Fintype.card
        (HexCoord ⧸ rgPeriodLattice T.basis))))
        (Pi.basisFun ℂ (Fin (2 * Fintype.card
          (HexCoord ⧸ rgPeriodLattice T.basis))))
        (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap).det *
      rgBerezin F β hβ ξ hξ T hT C.weights y hy A =
      berezin (torusFirstStepActualSlowModeCount (T := T) C y)
        (firstStepFastBerezinPartial
          (torusFirstStepActualFastModeCount (T := T) C y)
          (torusFirstStepActualSlowModeCount (T := T) C y)
          (cast (congrArg Algebra
            (torusFirstStepActualModeSplitCardEq (T := T) C y).symm)
            (ExteriorAlgebra.map
              (torusFirstStepActualModeSplitGrassmannEquiv (T := T) C y).toLinearMap
              (ExteriorAlgebra.map
                (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
                (IsNilpotent.exp
                  (torusFirstStepRGInsertion F β ξ T hT C.weights y A) *
                  bilinearExp (Fintype.card
                    (HexCoord ⧸ rgPeriodLattice T.basis))
                    (rgBerezinTorusKernel C.weights y)))))))

/-- Constants in the torus first-step estimates. They are selected before
the torus size and twist, as required by Theorem 5.15 [`thm:torus-first-step`]. -/
structure CoefficientRgTorusFirstStepParameters (w : LiquidHoneycombWeights) where
  cutoff : TorusFirstStepCutoff
  cutoffWeights : cutoff.cutoff.weights = w
  spatialExponent : ℝ
  spatialExponent_pos : 0 < spatialExponent
  decayConstant : ℝ
  decayConstant_pos : 0 < decayConstant
  kernelConstant : ℝ
  kernelConstant_pos : 0 < kernelConstant
  sourceRadius : ℝ
  sourceRadius_pos : 0 < sourceRadius

/-- The action at scale `j`, stored as the source's low-form class. The
local readout, beta coefficient, and norm are the class invariants used by
the critical-flow statements; no raw coefficient array is exposed as an
output. The norm is the infimum over all representatives. Source: §5.4.1 [`sec:infrared-scales`]. -/
structure CoefficientRgEffectiveActionHistory
    (D : AdaptedInfraredCutoffData) (κ ρ : ℝ) where
  action : ∀ j : ℕ, SourceRGAction D j
  localReadout : ∀ j : ℕ, JetLocalCoefficients
  localReadout_eq : ∀ j,
    localReadout j = (action j).localPart
  propagatedReadout : ∀ j : ℕ, JetLocalCoefficients
  betaCoefficient : ∀ j : ℕ, JetLocalCoefficients
  betaCoefficient_eq : ∀ j,
    betaCoefficient j = (action j).betaIncrement (propagatedReadout j)
  normInfimum : ∀ j : ℕ, ℝ≥0∞
  normInfimum_eq : ∀ j,
    normInfimum j = SourceRGAction.rootSize (D := D) (j := j) κ ρ (action j)

/-- The actual finite-torus objects used by the first integration. The
quadratic kernel and insertion are definitionally tied to `rgBerezin`; the
remaining fields reuse the torus kernel, Gram, and zero-mode statements
already proved. The scalar normalization stays separate from the
interaction insertion, as in Theorem 5.15 [`thm:torus-first-step`]. -/
structure CoefficientRgTorusFirstStepOutput
    {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ F.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (c : {x : ℝ // 0 < x})
    (P : CoefficientRgTorusFirstStepParameters w) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1) where
  /-- The effective kernels `w^(1)(S;m)` in the source expansion, with the
  actual torus slow-field support and finite edge multi-index. -/
  effectiveKernel : Finset (CoefficientRgTorusFirstStepOccurrence T) →
    CoefficientRgTorusFirstStepMultiIndex T → ℂ
  /-- Scalar jets are the empty-support coefficients of that same expansion. -/
  scalarJet : CoefficientRgTorusFirstStepMultiIndex T → ℂ
  scalarJet_eq : ∀ m, scalarJet m = effectiveKernel ∅ m
  deltaBeta : ℝ
  deltaBeta_eq : deltaBeta = P.kernelConstant *
    Real.exp (-P.decayConstant * Real.rpow β (2 / 5 : ℝ))
  /-- Zero-source extensive scalar bound, with `T.scale` the torus volume
  scale `N₀` (Theorem 5.15 [`thm:torus-first-step`]). -/
  scalarZeroSourceBound :
    ‖coefficientRgTorusFirstStepScalarValue scalarJet (0 : RGTorusEdgeOrbit T →₀ ℂ)‖ ≤
      P.kernelConstant * deltaBeta *
        (Fintype.card (QuotientHexVertex (rgPeriodLattice T.basis)) : ℕ)
  /-- Source scalar bound on every smaller source polydisc. -/
  scalarSourceBound : ∀ (A : RGTorusEdgeOrbit T →₀ ℂ)
    (ρ : ℝ), 0 ≤ ρ → ρ ≤ P.sourceRadius →
    (∀ e ∈ A.support, ‖A e‖ ≤ ρ) →
      ‖coefficientRgTorusFirstStepScalarValue scalarJet A‖ ≤
        P.kernelConstant * deltaBeta *
            (Fintype.card (QuotientHexVertex (rgPeriodLattice T.basis)) : ℕ) +
          P.kernelConstant * ρ * A.support.card
  /-- Effective nonconstant kernels on the source polydisc obey the
  torus-distance anchored norm estimate (Theorem 5.15 [`thm:torus-first-step`]). -/
  effectiveKernelBound : ∀ (A : RGTorusEdgeOrbit T →₀ ℂ)
    (ρ : ℝ), 0 ≤ ρ → ρ ≤ P.sourceRadius →
    (∀ e ∈ A.support, ‖A e‖ ≤ ρ) →
      coefficientRgTorusFirstStepKernelNorm T
        (fun S => coefficientRgTorusFirstStepKernelAt effectiveKernel A S)
        P.spatialExponent c ≤
          ENNReal.ofReal (P.kernelConstant * (deltaBeta + ρ))
  /-- Marked kernels retain their source locations and repeated marks in the
  spatial norm, including empty slow support (Theorem 5.15 [`thm:torus-first-step`]). -/
  sourceMarkedKernelBound : ∀ (ρ : ℝ) (hρ : 0 ≤ ρ), ρ ≤ P.sourceRadius →
    coefficientRgTorusFirstStepMarkedNorm T effectiveKernel P.spatialExponent
      c ⟨ρ, hρ⟩ ≤
        ENNReal.ofReal (P.kernelConstant * (deltaBeta + ρ))
  quadraticKernel : Matrix (Fin (Fintype.card
    (HexCoord ⧸ rgPeriodLattice T.basis)))
    (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ
  quadraticKernel_eq : quadraticKernel = rgBerezinTorusKernel w y
  interactionInsertion : (RGTorusEdgeOrbit T →₀ ℂ) → Algebra (Fintype.card
    (HexCoord ⧸ rgPeriodLattice T.basis))
  interactionInsertion_eq : ∀ A, interactionInsertion A =
    torusFirstStepRGInsertion F β ξ T hT w y A
  /-- A zero of the actual torus quadratic symbol has cutoff one, remains in
 the slow sector, and has zero diagonal slow quadratic coefficient. The
 mode-split theorem supplies the corresponding unnormalized
 Berezin-integral identity (Theorem 5.15 [`thm:torus-first-step`]). -/
  zeroModeRetained : ∀ η : AddChar
      (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ,
    rgBerezinModeSymbol w y η = 0 →
      torusFirstStepActualModeCutoff P.cutoff.cutoff y η = 1 ∧
      (torusFirstStepCharacterModeIndex T) η ∉
        torusFirstStepActualFastModeFinset P.cutoff.cutoff y ∧
      Matrix.diagonal (fun i => rgBerezinModeSymbol w y
        ((torusFirstStepCharacterModeIndex T).symm i))
          ((torusFirstStepCharacterModeIndex T) η)
          ((torusFirstStepCharacterModeIndex T) η) = 0
  /-- The actual fast-mode Fubini identity, with the Fourier and mode-split
 determinants retained. This is the identity and states that
 vanishing modes remain in the unnormalized slow Berezin integral (Theorem 5.15 [`thm:torus-first-step`]). -/
  zeroModeUnnormalizedSlowIntegral : ∀ A : RGTorusEdgeOrbit T → ℂ,
    CoefficientRgTorusFirstStepSlowIntegralIdentity F β hβ ξ hξ T hT
      P.cutoff.cutoff y hy hy₁ hy₂ A

/-- Zero-source smallness furnished directly by the torus first-step
output.  This is the bound on the actual source-evaluated kernel which is
available before identifying its bulk limit with the endpoint norm used by
the RG flow (Theorem 5.15 [`thm:torus-first-step`]). -/
theorem coefficientRgTorusFirstStepOutput_zeroSourceKernelBound
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    {T : RGTorusShape} {hT : T ∈ F.tori} {w : LiquidHoneycombWeights}
    {c : {x : ℝ // 0 < x}} {P : CoefficientRgTorusFirstStepParameters w}
    {y : Fin 3 → ℂ} {hy : y 0 = 1}
    {hy₁ : ‖y 1‖ = 1} {hy₂ : ‖y 2‖ = 1}
    (O : CoefficientRgTorusFirstStepOutput F β hβ ξ hξ T hT w c P y hy hy₁ hy₂) :
    coefficientRgTorusFirstStepKernelNorm T
      (fun S => coefficientRgTorusFirstStepKernelAt O.effectiveKernel
        (0 : RGTorusEdgeOrbit T →₀ ℂ) S)
      P.spatialExponent c ≤ ENNReal.ofReal (P.kernelConstant * O.deltaBeta) := by
  have h := O.effectiveKernelBound (0 : RGTorusEdgeOrbit T →₀ ℂ)
    0 (by norm_num) (le_of_lt P.sourceRadius_pos) (by
      intro e he
      simp at he)
  simpa [add_zero] using h

/-- The source coefficient of the fixed first step at a finite source `A` on
`J`, on the complete combined carrier: interaction vertices carry the edge
source multipliers of the edges of `J`, pure source vertices only those of `J`
(Step 6 of the proof of Proposition 5.12 [`st:first-sources`]). The coefficient of `coefficientRgFirstStepSignedBulkAt`. -/
@[expose] noncomputable def coefficientRgFirstStepSourceCoefficient
    {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (D : FirstIntegrationCutoff) (J : Finset FirstSourceEdge) (A : J → ℂ) :
    FirstSourceCombinedInput → ℂ :=
  firstSourceCombinedCoefficient Q D.weights (fun _ => 1)
    (fun edge => ∑ e : J, if torusFirstStepSourceEdge e.val = edge then A e else 0)
    J (fun e => if h : e ∈ J then A ⟨e, h⟩ else 0)

/-- **The source-dependent part of the fixed signed first-step kernel**,
TERMWISE: each input tuple contributes its signed window coefficient at the
source `A` minus the same coefficient at zero source. A tuple whose coefficient
does not depend on `A` (no vertex carrying an edge of `J`) contributes zero, so
the series runs over the connected clusters meeting the sources only; at the
field-free support `S = ∅` its value is the source-dependent constant
`C(A) - C(0)` of the first integration ("including terms with no remaining
fermion field", the proof of Theorem 5.13 [`thm:bulk-first-step`]; §5.5.1 [`sec:bulk-sources`]). -/
@[expose] noncomputable def coefficientRgFirstStepSignedSourcePartAt
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (D : FirstIntegrationCutoff) (ζ : ℝ × ℝ → ℂ) (radius : ℝ)
    (sites : ℕ ≃ HexCoord) (J : Finset FirstSourceEdge) (A : J → ℂ)
    (S : Finset FieldOccurrence) : ℂ :=
  ∑' i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J),
    (initialEndpoint_signedGlobalCoefficient (firstSourceFiniteInputMap J)
        (coefficientRgFirstStepSourceCoefficient Q D J A ∘ firstSourceFiniteInputMap J)
        L M D ζ radius 1 sites i S -
      initialEndpoint_signedGlobalCoefficient (firstSourceFiniteInputMap J)
        (coefficientRgFirstStepSourceCoefficient Q D J 0 ∘ firstSourceFiniteInputMap J)
        L M D ζ radius 1 sites i S)

/-- At zero source the termwise source part vanishes. -/
theorem coefficientRgFirstStepSignedSourcePartAt_zero
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (D : FirstIntegrationCutoff) (ζ : ℝ × ℝ → ℂ) (radius : ℝ)
    (sites : ℕ ≃ HexCoord) (J : Finset FirstSourceEdge) (S : Finset FieldOccurrence) :
    coefficientRgFirstStepSignedSourcePartAt Q L M D ζ radius sites J 0 S = 0 := by
  simp [coefficientRgFirstStepSignedSourcePartAt]

/-- **The fixed-root bulk family is the actual signed source expansion** (Theorem 5.13 [`thm:bulk-first-step`]), in two clauses.

* `m = 0`: the zero-source coefficient is the actual zero-source signed kernel
  `initialEndpoint_bulkSignedKernel` (twist one), for every NONEMPTY support.
* `m ≠ 0`: on the open source polydisc of radius `sourceRadius`, where the
  coefficients are analytic (Theorem 5.13 [`thm:bulk-first-step`]: "All coefficients are analytic on
  the open source polydisc"; no assertion is made outside it), for every
  support `S` the tuple series of the TERMWISE source part
  `coefficientRgFirstStepSignedSourcePartAt` (each input tuple at `A` minus the
  same tuple at zero source) is summable, and the monomials `A^m`, `m ≠ 0`, sum
  to its value.

The coefficients already contain the source multi-index factorial (Theorem 5.13 [`thm:bulk-first-step`]),
and evaluation on a finite source set uses only the monomials `A^m`. -/
@[expose] noncomputable def coefficientRgTorusFirstStepSignedBulkExpansion
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (D : FirstIntegrationCutoff) (ζ : ℝ × ℝ → ℂ) (radius : ℝ)
    (sites : ℕ ≃ HexCoord)
    (sourceRadius : ℝ)
    (bulkKernel : Finset FieldOccurrence →
      CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (J : Finset FirstSourceEdge) : Prop :=
  (∀ S : Finset FieldOccurrence, S.Nonempty →
    bulkKernel S 0 =
      initialEndpoint_bulkSignedKernel Q L M D (fun _ => 1) ζ radius sites S) ∧
  ∀ (A : J → ℂ), (∀ e, ‖A e‖ < sourceRadius) → ∀ S : Finset FieldOccurrence,
    Summable (fun i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J) =>
      initialEndpoint_signedGlobalCoefficient (firstSourceFiniteInputMap J)
          (coefficientRgFirstStepSourceCoefficient Q D J A ∘ firstSourceFiniteInputMap J)
          L M D ζ radius 1 sites i S -
        initialEndpoint_signedGlobalCoefficient (firstSourceFiniteInputMap J)
          (coefficientRgFirstStepSourceCoefficient Q D J 0 ∘ firstSourceFiniteInputMap J)
          L M D ζ radius 1 sites i S) ∧
    HasSum
      (fun m : CoefficientRgFirstStepPlanarMultiIndex =>
        if m = 0 then 0 else bulkKernel S m * ∏ e ∈ m.support,
          (if h : e ∈ J then A ⟨e, h⟩ else 0) ^ m e)
      (coefficientRgFirstStepSignedSourcePartAt Q L M D ζ radius sites J A S)

/-- The actual signed bulk first-step kernel at a fixed finite source
assignment: the `bulk` in `TorusFirstStepPhysicalOutputClausesAt`
(Theorem 5.13 [`thm:bulk-first-step`]). -/
@[expose] noncomputable def coefficientRgFirstStepSignedBulkAt
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (D : TorusFirstStepCutoff) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (J : Finset FirstSourceEdge) (A : J → ℂ) :
    Finset FieldOccurrence → ℂ :=
  initialEndpoint_signedEffectiveKernel (firstSourceFiniteInputMap J)
    (firstSourceCombinedCoefficient Q D.cutoff.weights (fun _ => 1)
      (fun edge => ∑ e : J, if torusFirstStepSourceEdge e.val = edge then A e else 0)
      J (fun e => if h : e ∈ J then A ⟨e, h⟩ else 0) ∘ firstSourceFiniteInputMap J)
    L M D.cutoff D.profile.toFun D.cutoff.d.val sites

/-- The normalized slow output and its quantitative torus bounds at fixed
temperature and coefficient input, Theorem 5.15 [`thm:torus-first-step`]. This is verbatim the
first conjunct of the `TorusFirstStepPhysicalOutputClausesAt`; the
fixed-root convergence conjunct of that carrier is replaced by
`CoefficientRgTorusFirstStepRootedLimit`, stated in the output-colour
convention of the image contract. -/
@[expose] noncomputable def CoefficientRgTorusFirstStepSlowBoundsAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    (β : ℝ) (ξ : Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ N, T N ∈ F.tori)
    (D : TorusFirstStepCutoff) (a c R C δ : ℝ) (J : Finset FirstSourceEdge)
    (terms : ∀ N, (Fin 3 → ℂ) → (J → ℂ) → ℕ →
      Algebra (torusFirstStepSiteCount (T N))) : Prop :=
  ∀ N y, y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∃ K : Finset (Fin (2 * torusFirstStepSiteCount (T N))) → (J →₀ ℕ) → ℂ,
    ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R → ∀ A : J → ℂ, (∀ e, ‖A e‖ ≤ ρ) →
      ∃ scalar V, TorusFirstStepSlowOutputClauses F β ξ (hT N) D.cutoff y
        (torusFirstStepProjectSources (T N) J A) (terms N y A) scalar V ∧
        ‖scalar‖ ≤ C * δ * torusFirstStepSiteCount (T N) + C * ρ * J.card ∧
        (∀ root, torusFirstStepRootedKernelNorm (T N) a c (terms N y A) root ≤
          ENNReal.ofReal (C * (δ + ρ))) ∧
        (∀ U, HasSum (fun m : J →₀ ℕ => K U m * ∏ e ∈ m.support, A e ^ m e)
          (∑' r, (monomialBasis _).coord U (terms N y A r))) ∧
        (∀ root, torusFirstStepMarkedSourceNorm (T N) J a c ρ K root ≤
          ENNReal.ofReal (C * (δ + ρ)))

/-- The fixed sign of a physical output field in the planar external-field
convention: `-1` on a black output, `1` on a white output. Definitionally
the `torusFirstStepImageColourSign`. -/
@[expose] def coefficientRgFirstStepColourSign (black : Bool) : ℂ :=
  if black then -1 else 1

/-- The vertex phase of the local gauge removing the twist (Theorem 5.15 [`thm:torus-first-step`]):
the colour sign times the twist gauge. Definitionally the 
`torusFirstStepImageVertexPhase`. -/
@[expose] noncomputable def coefficientRgFirstStepVertexPhase
    (y : Fin 3 → ℂ) (v : HexVertex) : ℂ :=
  coefficientRgFirstStepColourSign v.2 * torusFirstStepLocalGauge y v

/-- The planar occurrence of a physical output vertex: the bulk kernel labels
an output by the colour of the input field to which its external leg
attaches, the opposite physical colour. Definitionally the 
`torusFirstStepImageOutputOccurrence`. -/
@[expose] def coefficientRgFirstStepOutputOccurrence (v : HexVertex) : FieldOccurrence :=
  firstTreePlanarOccurrence (v.1, !v.2)

/-- The ordered signed coefficient of a torus site series at a planar row
with the root pinned at the origin: legs at the planar positions `x`, with
colours `colour`, the exterior-ordering sign of the row and the vertex
phases at the planar positions. With `x` a lift of the quotient positions
this is the `torusFirstStepImageGaugedCoefficient` at the lift
`Fin.cons 0 x`. -/
@[expose] noncomputable def coefficientRgFirstStepRootedGaugedCoefficient
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (terms : ℕ → Algebra (torusFirstStepSiteCount T)) (n : ℕ)
    (colour : Fin (n + 2) → Bool) (x : Fin (n + 1) → HexCoord) : ℂ :=
  let lift : Fin (n + 2) → HexCoord := Fin.cons (α := fun _ => HexCoord) 0 x
  let v := fun i => torusFirstStepImageSiteIndex T
    (QuotientAddGroup.mk (lift i) : HexCoord ⧸ rgPeriodLattice T.basis) (colour i)
  let U := Finset.univ.image v
  let B := monomialBasis (torusFirstStepSiteCount T)
  let sign := B.coord U (ExteriorAlgebra.ιMulti ℂ (n + 2)
    (fun i => Pi.single (v i) 1))
  (∏ i, coefficientRgFirstStepVertexPhase y (lift i, colour i)) * sign *
    ∑' r, B.coord U (terms r)

/-- Fixed-root convergence of `thm:torus-first-step` (Theorem 5.15 [`thm:torus-first-step`]),
through a root-dependent section and in the local gauge removing the twist.
The root is pinned at the origin (either colour), as in the image
contract; by translation covariance of the coefficients (`it:rg-positive`)
and since the finite source set `J` is arbitrary, this is the convergence
"at each fixed root". The section `sec N` lifts the torus positions to the
plane, fixes the root, and eventually fixes every planar point; the
coefficients are compared at the lifted rows only, so no period image is
counted twice (the `torusFirstStep_localKernel_rootedError_eq_top_of_nonzero_pair`
shows that a pullback through the whole quotient map has infinite rooted
error). Ordered rows are weighted by `1/(n+1)!`, so the sum is the anchored
coefficient norm over occurrence sets containing the root. Convergence holds
in every smaller spatial norm and, for the fixed finite source set, on every
smaller source polydisc, uniformly in the normalized unit twists. -/
@[expose] noncomputable def CoefficientRgTorusFirstStepRootedLimit
    [LinearOrder FieldOccurrence] {J : Type} (T : ℕ → RGTorusShape) (a c R : ℝ)
    (sec : ∀ N, (HexCoord ⧸ rgPeriodLattice (T N).basis) → HexCoord)
    (bulk : (J → ℂ) → Finset FieldOccurrence → ℂ)
    (terms : ∀ N, (Fin 3 → ℂ) → (J → ℂ) → ℕ →
      Algebra (torusFirstStepSiteCount (T N))) : Prop :=
  (∀ N q, (QuotientAddGroup.mk (sec N q) : HexCoord ⧸ rgPeriodLattice (T N).basis) = q) ∧
  (∀ N, sec N 0 = 0) ∧
  (∀ v : HexCoord, ∀ᶠ N in Filter.atTop,
    sec N (QuotientAddGroup.mk v : HexCoord ⧸ rgPeriodLattice (T N).basis) = v) ∧
  ∀ a' ρ : ℝ, 0 < a' → a' < a → 0 ≤ ρ → ρ < R →
    Filter.Tendsto (fun N =>
      ⨆ (y : {y : Fin 3 → ℂ // y 0 = 1 ∧ ‖y 1‖ = 1 ∧ ‖y 2‖ = 1})
        (A : {A : J → ℂ // ∀ e, ‖A e‖ ≤ ρ}),
        ∑' (n : ℕ) (colour : Fin (n + 2) → Bool)
          (q : Fin (n + 1) → HexCoord ⧸ rgPeriodLattice (T N).basis),
          let x : Fin (n + 1) → HexCoord := fun i => sec N (q i)
          let occ : Fin (n + 2) → FieldOccurrence := fun i =>
            coefficientRgFirstStepOutputOccurrence
              (Fin.cons (α := fun _ => HexCoord) 0 x i, colour i)
          ENNReal.ofReal ((((n + 1).factorial : ℕ) : ℝ)⁻¹ *
            ‖coefficientRgFirstStepRootedGaugedCoefficient (T N) y.val
                (terms N y.val A.val) n colour x -
              initialEndpoint_orderedSupport (bulk A.val) occ‖ *
            c ^ (n + 2) * Real.exp (a' * anchoredTreeLength (Finset.univ.image occ))))
      Filter.atTop (nhds 0)

/-- Reflecting all external positions preserves the endpoint norm, including
the supremum over root positions and both spatial weights. -/
theorem conditionalRGInfraredEndpointNorm_reflect
    (ε : ConditionalRGDegreeParameter) (s κ : {x : ℝ // 0 < x})
    (W : ConditionalRGOrderedKernelFamily) :
    conditionalRGInfraredEndpointNorm ε s κ (fun n α x => W n α (fun i => -x i)) =
      conditionalRGInfraredEndpointNorm ε s κ W := by
  have hdist (x y : ℤ × ℤ) :
      momentumNorm ((-x).1 - (-y).1, (-x).2 - (-y).2) =
        momentumNorm (x.1 - y.1, x.2 - y.2) := by
    simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, momentumNorm]
    congr 1
    ring
  have hdiam {n : ℕ} (x : Fin n → ℤ × ℤ) :
      conditionalRGTupleDiameter (-x) = conditionalRGTupleDiameter x := by
    simp only [conditionalRGTupleDiameter, Pi.neg_apply, hdist]
  have htree {n : ℕ} (x : Fin n → ℤ × ℤ) :
      conditionalRGPositionTreeLength s.val (-x) = conditionalRGPositionTreeLength s.val x := by
    simp only [conditionalRGPositionTreeLength, conditionalRGPositionTreeCost,
      conditionalRGScaledEdgeLength, Pi.neg_apply, hdist]
  unfold conditionalRGInfraredEndpointNorm
  apply tsum_congr
  intro n
  split_ifs with hn
  · congr 1
    conv_rhs => rw [← (Equiv.neg (ℤ × ℤ)).iSup_comp]
    congr 1
    funext root
    apply tsum_congr
    intro α
    conv_rhs => rw [← (Equiv.neg (Fin n → ℤ × ℤ)).tsum_eq]
    apply tsum_congr
    intro x
    simp only [Equiv.neg_apply, Pi.neg_apply, hdiam, htree, neg_inj]
    rfl
  · rfl

/-- The ordered flavor lift of a source-free signed bulk coefficient
family, with the actual Fermi phases at the chart positions and the
signed support read at the reflected positions. -/
@[expose] noncomputable def coefficientRgTorusFirstStepOrderedBulkKernel
    [LinearOrder FieldOccurrence]
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ) :
    ConditionalRGOrderedKernelFamily :=
  fun _ α x => initialEndpoint_orderedSupport K
    (initialEndpoint_originalTuple α (fun i => -x i)) * infraredFermiPhase p α x

/-- The corrected ordered lift has exactly the endpoint norm of the fixed
signed kernel with its original lattice coefficient convention. -/
theorem coefficientRgTorusFirstStepOrderedBulkKernel_endpointNorm
    [LinearOrder FieldOccurrence]
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (ε : ConditionalRGDegreeParameter) (s κ : {x : ℝ // 0 < x}) :
    conditionalRGInfraredEndpointNorm ε s κ (coefficientRgTorusFirstStepOrderedBulkKernel K p) =
      conditionalRGInfraredEndpointNorm ε s κ (initialEndpoint_fermiKernel K p) := by
  rw [← conditionalRGInfraredEndpointNorm_reflect ε s κ (initialEndpoint_fermiKernel K p)]
  simp only [conditionalRGInfraredEndpointNorm, coefficientRgTorusFirstStepOrderedBulkKernel,
    initialEndpoint_fermiKernel, norm_mul, infraredFermiPhase_norm, mul_one]

/-- The ordered kernel with at least one field depends only on the nonempty
support coefficients (the vacuum coefficient enters only at `n = 0`). -/
theorem coefficientRgTorusFirstStepOrderedBulkKernel_congr_pos [LinearOrder FieldOccurrence]
    {K₁ K₂ : Finset FieldOccurrence → ℂ} (h : ∀ S, S.Nonempty → K₁ S = K₂ S)
    (p : Fin 2 → ℝ × ℝ) (n : ℕ) (hn : 0 < n) :
    coefficientRgTorusFirstStepOrderedBulkKernel K₁ p n =
      coefficientRgTorusFirstStepOrderedBulkKernel K₂ p n := by
  funext α x
  simp only [coefficientRgTorusFirstStepOrderedBulkKernel, initialEndpoint_orderedSupport]
  have key : ∀ (inst : DecidableEq FieldOccurrence) (v : Fin n → FieldOccurrence),
      (@Finset.image _ _ inst v Finset.univ).Nonempty := fun inst v =>
    ⟨v ⟨0, hn⟩, @Finset.mem_image_of_mem _ _ inst _ v _ (Finset.mem_univ _)⟩
  congr 2
  exact h _ (key _ _)

/-- All torus first-step outputs at fixed bulk parameters, together with
the common bulk kernels, the actual slow outputs and their fixed-root
convergence through a root-dependent section, uniformly in the normalized
unit-modulus twist (Theorem 5.15 [`thm:torus-first-step`]). -/
structure CoefficientRgTorusFirstStepFamilyOutput
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    (w : LiquidHoneycombWeights) (c : {x : ℝ // 0 < x})
    (P : CoefficientRgTorusFirstStepParameters w) (n₀ : ℕ)
    [LinearOrder FieldOccurrence] where
  output : ∀ (T : RGTorusShape) (hT : T ∈ F.tori),
    n₀ ≤ (T.scale : ℕ) → ∀ (y : Fin 3 → ℂ) (hy : y 0 = 1)
      (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1),
      CoefficientRgTorusFirstStepOutput F β hβ ξ hξ T hT w c P y hy hy₁ hy₂
  bulkKernel : Finset FieldOccurrence →
    CoefficientRgFirstStepPlanarMultiIndex → ℂ
  /-- The source-free signed bulk family retains the bulk rooted kernel
  estimate from Theorem 5.13 [`thm:bulk-first-step`]. The exponent can be any smaller positive
  spatial exponent, matching the fixed-root limit at Theorem 5.15 [`thm:torus-first-step`]. -/
  bulkKernelBound : ∀ (a : {x : ℝ // 0 < x}), a.val < P.spatialExponent →
    anchoredKernelNorm (fun S => bulkKernel S 0) a c ≤
      ENNReal.ofReal (P.kernelConstant ^ 2 *
        Real.exp (-P.decayConstant * Real.rpow β (2 / 5 : ℝ)))
  /-- The normalized slow-field output and its bounds, the fixed-root
  convergence of its actual kernels `terms` through a root-dependent section
  in the local gauge removing the twist, and the identification of the common
  bulk family with the actual signed expansion on the open source polydisc.
  The source set is universally quantified; the cutoff and quantitative
  constants are the ones selected by the first-step statement
  (Theorem 5.15 [`thm:torus-first-step`]; Theorem 5.13 [`thm:bulk-first-step`]). -/
  physicalOutput :
    ∃ L : ℕ+, ∃ M : Dimers.PlaneHoneycombMatching,
    ∃ sites : ℕ ≃ HexCoord,
      ∀ (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
        (J : Finset FirstSourceEdge)
        (T : ℕ → RGTorusShape),
        (hT : ∀ N, T N ∈ F.tori) →
        (hscale : Filter.Tendsto (fun N => ((T N).scale : ℕ))
          Filter.atTop Filter.atTop) →
        (hn₀ : ∀ N, n₀ ≤ ((T N).scale : ℕ)) →
        ∃ sec : ∀ N, (HexCoord ⧸ rgPeriodLattice (T N).basis) → HexCoord,
        ∃ terms : ∀ N, (Fin 3 → ℂ) → (J → ℂ) → ℕ →
          Algebra (torusFirstStepSiteCount (T N)),
          CoefficientRgTorusFirstStepSlowBoundsAt β ξ T hT P.cutoff
            P.spatialExponent c.val P.sourceRadius P.kernelConstant
            (Real.exp (-P.decayConstant * Real.rpow β (2 / 5 : ℝ)))
            J terms ∧
          CoefficientRgTorusFirstStepRootedLimit T P.spatialExponent c.val
            P.sourceRadius sec
            (coefficientRgFirstStepSignedBulkAt Q P.cutoff L M sites J) terms ∧
          coefficientRgTorusFirstStepSignedBulkExpansion Q L M
            P.cutoff.cutoff P.cutoff.profile.toFun P.cutoff.cutoff.d.val
            sites P.sourceRadius bulkKernel J

/-- Convert the bulk anchored estimate to the ordered endpoint norm used by
the conditional tree and fixed-dispersion statements. This makes the norm
bridge act on the same signed bulk family identified by the first-step
output (Theorem 5.13 [`thm:bulk-first-step`]). -/
theorem coefficientRgTorusFirstStepBulkEndpointNormBound
    {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    {w : LiquidHoneycombWeights} {c : {x : ℝ // 0 < x}}
    {P : CoefficientRgTorusFirstStepParameters w} {n₀ : ℕ}
    [LinearOrder FieldOccurrence]
    (O : CoefficientRgTorusFirstStepFamilyOutput F β hβ ξ hξ w c P n₀)
    (a : {x : ℝ // 0 < x}) (ha : a.val < P.spatialExponent)
    (p : Fin 2 → ℝ × ℝ) (ε : ConditionalRGDegreeParameter)
    (s κ : {x : ℝ // 0 < x}) (η : ℝ)
    (hs₁ : s.val ≤ 1) (hη : 0 < η)
    (hmargin : 2 * κ.val * Real.sqrt s.val + η ≤ a.val)
    (hreserve : 4 / ε.val ≤ c.val) :
    conditionalRGInfraredEndpointNorm ε s κ
      (coefficientRgTorusFirstStepOrderedBulkKernel
        (fun S => O.bulkKernel S 0) p) ≤
      ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) *
        (s.val ^ 2)⁻¹) *
        ENNReal.ofReal (P.kernelConstant ^ 2 *
          Real.exp (-P.decayConstant * Real.rpow β (2 / 5 : ℝ))) := by
  calc
    _ ≤ ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) *
          (s.val ^ 2)⁻¹) *
        anchoredKernelNorm (fun S => O.bulkKernel S 0) a c :=
      by
        rw [coefficientRgTorusFirstStepOrderedBulkKernel_endpointNorm]
        exact initialEndpoint_norm_le (fun S => O.bulkKernel S 0) p ε s κ η a c
          hs₁ hη hmargin hreserve
    _ ≤ _ := mul_le_mul' le_rfl (O.bulkKernelBound a ha)

/-- The first-step signed bulk output gives the ordered endpoint norm
smallness required by both RG children once the endpoint scale and margin
are fixed. The exponential rate absorbs the finite conversion factor from
the anchored norm (Theorem 5.13 [`thm:bulk-first-step`]). -/
theorem coefficientRgTorusFirstStepBulkEndpointNorm_small_eventually
    {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {w : LiquidHoneycombWeights}
    [LinearOrder FieldOccurrence]
    (c : {x : ℝ // 0 < x}) (P : CoefficientRgTorusFirstStepParameters w)
    (n₀ : ℕ)
    (a : {x : ℝ // 0 < x}) (ha : a.val < P.spatialExponent)
    (p : Fin 2 → ℝ × ℝ) (εtree : ConditionalRGDegreeParameter)
    (εcrit : ConditionalRGDegreeParameter)
    (s κ : {x : ℝ // 0 < x}) (η : ℝ)
    (hs₁ : s.val ≤ 1) (hη : 0 < η)
    (hmargin : 2 * κ.val * Real.sqrt s.val + η ≤ a.val)
    (hreserveTree : 4 / εtree.val ≤ c.val)
    (hreserveCrit : 4 / εcrit.val ≤ c.val) :
    ∀ᶠ β : ℝ in Filter.atTop,
      ∀ (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
        (O : CoefficientRgTorusFirstStepFamilyOutput F β hβ ξ hξ w
          c P n₀),
        conditionalRGInfraredEndpointNorm εtree s κ
          (coefficientRgTorusFirstStepOrderedBulkKernel
            (fun S => O.bulkKernel S 0) p) ≤ ENNReal.ofReal εtree.val ∧
        conditionalRGInfraredEndpointNorm εcrit s κ
          (coefficientRgTorusFirstStepOrderedBulkKernel
            (fun S => O.bulkKernel S 0) p) ≤ ENNReal.ofReal (εcrit.val ^ 2) := by
  let cost : ℝ := 16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹
  have hcost : 0 < cost := by
    have hspos : 0 < s.val := s.property
    dsimp [cost]
    positivity
  let rate : ℝ → ℝ := fun β =>
    (cost * P.kernelConstant ^ 2) *
      Real.exp (-P.decayConstant * Real.rpow β (2 / 5 : ℝ))
  have hlim : Filter.Tendsto rate Filter.atTop (nhds 0) := by
    simpa only [rate] using
      firstBulkRate_tendsto_zero (cost * P.kernelConstant ^ 2)
        P.decayConstant P.decayConstant_pos
  have hsmall : ∀ᶠ β : ℝ in Filter.atTop,
      rate β < min εtree.val (εcrit.val ^ 2) :=
    (tendsto_order.1 hlim).2 _
      (lt_min εtree.property.1 (sq_pos_of_pos εcrit.property.1))
  filter_upwards [hsmall] with β hβsmall
  intro hβ ξ hξ O
  have hrateTree : rate β ≤ εtree.val :=
    (hβsmall.trans_le (min_le_left _ _)).le
  have hrateFlow' : rate β ≤ εcrit.val ^ 2 :=
    (hβsmall.trans_le (min_le_right _ _)).le
  have hnorm := coefficientRgTorusFirstStepBulkEndpointNormBound
    O a ha p εtree s κ η hs₁ hη hmargin hreserveTree
  have hnorm' : conditionalRGInfraredEndpointNorm εtree s κ
      (coefficientRgTorusFirstStepOrderedBulkKernel
        (fun S => O.bulkKernel S 0) p) ≤ ENNReal.ofReal (rate β) := by
    calc
      _ ≤ ENNReal.ofReal cost * ENNReal.ofReal
          (P.kernelConstant ^ 2 *
            Real.exp (-P.decayConstant * Real.rpow β (2 / 5 : ℝ))) := hnorm
      _ = ENNReal.ofReal (rate β) := by
        rw [← ENNReal.ofReal_mul (le_of_lt hcost)]
        congr 1
        dsimp [rate, cost]
        ring
  constructor
  · exact hnorm'.trans (ENNReal.ofReal_le_ofReal hrateTree)
  · have hnormFlow := coefficientRgTorusFirstStepBulkEndpointNormBound
      O a ha p εcrit s κ η hs₁ hη hmargin hreserveCrit
    have hnormFlow' : conditionalRGInfraredEndpointNorm εcrit s κ
        (coefficientRgTorusFirstStepOrderedBulkKernel
          (fun S => O.bulkKernel S 0) p) ≤ ENNReal.ofReal (rate β) := by
      calc
        _ ≤ ENNReal.ofReal cost * ENNReal.ofReal
            (P.kernelConstant ^ 2 *
              Real.exp (-P.decayConstant * Real.rpow β (2 / 5 : ℝ))) := hnormFlow
        _ = ENNReal.ofReal (rate β) := by
          rw [← ENNReal.ofReal_mul (le_of_lt hcost)]
          congr 1
          dsimp [rate, cost]
          ring
    exact hnormFlow'.trans (ENNReal.ofReal_le_ofReal hrateFlow')

/-- The first-integration output carrier records the source objects rather
than a user-selected polynomial: in particular `interactionInsertion` is
the actual exponent perturbation and the Gaussian matrix is the actual
labelled-orbit kernel. -/
@[expose] def coefficientRgTorusFirstStepActualKernel
    {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    {T : RGTorusShape} {hT : T ∈ F.tori}
    {w : LiquidHoneycombWeights} {c : {x : ℝ // 0 < x}}
    {P : CoefficientRgTorusFirstStepParameters w}
    {y : Fin 3 → ℂ} {hy : y 0 = 1}
    {hy₁ : ‖y 1‖ = 1} {hy₂ : ‖y 2‖ = 1}
    (O : CoefficientRgTorusFirstStepOutput F β hβ ξ hξ T hT w c P y hy hy₁ hy₂) :=
  O.quadraticKernel

/-- The source statement `thm:torus-first-step` in its theorem-level
quantifier order. The fixed-root, local-gauge convergence is part of the
family carrier, as are the common bulk kernels and the retained zero modes.
The admissible family is temperature indexed: the constants
`P` and the threshold `β₀` are uniform, the torus threshold `n₀(β)` and all
finite-torus objects at `β` come from the slice `F.slice β`.
Theorem 5.15 [`thm:torus-first-step`]. -/
def TorusFirstStepStatement [LinearOrder FieldOccurrence] : Prop :=
  ∀ {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (w : LiquidHoneycombWeights) (c : {x : ℝ // 0 < x}),
    ∃ P : CoefficientRgTorusFirstStepParameters w,
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ (F.slice β).betaRange) →
      ∃ n₀ : ℕ,
      ∀ ξ : Ξ, (hξ : ξ ∈ F.parameterRange) →
      Nonempty (CoefficientRgTorusFirstStepFamilyOutput
        (F.slice β) β hβ ξ (coefficientRgMemSliceParameterRange F hξ β) w c P n₀)

/-- The scalar first-step rate can be made smaller than the endpoint and
fixed-flow thresholds in the source order: choose the degree parameters
first, then increase β. -/
theorem coefficientRgFirstStepRate_eventually_small
    {w : LiquidHoneycombWeights} (P : CoefficientRgTorusFirstStepParameters w)
    (εtree : ConditionalRGDegreeParameter) {εcrit : ℝ} (hεcrit : 0 < εcrit) :
    ∀ᶠ β : ℝ in Filter.atTop,
      0 ≤ P.kernelConstant * Real.exp (-P.decayConstant * Real.rpow β (2 / 5 : ℝ)) ∧
      P.kernelConstant * Real.exp (-P.decayConstant * Real.rpow β (2 / 5 : ℝ)) ≤
        εtree.val ∧
      P.kernelConstant * Real.exp (-P.decayConstant * Real.rpow β (2 / 5 : ℝ)) ≤
        εcrit ^ 2 := by
  let rate := fun β : ℝ => P.kernelConstant *
    Real.exp (-P.decayConstant * Real.rpow β (2 / 5 : ℝ))
  have hlim : Filter.Tendsto rate Filter.atTop (nhds 0) := by
    simpa [rate] using firstBulkRate_tendsto_zero P.kernelConstant
      P.decayConstant P.decayConstant_pos
  have hsmall : ∀ᶠ β : ℝ in Filter.atTop,
      rate β < min εtree.val (εcrit ^ 2) :=
    (tendsto_order.1 hlim).2 (min εtree.val (εcrit ^ 2))
      (lt_min εtree.property.1 (sq_pos_of_pos hεcrit))
  filter_upwards [hsmall] with β hβ
  have hnonneg : 0 ≤ rate β := by
    dsimp [rate]
    exact mul_nonneg P.kernelConstant_pos.le (le_of_lt (Real.exp_pos _))
  exact ⟨hnonneg, (hβ.trans_le (min_le_left _ _)).le,
    (hβ.trans_le (min_le_right _ _)).le⟩

/-- The actual zero-source torus kernel norm tends to zero uniformly over
the torus, twist, and first-step outputs. The output bound has the extra
factor `P.kernelConstant` multiplying `deltaBeta`, and
`deltaBeta = P.kernelConstant * exp(-c β^(2/5))`; both factors are retained
when matching the endpoint and fixed-flow smallness thresholds (Theorem 5.15 [`thm:torus-first-step`]). This proves the numerical part of the discharge. -/
theorem coefficientRgTorusFirstStepOutput_smallKernel_eventually
    {w : LiquidHoneycombWeights} (P : CoefficientRgTorusFirstStepParameters w)
    (εtree : ConditionalRGDegreeParameter) {εcrit : ℝ} (hεcrit : 0 < εcrit) :
    ∀ᶠ β : ℝ in Filter.atTop,
      ∀ {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
        (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
        (T : RGTorusShape) (hT : T ∈ F.tori)
        (c : {x : ℝ // 0 < x}) (y : Fin 3 → ℂ) (hy : y 0 = 1)
        (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
        (O : CoefficientRgTorusFirstStepOutput F β hβ ξ hξ T hT w c P
          y hy hy₁ hy₂),
        coefficientRgTorusFirstStepKernelNorm T
          (fun S => coefficientRgTorusFirstStepKernelAt O.effectiveKernel
            (0 : RGTorusEdgeOrbit T →₀ ℂ) S)
          P.spatialExponent c ≤ ENNReal.ofReal εtree.val ∧
        coefficientRgTorusFirstStepKernelNorm T
          (fun S => coefficientRgTorusFirstStepKernelAt O.effectiveKernel
            (0 : RGTorusEdgeOrbit T →₀ ℂ) S)
          P.spatialExponent c ≤ ENNReal.ofReal (εcrit ^ 2) := by
  let rate := fun β : ℝ =>
    P.kernelConstant * (P.kernelConstant *
      Real.exp (-P.decayConstant * Real.rpow β (2 / 5 : ℝ)))
  have hlim : Filter.Tendsto rate Filter.atTop (nhds 0) := by
    simpa [rate, mul_assoc] using
      (firstBulkRate_tendsto_zero P.kernelConstant P.decayConstant
        P.decayConstant_pos).const_mul P.kernelConstant
  have hsmall : ∀ᶠ β : ℝ in Filter.atTop,
      rate β < min εtree.val (εcrit ^ 2) :=
    (tendsto_order.1 hlim).2 _
      (lt_min εtree.property.1 (sq_pos_of_pos hεcrit))
  filter_upwards [hsmall] with β hβ
  intro Ξ hΞ F hFβ ξ hξ T hT c y hy hy₁ hy₂ O
  have hrateTree : rate β ≤ εtree.val :=
    (hβ.trans_le (min_le_left _ _)).le
  have hrateFlow : rate β ≤ εcrit ^ 2 :=
    (hβ.trans_le (min_le_right _ _)).le
  have hnorm := coefficientRgTorusFirstStepOutput_zeroSourceKernelBound O
  have hnorm' : coefficientRgTorusFirstStepKernelNorm T
      (fun S => coefficientRgTorusFirstStepKernelAt O.effectiveKernel
        (0 : RGTorusEdgeOrbit T →₀ ℂ) S)
      P.spatialExponent c ≤ ENNReal.ofReal (rate β) := by
    simpa [rate, O.deltaBeta_eq, mul_assoc] using hnorm
  exact ⟨hnorm'.trans (ENNReal.ofReal_le_ofReal hrateTree),
    hnorm'.trans (ENNReal.ofReal_le_ofReal hrateFlow)⟩

/-- The numerical part of the first-integration discharge, with the exact
fixed-dispersion theorem available as the named history premise. The
conclusion retains that theorem unchanged; its causal histories, reference
normalizations, shells, and tree representations are the flow data used by
the history part of the discharge (Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). The coefficient norm
here is still the finite-torus norm and is not asserted to equal the ordered
bulk endpoint norm. -/
theorem firstIntegrationHypothesisDischarge_numericAndFixedFlow
    (base : AdaptedInfraredCutoffData) (κ : {x : ℝ // 0 < x})
    (hcritical : CriticalFlowFixedDispersionStatement base κ)
    {w : LiquidHoneycombWeights}
    (P : CoefficientRgTorusFirstStepParameters w)
    (εtree : ConditionalRGDegreeParameter) {εcrit : ℝ} (hεcrit : 0 < εcrit) :
    ∀ᶠ β : ℝ in Filter.atTop,
      CriticalFlowFixedDispersionStatement base κ ∧
      ∀ {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
        (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
        (T : RGTorusShape) (hT : T ∈ F.tori)
        (c : {x : ℝ // 0 < x}) (y : Fin 3 → ℂ) (hy : y 0 = 1)
        (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
        (O : CoefficientRgTorusFirstStepOutput F β hβ ξ hξ T hT w c P
          y hy hy₁ hy₂),
        coefficientRgTorusFirstStepKernelNorm T
          (fun S => coefficientRgTorusFirstStepKernelAt O.effectiveKernel
            (0 : RGTorusEdgeOrbit T →₀ ℂ) S)
          P.spatialExponent c ≤ ENNReal.ofReal εtree.val ∧
        coefficientRgTorusFirstStepKernelNorm T
          (fun S => coefficientRgTorusFirstStepKernelAt O.effectiveKernel
            (0 : RGTorusEdgeOrbit T →₀ ℂ) S)
          P.spatialExponent c ≤ ENNReal.ofReal (εcrit ^ 2) := by
  filter_upwards
    [coefficientRgTorusFirstStepOutput_smallKernel_eventually P εtree hεcrit]
    with β hsmall
  exact ⟨hcritical, hsmall⟩

/-! ### `coefficientRgTorusFirstStepBulkEndpointNorm_small_eventually`

Verbatim Lean statement:

```lean
theorem coefficientRgTorusFirstStepBulkEndpointNorm_small_eventually
    {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {w : LiquidHoneycombWeights}
    [LinearOrder FieldOccurrence]
    (c : {x : ℝ // 0 < x}) (P : CoefficientRgTorusFirstStepParameters w)
    (n₀ : ℕ)
    (a : {x : ℝ // 0 < x}) (ha : a.val < P.spatialExponent)
    (p : Fin 2 → ℝ × ℝ) (εtree : ConditionalRGDegreeParameter)
    (εcrit : ConditionalRGDegreeParameter)
    (s κ : {x : ℝ // 0 < x}) (η : ℝ)
    (hs₁ : s.val ≤ 1) (hη : 0 < η)
    (hmargin : 2 * κ.val * Real.sqrt s.val + η ≤ a.val)
    (hreserveTree : 4 / εtree.val ≤ c.val)
    (hreserveCrit : 4 / εcrit.val ≤ c.val) :
    ∀ᶠ β : ℝ in Filter.atTop,
      ∀ (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
        (O : CoefficientRgTorusFirstStepFamilyOutput F β hβ ξ hξ w c P n₀),
        conditionalRGInfraredEndpointNorm εtree s κ
          (coefficientRgTorusFirstStepOrderedBulkKernel
            (fun S => O.bulkKernel S 0) p) ≤ ENNReal.ofReal εtree.val ∧
        conditionalRGInfraredEndpointNorm εcrit s κ
          (coefficientRgTorusFirstStepOrderedBulkKernel
            (fun S => O.bulkKernel S 0) p) ≤ ENNReal.ofReal (εcrit.val ^ 2)
```

* The two degree parameters and endpoint conversion margins are fixed before
  the temperature threshold.
* `O.bulkKernel` is the fixed-root family identified with the signed slow
  expansion. Its anchored estimate converts to the ordered endpoint norm
  using `coefficientRgTorusFirstStepBulkEndpointNormBound`.
* The exponential first-step rate absorbs the fixed conversion cost and
  eventually lies below both child thresholds.

-/

/-! ### `coefficientRgTorusFirstStepBulkEndpointNormBound`

Verbatim Lean statement:

```lean
theorem coefficientRgTorusFirstStepBulkEndpointNormBound
    {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    {w : LiquidHoneycombWeights} {c : {x : ℝ // 0 < x}}
    {P : CoefficientRgTorusFirstStepParameters w} {n₀ : ℕ}
    [LinearOrder FieldOccurrence]
    (O : CoefficientRgTorusFirstStepFamilyOutput F β hβ ξ hξ w c P n₀)
    (a : {x : ℝ // 0 < x}) (ha : a.val < P.spatialExponent)
    (p : Fin 2 → ℝ × ℝ) (ε : ConditionalRGDegreeParameter)
    (s κ : {x : ℝ // 0 < x}) (η : ℝ)
    (hs₁ : s.val ≤ 1) (hη : 0 < η)
    (hmargin : 2 * κ.val * Real.sqrt s.val + η ≤ a.val)
    (hreserve : 4 / ε.val ≤ c.val) :
    conditionalRGInfraredEndpointNorm ε s κ
      (coefficientRgTorusFirstStepOrderedBulkKernel
        (fun S => O.bulkKernel S 0) p) ≤
      ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) *
        (s.val ^ 2)⁻¹) *
        ENNReal.ofReal (P.kernelConstant ^ 2 *
          Real.exp (-P.decayConstant * Real.rpow β (2 / 5 : ℝ)))
```

* The first-step output's anchored zero-source estimate is the `bulkKernelBound`
  field at any `a < P.spatialExponent`.
* `initialEndpoint_norm_le` applies the signed Fermi-phase lift and converts
  the anchored kernel norm to `conditionalRGInfraredEndpointNorm` under the
  displayed margin and reserve conditions.

-/

/-! ### `firstIntegrationHypothesisDischarge_numericAndFixedFlow`

Verbatim Lean statement:

```lean
theorem firstIntegrationHypothesisDischarge_numericAndFixedFlow
 (base: AdaptedInfraredCutoffData) (κ : {x: ℝ // 0 < x})
 (hcritical: CriticalFlowFixedDispersionStatement base κ)
 {w: LiquidHoneycombWeights}
 (P: CoefficientRgTorusFirstStepParameters w)
 (εtree: ConditionalRGDegreeParameter) {εcrit: ℝ} (hεcrit: 0 < εcrit):
 ∀ᶠ β : ℝ in Filter.atTop,
 CriticalFlowFixedDispersionStatement base κ ∧
 ∀ {Ξ : Type} [TopologicalSpace Ξ] (F: RGAdmissible Ξ)
 (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
 (T: RGTorusShape) (hT: T ∈ F.tori)
 (c: {x: ℝ // 0 < x}) (y: Fin 3 → ℂ) (hy: y 0 = 1)
 (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
 (O: CoefficientRgTorusFirstStepOutput F β hβ ξ hξ T hT w c P
 y hy hy₁ hy₂),
 coefficientRgTorusFirstStepKernelNorm T
 (fun S => coefficientRgTorusFirstStepKernelAt O.effectiveKernel
 (0 : RGTorusEdgeOrbit T →₀ ℂ) S)
 P.spatialExponent c ≤ ENNReal.ofReal εtree.val ∧
 coefficientRgTorusFirstStepKernelNorm T
 (fun S => coefficientRgTorusFirstStepKernelAt O.effectiveKernel
 (0 : RGTorusEdgeOrbit T →₀ ℂ) S)
 P.spatialExponent c ≤ ENNReal.ofReal (εcrit ^ 2)
```

* `hcritical` is the exact fixed-dispersion Prop, named as the flow
 premise rather than replaced by a weaker local summary (Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]).
* The eventual finite-torus threshold bounds follow from
 `coefficientRgTorusFirstStepOutput_smallKernel_eventually` (Theorem 5.15 [`thm:torus-first-step`]).
* The result retains the fixed-flow output and proves the numerical torus
 smallness. It does not identify the finite torus norm with the ordered
 bulk endpoint norm required at Theorem 5.17 [`thm:conditional-renormalized-trees`]; that bridge is recorded above.
-/

/-!
## First-integration theorem interfaces

### `TorusFirstStepStatement`

Verbatim Lean statement:

```lean
def TorusFirstStepStatement [LinearOrder FieldOccurrence]: Prop :=
 ∀ {Ξ : Type} [TopologicalSpace Ξ] (F: TemperatureIndexedFamily Ξ)
 (w: LiquidHoneycombWeights) (c: {x: ℝ // 0 < x}),
 ∃ P: CoefficientRgTorusFirstStepParameters w,
 ∃ β₀ : ℝ, 0 < β₀ ∧
 ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ (F.slice β).betaRange) →
 ∃ n₀ : ℕ,
 ∀ ξ : Ξ, (hξ : ξ ∈ F.parameterRange) →
 Nonempty (CoefficientRgTorusFirstStepFamilyOutput
 (F.slice β) β hβ ξ (coefficientRgMemSliceParameterRange F hξ β) w c P n₀)
```

* Fixed positive normalized liquid weights and field-degree weight: the first
 two inputs; positivity and `max=1` are fields of `LiquidHoneycombWeights`.
* Cutoff, spatial/source radii, and exponential constants: `P`, chosen before
 beta, torus scale, and twist.
* Large temperature and minimum torus scale: `β₀` and `n₀`; `n₀` precedes
 the coefficient parameter, torus, and twist. `F` is a
 `TemperatureIndexedFamily`; `P` and `β₀` are uniform, `n₀ = n₀(β)`, and the
 family output at `β` is the one of the slice `F.slice β`.
* Twists: the family output chooses its torus output for each normalized
 unit-modulus twist.
* Effective kernels, scalar jets, zero/source bounds, actual Gaussian kernel,
 insertion, and zero-mode retention: fields of
 `CoefficientRgTorusFirstStepOutput`.
* Theorem 5.15 [`thm:torus-first-step`]: the actual normalized slow-field output, its signed source
 expansion, and the scalar, rooted and source-marked bounds on the actual
 kernels `terms`: `CoefficientRgTorusFirstStepSlowBoundsAt` inside
 `physicalOutput` (verbatim the first conjunct of the 
 `TorusFirstStepPhysicalOutputClausesAt`), on `P.cutoff`.
* Theorem 5.15 [`thm:torus-first-step`], fixed-root convergence: `CoefficientRgTorusFirstStepRootedLimit` inside
 `physicalOutput`. The actual kernels `terms` are compared with the signed
 bulk kernel `coefficientRgFirstStepSignedBulkAt` through a root-dependent
 section `sec` (root pinned at the origin, every planar point eventually
 fixed), so that no period image is counted twice; in the local gauge
 removing the twist with the output-colour convention (vertex phase =
 colour sign × `torusFirstStepLocalGauge`, bulk occurrence of the opposite
 colour); in every smaller spatial exponent `a' < a`; on every smaller
 source polydisc `ρ < R` for the fixed finite source set `J`; uniformly in
 the normalized unit twists. The former `localGaugeLimit` field (pullback
 through the whole quotient map; infinite rooted error by the 
 `torusFirstStep_localKernel_rootedError_eq_top_of_nonzero_pair`) and the 
 `TorusFirstStepFixedRootOutputClauses` (raw colour convention, see the 
 `torusFirstStep_actualCommonPiece_rawGauge_separated`) are no longer used.
* Bulk zero-source anchored estimate, at every smaller positive spatial
 exponent: `bulkKernelBound`; this is the bulk estimate needed for the
 ordered endpoint-norm conversion.
* Theorem 5.13 [`thm:bulk-first-step`]: `coefficientRgTorusFirstStepSignedBulkExpansion`
 identifies the common bulk family with the actual signed bulk expansion
 ON THE OPEN SOURCE POLYDISC of radius `P.sourceRadius` only; the coefficient evaluator uses only `A^m`, the coefficient
 already containing `1/m!`. Two clauses — (i) `m = 0`: `bulkKernel S 0` is the actual zero-source signed kernel
 `initialEndpoint_bulkSignedKernel` (twist one) for every support; (ii)
 `m ≠ 0`: on the polydisc the monomials sum to the TERMWISE source part
 `coefficientRgFirstStepSignedSourcePartAt` (each input tuple at `A` minus the
 same tuple at zero source). The former single clause compared all `m` with the
 full kernel at `A`; at `S = ∅` that kernel is a `tsum` over every translate of
 each source-free vacuum cluster (not summable, Lean default `0`), which forced
 `bulkKernel ∅ m = 0` and lost the source constant `S_UV` (the proof of Theorem 5.13 [`thm:bulk-first-step`]:
 "including terms with no remaining fermion field"; §5.5.1 [`sec:bulk-sources`]). The termwise
 source part runs over the clusters meeting the sources only. At `S = ∅`,
 `m = 0` the source's coefficient is the volume constant `C_Ω(0)` (no
 infinite-volume value, absent from eq. (5.10) [`eq:source-marked-norm`] since
 `𝒮(∅, 0) = ∅`); clause (i) pins the Lean value to the defined
 `initialEndpoint_bulkSignedKernel ∅`, the object the quasiparticle packaging
 is built from; no consumer reads source content from it.
* Source: Theorem 5.15 [`thm:torus-first-step`]. owns the torus component
 interfaces and must prove this carrier-level Prop.

### `coefficientRgFirstStepRate_eventually_small`

Verbatim Lean statement:

```lean
theorem coefficientRgFirstStepRate_eventually_small
 {w: LiquidHoneycombWeights} (P: CoefficientRgTorusFirstStepParameters w)
 (εtree: ConditionalRGDegreeParameter) {εcrit: ℝ} (hεcrit: 0 < εcrit):
 ∀ᶠ β : ℝ in Filter.atTop,
 0 ≤ P.kernelConstant * Real.exp (-P.decayConstant * Real.rpow β (2 / 5 : ℝ)) ∧
 P.kernelConstant * Real.exp (-P.decayConstant * Real.rpow β (2 / 5 : ℝ)) ≤
 εtree.val ∧
 P.kernelConstant * Real.exp (-P.decayConstant * Real.rpow β (2 / 5 : ℝ)) ≤
 εcrit ^ 2
```

* Fix the two positive degree thresholds first; the exponential first-step
 rate eventually lies below both, by `firstBulkRate_tendsto_zero`.
* This is the scalar `deltaBeta` rate; the output's actual zero-source
 kernel norm has one additional factor of `P.kernelConstant`.

### `coefficientRgTorusFirstStepOutput_smallKernel_eventually`

Verbatim Lean statement:

```lean
theorem coefficientRgTorusFirstStepOutput_smallKernel_eventually
 {w: LiquidHoneycombWeights} (P: CoefficientRgTorusFirstStepParameters w)
 (εtree: ConditionalRGDegreeParameter) {εcrit: ℝ} (hεcrit: 0 < εcrit):
 ∀ᶠ β : ℝ in Filter.atTop,
 ∀ {Ξ : Type} [TopologicalSpace Ξ] (F: RGAdmissible Ξ)
 (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
 (T: RGTorusShape) (hT: T ∈ F.tori)
 (c: {x: ℝ // 0 < x}) (y: Fin 3 → ℂ) (hy: y 0 = 1)
 (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
 (O: CoefficientRgTorusFirstStepOutput F β hβ ξ hξ T hT w c P
 y hy hy₁ hy₂),
 coefficientRgTorusFirstStepKernelNorm T
 (fun S => coefficientRgTorusFirstStepKernelAt O.effectiveKernel
 (0 : RGTorusEdgeOrbit T →₀ ℂ) S)
 P.spatialExponent c ≤ ENNReal.ofReal εtree.val ∧
 coefficientRgTorusFirstStepKernelNorm T
 (fun S => coefficientRgTorusFirstStepKernelAt O.effectiveKernel
 (0 : RGTorusEdgeOrbit T →₀ ℂ) S)
 P.spatialExponent c ≤ ENNReal.ofReal (εcrit ^ 2)
```

* Source torus kernel bound: `coefficientRgTorusFirstStepOutput_zeroSourceKernelBound`.
* Thresholds: the exponential rate tends to zero after `P` and both child
 thresholds are fixed, with the output's two factors of
 `P.kernelConstant` retained.
* This proves the finite-torus numerical smallness clauses only. It does not
 identify the limit kernel with the ordered infinite-volume endpoint or
 provide the prescribed history and normalized-shell bounds.

-/

/-!
## Fixed-root convergence and the polydisc

#### Verbatim: `CoefficientRgTorusFirstStepRootedLimit`

```lean
@[expose] noncomputable def CoefficientRgTorusFirstStepRootedLimit
 [LinearOrder FieldOccurrence] {J: Type} (T: ℕ → RGTorusShape) (a c R: ℝ)
 (sec: ∀ N, (HexCoord ⧸ rgPeriodLattice (T N).basis) → HexCoord)
 (bulk: (J → ℂ) → Finset FieldOccurrence → ℂ)
 (terms: ∀ N, (Fin 3 → ℂ) → (J → ℂ) → ℕ →
 Algebra (torusFirstStepSiteCount (T N))): Prop :=
 (∀ N q, (QuotientAddGroup.mk (sec N q): HexCoord ⧸ rgPeriodLattice (T N).basis) = q) ∧
 (∀ N, sec N 0 = 0) ∧
 (∀ v: HexCoord, ∀ᶠ N in Filter.atTop,
 sec N (QuotientAddGroup.mk v: HexCoord ⧸ rgPeriodLattice (T N).basis) = v) ∧
 ∀ a' ρ : ℝ, 0 < a' → a' < a → 0 ≤ ρ → ρ < R →
 Filter.Tendsto (fun N =>
 ⨆ (y: {y: Fin 3 → ℂ // y 0 = 1 ∧ ‖y 1‖ = 1 ∧ ‖y 2‖ = 1})
 (A: {A: J → ℂ // ∀ e, ‖A e‖ ≤ ρ}),
 ∑' (n: ℕ) (colour: Fin (n + 2) → Bool)
 (q: Fin (n + 1) → HexCoord ⧸ rgPeriodLattice (T N).basis),
 let x: Fin (n + 1) → HexCoord := fun i => sec N (q i)
 let occ: Fin (n + 2) → FieldOccurrence := fun i =>
 coefficientRgFirstStepOutputOccurrence
 (Fin.cons (α := fun _ => HexCoord) 0 x i, colour i)
 ENNReal.ofReal ((((n + 1).factorial: ℕ): ℝ)⁻¹ *
 ‖coefficientRgFirstStepRootedGaugedCoefficient (T N) y.val
 (terms N y.val A.val) n colour x -
 initialEndpoint_orderedSupport (bulk A.val) occ‖ *
 c ^ (n + 2) * Real.exp (a' * anchoredTreeLength (Finset.univ.image occ))))
 Filter.atTop (nhds 0)
```

#### Verbatim: `coefficientRgFirstStepRootedGaugedCoefficient`

```lean
@[expose] noncomputable def coefficientRgFirstStepRootedGaugedCoefficient
 (T: RGTorusShape) (y: Fin 3 → ℂ)
 (terms: ℕ → Algebra (torusFirstStepSiteCount T)) (n: ℕ)
 (colour: Fin (n + 2) → Bool) (x: Fin (n + 1) → HexCoord): ℂ :=
 let lift: Fin (n + 2) → HexCoord := Fin.cons (α := fun _ => HexCoord) 0 x
 let v := fun i => torusFirstStepImageSiteIndex T
 (QuotientAddGroup.mk (lift i): HexCoord ⧸ rgPeriodLattice T.basis) (colour i)
 let U := Finset.univ.image v
 let B := monomialBasis (torusFirstStepSiteCount T)
 let sign := B.coord U (ExteriorAlgebra.ιMulti ℂ (n + 2)
 (fun i => Pi.single (v i) 1))
 (∏ i, coefficientRgFirstStepVertexPhase y (lift i, colour i)) * sign *
 ∑' r, B.coord U (terms r)
```

#### Verbatim: `CoefficientRgTorusFirstStepSlowBoundsAt`

```lean
@[expose] noncomputable def CoefficientRgTorusFirstStepSlowBoundsAt
 {Ξ : Type} [TopologicalSpace Ξ] {F: RGAdmissible Ξ}
 (β : ℝ) (ξ : Ξ)
 (T: ℕ → RGTorusShape) (hT: ∀ N, T N ∈ F.tori)
 (D: TorusFirstStepCutoff) (a c R C δ : ℝ) (J: Finset FirstSourceEdge)
 (terms: ∀ N, (Fin 3 → ℂ) → (J → ℂ) → ℕ →
 Algebra (torusFirstStepSiteCount (T N))): Prop :=
 ∀ N y, y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
 ∃ K: Finset (Fin (2 * torusFirstStepSiteCount (T N))) → (J →₀ ℕ) → ℂ,
 ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ R → ∀ A: J → ℂ, (∀ e, ‖A e‖ ≤ ρ) →
 ∃ scalar V, TorusFirstStepSlowOutputClauses F β ξ (hT N) D.cutoff y
 (torusFirstStepProjectSources (T N) J A) (terms N y A) scalar V ∧
 ‖scalar‖ ≤ C * δ * torusFirstStepSiteCount (T N) + C * ρ * J.card ∧
 (∀ root, torusFirstStepRootedKernelNorm (T N) a c (terms N y A) root ≤
 ENNReal.ofReal (C * (δ + ρ))) ∧
 (∀ U, HasSum (fun m: J →₀ ℕ => K U m * ∏ e ∈ m.support, A e ^ m e)
 (∑' r, (monomialBasis _).coord U (terms N y A r))) ∧
 (∀ root, torusFirstStepMarkedSourceNorm (T N) J a c ρ K root ≤
 ENNReal.ofReal (C * (δ + ρ)))
```

* Source: Theorem 5.15 [`thm:torus-first-step`] ("For fixed β, in a local
 gauge removing the twist, these kernels converge at each fixed root to the
 bulk kernels of `thm:bulk-first-step`, uniformly in the twists. Convergence
 holds in every smaller positive spatial norm and, for a fixed finite source
 set, on every smaller source polydisc.").
* Binders: the torus sequence `T` (cofinal, from the family output), the
 spatial exponent `a`, field-degree weight `c`, source radius `R` (all fixed
 by `P` before `β`); the section `sec`; the bulk kernel at each source
 assignment; the actual slow-output series `terms`.
* Quantifier order: `∀ a' < a, ∀ ρ < R`, then the limit `N → ∞` of the
 supremum over normalized unit twists `y` and assignments `‖A‖∞ ≤ ρ`
 ("uniformly in the twists", "on every smaller source polydisc").
* Section: `sec N` is a section of the quotient map (`mk (sec N q) = q`),
 pins the root (`sec N 0 = 0`), and eventually fixes every planar point.
 Rows are evaluated at the lifted positions only, so a torus coefficient is
 compared once (cf. `torusFirstStep_localKernel_rootedError_eq_top_of_nonzero_pair`).
* Gauge and colour convention: vertex phase = `coefficientRgFirstStepColourSign`
 × `torusFirstStepLocalGauge` on the torus side, and the bulk kernel at the
 opposite-colour occurrence `coefficientRgFirstStepOutputOccurrence`; both
 are definitionally the `torusFirstStepImageVertexPhase` and
 `torusFirstStepImageOutputOccurrence` (the image contract, root pinned at
 0). The raw convention (no colour sign, same-colour
 occurrence) is separated from the planar coefficient by the 
 `torusFirstStep_actualCommonPiece_rawGauge_separated`.
* "At each fixed root": the root is pinned at the origin with either colour;
 since the finite source set `J` is arbitrary and the coefficients commute
 with translations (`it:rg-positive`, Definition 4.3 [`def:rg-admissible`]), this covers every root.
* Norm: ordered rows weighted by `1/(n+1)!`, i.e. The anchored norm over
 occurrence sets containing the root, with weight `c^{|S|} e^{a' ℓ(S)}`.
* `CoefficientRgTorusFirstStepSlowBoundsAt` is verbatim the first conjunct of
 the `TorusFirstStepPhysicalOutputClausesAt` (Theorem 5.15 [`thm:torus-first-step`]); the second
 conjunct `TorusFirstStepFixedRootOutputClauses` is not used.
* Polydisc (NOTE 14:10): `coefficientRgTorusFirstStepSignedBulkExpansion`
 now asserts the signed expansion only for `‖A e‖ < sourceRadius`
 (Theorem 5.13 [`thm:bulk-first-step`]: analytic on the open source polydisc).
-/

end TiltedIsing.Impl.RG
end

/-!
## Nonempty supports in clause (i)

* `coefficientRgTorusFirstStepSignedBulkExpansion` clause (i) is restricted to
  nonempty supports (`∀ S, S.Nonempty → bulkKernel S 0 = …`): at `S = ∅` the
  zero-source kernel is a non-summable vacuum series. Consumers adapted: the
  interaction constructor now identifies `W.kernel n` for `n > 0` only
  (`coefficientRgTorusFirstStepOrderedBulkKernel_congr_pos`; the anchored norm
  sees only nonempty supports), and the first-step tie uses the same congruence
  (the zero jet uses `n ≥ 2`).
* Clause (ii) asserts, for every `A` in the open polydisc and every support `S`, the
  summability of the termwise tuple series (`i ↦ coefficient at A − coefficient
  at 0`) before its `HasSum` in the monomials. The only consumer (`…_bulkKernel_identification_of_cofinal` and the
  adapters) reads clause (i) only.
-/
