-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingFirstIntegrationUniform
public import TiltedIsing.Impl.Transfer.LastModeSourceFormula
public import TiltedIsing.Impl.Transfer.DeletedDeterminantNormalization
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledFirstStep
import TiltedIsing.Impl.Transfer.WitnessMovingMatchedChart
import TiltedIsing.Impl.RG.TorusFirstStepImageActualTorusRow
import Mathlib.Tactic

/-! # Physical witness coefficient on the canonical member's coordinates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers Filter
open scoped FirstSourceGaussianBanach

/-- The signed logarithm and marked norm at a prescribed exponent.
The exponent can be supplied with the same scaled lower bound used
when selecting the compatible infrared calculus (§5.6 [`sec:interacting-witnesses`]). -/
@[expose] def WitnessMovingFirstIntegrationCompactBoundAt
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds F)
    (K : Set NormalizedLiquidWeight) (family : K → DressedDispersionSourceFastFamily)
    (cut : K → TorusFirstStepCutoff) (a c : ℝ) : Prop :=
  ∃ A rate : ℝ, 0 < A ∧ 0 < rate ∧
    ∀ᶠ β : ℝ in atTop, ∀ hb : β ∈ F.betaRange, ∃ N : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ F.parameterRange) (T : RGTorusShape) (hT : T ∈ F.tori), N ≤ T.scale →
      ∀ (w : K) (z : DressedSourceParameter (family w).s₀.val (family w).bStar)
        (y : Fin 3 → ℂ), IsUnitTwist y →
      ∀ (d : ℕ) (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
        (∀ U, Summable (fun j => ‖(monomialBasis d).coord U
          (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
            (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T (family w) z y))
            (witnessSpatialInteraction F β ξ hT (cut w) y c out)) j)‖)) ∧
        ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s),
          singleInsertionNorm out a c x
            (witnessMovingUnitSpatialKernel F marked β hb ξ hξ T hT x s hs
              (family w) z (cut w) y c out) ≤ A * Real.exp (-rate * max (s : ℝ) (F.fatSize β))

/-- Retain the radius chosen by the compact first step when projecting
its signed logarithm and marked insertion estimate. -/
theorem WitnessMovingFirstIntegrationCompactBound.exists_atRadius
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {marked : RGMarkedEnvelopeBounds F}
    {K : Set NormalizedLiquidWeight} {family : K → DressedDispersionSourceFastFamily}
    {cut : K → TorusFirstStepCutoff} {c : ℝ}
    (hFirst : WitnessMovingFirstIntegrationCompactBound F marked K family cut c) :
    ∃ a > 0, WitnessMovingFirstIntegrationCompactBoundAt F marked K family cut a c := by
  obtain ⟨a, A, rate, ha, hA, hr, hFirst⟩ := hFirst
  refine ⟨a, ha, A, rate, hA, hr, hFirst.mono fun β hβ hb => ?_⟩
  obtain ⟨N, hN⟩ := hβ hb
  refine ⟨N, fun ξ hξ T hT hsize w z y hy d out => ?_⟩
  obtain ⟨_, hLog, _, hNorm⟩ := hN ξ hξ T hT hsize w z y hy d out
  exact ⟨hLog, hNorm⟩

set_option backward.isDefEq.respectTransparency false in
/-- Proposition 5.46 [`prop:witness-first-integration`]; the proof of Theorem 5.48 [`thm:interacting-witness-tail`]. Apply the compact first-step
estimate at the very coordinates supplied to the sampled stop. The
anchor and witness size are chosen after the compact constants and
the common temperature and size cutoffs. The anchored exponent is the one supplied by the first-step estimate.
The normalization uses this dispersion and the supplied bulk scalar. -/
theorem witnessMovingPhysicalCoefficient_le_of_compactBoundAt_and_sampledStop
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds F)
    (K : Set NormalizedLiquidWeight) (family : K → DressedDispersionSourceFastFamily)
    (cut : K → TorusFirstStepCutoff) (c : ℝ) (hc : 0 < c)
    (a : ℝ) (hFirst : WitnessMovingFirstIntegrationCompactBoundAt F marked K family cut a c) :
    ∃ A rate : ℝ, 0 < A ∧ 0 < rate ∧
    ∀ (Cstop : ℝ), 0 < Cstop →
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange, ∃ N : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ F.parameterRange) (T : RGTorusShape) (hT : T ∈ F.tori), N ≤ T.scale →
    ∀ (w : K) (z : DressedSourceParameter (family w).s₀.val (family w).bStar)
      (y : Fin 3 → ℂ) (_hy : IsUnitTwist y) (S : LastModeMovingCoordinates T y),
    let P := sourceFastSetup S.family S.member
    P = sourceFastSetup (family w) z →
    P.mu = kasteleynSymbol (cut w).cutoff.weights →
    (∀ k, physicalDispersionCutoff P k ≠ 0 →
      firstStepFamilyPeriodicExternal (cut w).cutoff.weights (cut w).profile.toFun
        (2 * (cut w).cutoff.d.val) k = 1) →
    ∀ Δ : ℂ,
      let Dk := rgDressedFourierDispersion P
      let M := rgDeletedDeterminantNormalization T Dk Δ
      (∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (q : ℝ)
        (Q : WitnessMovingRetainedAlgebra T y S.family S.member),
        HasBalancedMovingInsertionRepresentative (cut w) y S.family S.member a c x Q q →
        ‖witnessMovingUnnormalizedInsertion F β ξ T hT (cut w).cutoff.weights y S.family S.member Q‖ ≤
          Cstop * q * M) →
      ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s),
        ‖witnessInsertionBerezin F marked β hβ ξ hξ T hT x s hs (cut w).cutoff.weights y‖ ≤
          (Cstop * A) * Real.exp (-rate * max (s : ℝ) (F.fatSize β)) * M := by
  obtain ⟨A, rate, hA, hr, hFirst⟩ := hFirst
  refine ⟨A, rate, hA, hr, fun Cstop _ => hFirst.mono fun β hβ hb => ?_⟩
  obtain ⟨N, hN⟩ := hβ hb
  refine ⟨N, ?_⟩
  intro ξ hξ T hT hsize w z y hy S P hSetup hμ hPlateau Δ Dk M hStop x s hs
  let out := torusFirstStepImageSiteEquiv T
  obtain ⟨hsum, hNorm⟩ := hN ξ hξ T hT hsize w z y hy _ out
  have hCov := witnessMovingPhysicalSiteCovariance_eq_of_setup T S.family (family w) S.member z y hSetup
  have hMarked := witnessMovingUnitSpatialKernel_eq_of_setup F marked β hb ξ hξ T hT x s hs
    S.family (family w) S.member z (cut w) y c out hSetup
  let q := A * Real.exp (-rate * max (s : ℝ) (F.fatSize β))
  have hNorm' : singleInsertionNorm out a c x
      (witnessMovingUnitSpatialKernel F marked β hb ξ hξ T hT x s hs
        S.family S.member (cut w) y c out) ≤ q := by
    rw [hMarked]
    exact hNorm x s hs
  obtain ⟨hQ, hBerezin⟩ := witnessMovingSeed_eq_physicalInsertion_of_anchoredBound
    F marked β hb ξ hξ T hT x s hs S.family S.member (cut w) y hy out a c q hc hμ hPlateau
    (by rw [hCov]; exact hsum) hNorm'
  rw [← hBerezin]
  exact (hStop x q _ hQ).trans_eq (by dsimp only [q]; rw [mul_assoc Cstop A])

set_option backward.isDefEq.respectTransparency false in
/-- Proposition 5.46 [`prop:witness-first-integration`]; the proof of Theorem 5.48 [`thm:interacting-witness-tail`]. Apply the compact first-step
estimate at the very coordinates supplied to the sampled stop. The
anchor and witness size are chosen after the compact constants and
the common temperature and size cutoffs. The anchored exponent is chosen
before the stopping estimate, so it can set the spatial reserve.
The normalization in the
conclusion is that of this dispersion and the supplied bulk scalar. -/
theorem witnessMovingPhysicalCoefficient_le_of_compactBound_and_sampledStop
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds F)
    (K : Set NormalizedLiquidWeight) (family : K → DressedDispersionSourceFastFamily)
    (cut : K → TorusFirstStepCutoff) (c : ℝ) (hc : 0 < c)
    (hFirst : WitnessMovingFirstIntegrationCompactBound F marked K family cut c) :
    ∃ a A rate : ℝ, 0 < a ∧ 0 < A ∧ 0 < rate ∧
    ∀ (Cstop : ℝ), 0 < Cstop →
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange, ∃ N : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ F.parameterRange) (T : RGTorusShape) (hT : T ∈ F.tori), N ≤ T.scale →
    ∀ (w : K) (z : DressedSourceParameter (family w).s₀.val (family w).bStar)
      (y : Fin 3 → ℂ) (_hy : IsUnitTwist y) (S : LastModeMovingCoordinates T y),
    let P := sourceFastSetup S.family S.member
    P = sourceFastSetup (family w) z →
    P.mu = kasteleynSymbol (cut w).cutoff.weights →
    (∀ k, physicalDispersionCutoff P k ≠ 0 →
      firstStepFamilyPeriodicExternal (cut w).cutoff.weights (cut w).profile.toFun
        (2 * (cut w).cutoff.d.val) k = 1) →
    ∀ Δ : ℂ,
      let Dk := rgDressedFourierDispersion P
      let M := rgDeletedDeterminantNormalization T Dk Δ
      (∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (q : ℝ)
        (Q : WitnessMovingRetainedAlgebra T y S.family S.member),
        HasBalancedMovingInsertionRepresentative (cut w) y S.family S.member a c x Q q →
        ‖witnessMovingUnnormalizedInsertion F β ξ T hT (cut w).cutoff.weights y S.family S.member Q‖ ≤
          Cstop * q * M) →
      ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s),
        ‖witnessInsertionBerezin F marked β hβ ξ hξ T hT x s hs (cut w).cutoff.weights y‖ ≤
          (Cstop * A) * Real.exp (-rate * max (s : ℝ) (F.fatSize β)) * M := by
  obtain ⟨a, ha, hFirst⟩ := hFirst.exists_atRadius
  obtain ⟨A, rate, hA, hr, hCoefficient⟩ :=
    witnessMovingPhysicalCoefficient_le_of_compactBoundAt_and_sampledStop F marked K family cut
      c hc a hFirst
  exact ⟨a, A, rate, ha, hA, hr, hCoefficient⟩

end TiltedIsing.Impl.Transfer
