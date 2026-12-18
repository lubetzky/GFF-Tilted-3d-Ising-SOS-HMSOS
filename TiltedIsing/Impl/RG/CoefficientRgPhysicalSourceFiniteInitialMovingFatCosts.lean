-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingFatColumn
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingFatGram

/-! # Interior fat-column costs on the moving grid

The actual patch column has a Gram factor of norm at most one for
fast contractions and a weighted external cost of order the cutoff
scale (Step 1 of the proof of Proposition 5.12 [`st:first-external`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped InnerProductSpace

/-- With the displacement measured from the adjusted white coordinate,
the original fat external column has the small weighted row mass. -/
theorem torusFirstTrees_movingFatInteriorExternal_mass_le_of_profile
    {T : RGTorusShape} {n t : ℕ} (S : RGTorusPatchSupport T n t)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (j : Fin n) (hj : S.patch j ≠ none)
    (hinterior : ∀ d, ∃ i, S.patch i = S.patch j ∧
      S.black i = torusFirstTreesIncomingBlack (S.white j) d)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (hsmall : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier q k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2 * C.scale) k) :
    let Γ := torusFirstStepModePeriodLattice T
    let M := torusFirstStepModeQuotientEquiv T
    let base := QuotientAddGroup.mk' Γ (torusFirstStepModeCoordinates (honeycombOffset 2))
    let A := torusEntropyPatches_actualBerezinPatchKernel T K.weights y
    firstStepTorusWeightedNorm Γ C.externalExponent (fun x =>
      ∑ i, rgTorusPatchMatrix S A i j *
        (torusFirstStepModeGauge y * torusFirstStepMovingPeriodicRow T y (K.externalMultiplier q)
          (x + M (S.white j).val.1 - base - M (S.black i).val.1))) ≤
      C.externalMass * C.scale := by
  intro Γ M base A
  have h : (fun x : HexCoord ⧸ Γ =>
      ∑ i, rgTorusPatchMatrix S A i j *
        (torusFirstStepModeGauge y * torusFirstStepMovingPeriodicRow T y (K.externalMultiplier q)
          (x + M (S.white j).val.1 - base - M (S.black i).val.1))) =
      torusFirstStepMovingPeriodicRow T y (fun k => K.covariance.symbol k * K.externalMultiplier q k) := by
    funext x
    have hx := torusFirstTrees_movingFatPatchColumn_eq S K.weights y hy₀ hy₁ hy₂ j hj hinterior
      (K.externalMultiplier q) (x + M (S.white j).val.1 - base)
    have hcenter :
        x + M (S.white j).val.1 - base - M (S.white j).val.1 + base = x := by abel
    rw [K.symbol_eq]
    exact hx.trans (congrArg _ hcenter)
  rw [h]
  exact torusFirstStep_movingInteriorExternal_weightedRow_le T y K q hsmall hprofile

/-- The fast contraction against the actual original interior fat
column uses the shared unit-bounded interior factor. -/
theorem torusFirstTrees_movingFatInteriorFast_gram_of_class
    {T : RGTorusShape} {n t : ℕ} (S : RGTorusPatchSupport T n t)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (p : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel p x = dressedSourceFastSpatialMatrixElement F p x)
    (hmu : (sourceFastSetup F p).mu = kasteleynSymbol w)
    (u : ℝ) (hu : 0 < u) :
    let Γ := torusFirstStepModePeriodLattice T
    let Q := HexCoord ⧸ Γ
    let E := EuclideanSpace ℂ (AddChar Q ℂ)
    let M := torusFirstStepModeQuotientEquiv T
    let base := QuotientAddGroup.mk' Γ (torusFirstStepModeCoordinates (honeycombOffset 2))
    let mf := movingFastCovarianceSymbol (sourceFastSetup F p)
    let A := torusEntropyPatches_actualBerezinPatchKernel T w y
    ∃ W O I : Q → WithLp 2 (E × E),
      (∀ x z, torusFirstStepModeGauge y *
        torusFirstStepMovingPeriodicRow T y mf (x - z) = ⟪W x, O z⟫_ℂ) ∧
      (∀ x j, S.patch j ≠ none →
        (∀ d, ∃ i, S.patch i = S.patch j ∧
          S.black i = torusFirstTreesIncomingBlack (S.white j) d) →
        (∑ i, rgTorusPatchMatrix S A i j * (torusFirstStepModeGauge y *
          torusFirstStepMovingPeriodicRow T y mf (x - M (S.black i).val.1))) =
          ⟪W x, I (M (S.white j).val.1 - base)⟫_ℂ) ∧
      (∀ x, ‖W x‖ ≤ Real.sqrt (1 + u ^ 2)) ∧
      (∀ z, ‖I z‖ ≤ 1) ∧ ∀ z, ‖O z‖ ≤ C.rowMass / u := by
  intro Γ Q E M base mf A
  obtain ⟨W, O, I, ho, hi, hW, hI, hO⟩ :=
    torusFirstTrees_movingCorrectGram_of_class T y F K p hfast u hu
  refine ⟨W, O, I, ho, ?_, hW, hI, hO⟩
  intro x j hj hinterior
  rw [torusFirstTrees_movingFatPatchColumn_eq S w y hy₀ hy₁ hy₂ j hj hinterior]
  rw [← hmu, torusFirstStep_movingInteriorFastRow_eq T y F p]
  have hcenter : x - M (S.white j).val.1 + base =
      x - (M (S.white j).val.1 - base) := by abel
  exact (congrArg _ hcenter).trans (hi x (M (S.white j).val.1 - base))

end TiltedIsing.Impl.RG
