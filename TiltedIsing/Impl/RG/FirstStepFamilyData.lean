-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyForms
public import TiltedIsing.Impl.RG.FirstNodeCosts
public import TiltedIsing.Impl.RG.FirstIntegrationFastDecayNode
import Mathlib.Tactic

/-! # Quantitative class data for first-step cutoff families

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. The data contain only the three cutoff-dependent
ingredients, with numerical constants separate from the family members.
They do not contain a node bound, a tree estimate, or a temperature threshold.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Numerical class constants. `scale` is the cutoff scale, `externalMass`
is the common convolution constant, and `rowMass` controls the common
weighted fast envelope. No field depends on a family member. -/
structure FirstStepFamilyConstants extends FirstStepFamilyGramConstants where
  scale : ℝ
  scale_pos : 0 < scale
  scale_le_half : scale ≤ 1/2
  externalExponent : ℝ
  externalExponent_pos : 0 < externalExponent
  externalMass : ℝ
  externalMass_pos : 0 < externalMass
  rowExponent : ℝ
  rowExponent_pos : 0 < rowExponent
  rowMass : ℝ
  rowMass_pos : 0 < rowMass

/-- The three actual cutoff-dependent ingredients of the canonical first
step. The original Kasteleyn operator is retained by `symbol_eq`; no dressed
determinant is substituted. External kernels and their symbol transforms
are specified by their actual Fourier multipliers. See the proof of Lemma 5.27 [`lem:moving-first-integration`]. -/
structure FirstStepFamilyData (ι : Type*) (C : FirstStepFamilyConstants) where
  weights : LiquidHoneycombWeights
  covariance : FirstStepFamilyCovariance ι C.toFirstStepFamilyGramConstants
  symbol_eq : covariance.symbol = kasteleynSymbol weights
  externalMultiplier : ι → ℝ × ℝ → ℂ
  external_plateau : ∀ y k, covariance.cutoff y k ≠ 0 → externalMultiplier y k = 1
  externalKernel : ι → ℤ × ℤ → ℂ
  external_fourier : ∀ y x,
    externalKernel y x = normalizedFourierInverse (externalMultiplier y) x
  externalInterior : ι → ℤ × ℤ → ℂ
  external_interior_fourier : ∀ y x, externalInterior y x =
    normalizedFourierInverse (fun k => covariance.symbol k * externalMultiplier y k) x
  external_neighbor : ∀ y x,
    (∑ r : Fin 3, (fatPatternSymbolWeight weights r : ℂ) *
      externalKernel y (fatPatternSymbolNeighbor x r)) = externalInterior y x
  external_summable : ∀ y, Summable (fun x =>
    firstIntegrationSpatialWeight C.externalExponent x * ‖externalKernel y x‖)
  external_mass : ∀ y,
    firstIntegrationExternalWeightedL1 C.externalExponent (externalKernel y) ≤ C.externalMass
  external_interior_summable : ∀ y, Summable (fun x =>
    firstIntegrationSpatialWeight C.externalExponent x * ‖externalInterior y x‖)
  external_interior_mass : ∀ y,
    firstIntegrationExternalWeightedL1 C.externalExponent (externalInterior y) ≤
      C.externalMass * C.scale
  envelope : ℤ × ℤ → ℝ
  envelope_nonneg : ∀ x, 0 ≤ envelope x
  envelope_summable : Summable (fun x =>
    firstIntegrationTreeSpatialWeight C.rowExponent x * envelope x)
  envelope_mass : (∑' x, firstIntegrationTreeSpatialWeight C.rowExponent x * envelope x) ≤ C.rowMass
  ordinary_le : ∀ y x, ‖covariance.kernel y x‖ ≤ envelope x
  restricted_le : ∀ y (J : Finset (Fin 3)) (c : Fin 3 → ℂ),
    (∀ r ∈ J, ‖c r‖ ≤ 1) → ∀ x,
      ‖∑ r ∈ J, c r * covariance.kernel y (fatPatternSymbolNeighbor x r)‖ ≤ envelope x

/-- The Gram bound for an actual patch form is independent of the cutoff
profile, radius, and family member. -/
theorem firstStepFamily_patchGram {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) (u : ℝ)
    (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (h : FirstStepFamilyGramRepresentation D.covariance D.weights member
      (3*C.ordinaryMass) u W B) {n t : ℕ} (S : SelectedPatchSupport n t) (i : Fin n) :
    ‖B (firstNodePatchForm S D.weights i)‖ ≤
      if S.IsWhiteInterior i then 1 else (3*C.ordinaryMass)/u := by
  apply (h.2.2 _).trans_eq
  unfold firstNodePatchForm
  split_ifs <;> rfl

end TiltedIsing.Impl.RG
