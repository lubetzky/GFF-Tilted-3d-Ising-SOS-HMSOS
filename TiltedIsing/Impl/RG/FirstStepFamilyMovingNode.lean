-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynMargin
public import TiltedIsing.Impl.RG.FirstStepFamilyNodeBounds
public import TiltedIsing.Impl.RG.FirstStepFamilyQuantitativeSources
import Mathlib.Tactic

/-! # First-step estimates for the original moving fast covariance

Node `lem:moving-first-integration#moving-cutoff-first-step`, the proof of Lemma 5.27 [`lem:moving-first-integration`].
This is the first-step summation node, not the separate endpoint jets and
continuity node or the Gaussian reorganization node. The honeycomb-parity and free-liquid inputs
are the only external hypotheses.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- The canonical first-step proof applies uniformly to the actual original
Kasteleyn moving fast family. No small-scale inequality, Gram estimate,
external convolution bound or tree criterion is added as a premise.
The proof of Lemma 5.27 [`lem:moving-first-integration`]; source bounds are the uniform first-source bounds of
Step 6 of the proof of Proposition 5.12 [`st:first-sources`], used in the first-step proof being repeated here. -/
theorem movingCutoffFirstStepNode_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ) (c : ℝ) (hc : 0 ≤ c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : {s : ℝ // 0 < s}, s.1 ≤ ε →
      ∀ b : ℝ, ∀ hb : 0 < b, b ≤ ε →
      ∃ hs : s.1 ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w),
      ∃ hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w),
      ∃ C : FirstStepFamilyConstants,
      ∃ K : FirstStepFamilyData (DressedSourceParameter s.1 b) C,
        C.scale = firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSource w)*s.1 ∧
        K.weights = w ∧
        (∀ y x, K.covariance.kernel y x = dressedSourceFastSpatialMatrixElement
          (kasteleynMovingFastFamily w s b hb hs hbsmall) y x) ∧
        (∀ y k, K.externalMultiplier y k = firstStepFamilyPeriodicExternal w
          firstParametersProfile.toFun (2*C.scale) k) ∧
        (∀ y k, physicalDispersionCutoff
          (sourceFastSetup (kasteleynMovingFastFamily w s b hb hs hbsmall) y) k ≠ 0 →
            K.externalMultiplier y k = 1) ∧
        FirstStepFamilyUniformNodeBounds K F c ∧
        FirstStepFamilyUniformKernelBounds K F c ∧
        FirstStepFamilyUniformSourceBounds K F c ∧
        FirstStepFamilyQuantitativeSourceBounds K F c := by
  obtain ⟨ε₀,hε₀,hclass⟩ := kasteleynMovingFastFamily_fullClass_margin w
    (2*Real.exp 1*c) (by positivity)
  let S := kasteleynDressedDispersionSource w
  let A := firstStepFamilyMovingSupportConstant S
  have hA : 0 < A := firstStepFamilyMovingSupportConstant_pos S
  have hboundary := firstIntegrationBoundaryScale_pos w
  have hdist := firstStepFamily_liquidRoot_distance_pos w
  let ε := min ε₀ (min ((firstIntegrationBoundaryScale w/4)/A)
    ((‖liquidRootPlus w-liquidRootMinus w‖/12)/A))
  have hε : 0 < ε := lt_min hε₀ (lt_min (by positivity) (by positivity))
  refine ⟨ε,hε,?_⟩
  intro s hsε b hb hbε
  obtain ⟨hs,hbsmall,C,K,hscale,hw,hkernel,hext,hsmall⟩ :=
    hclass s (hsε.trans (min_le_left _ _)) b hb (hbε.trans (min_le_left _ _))
  refine ⟨hs,hbsmall,C,K,hscale,hw,hkernel,hext,?_,?_,?_,?_,?_⟩
  · intro y k hk
    rw [hext y k]
    let D := kasteleynMovingFastFamily w s b hb hs hbsmall
    obtain ⟨t,m,n,ht,hball⟩ := firstStepFamilyMoving_support_lift D y k hk
    have hball' : ‖t-liquidRootPlus w‖ ≤ C.scale ∨ ‖t-liquidRootMinus w‖ ≤ C.scale := by
      rw [hscale]
      simpa [D,kasteleynMovingFastFamily,kasteleynMovingFastFamilyOf,kasteleynDressedDispersionSource,
        kasteleynDressedDispersionSourceData,DressedDispersionSourceData.withDefaultWitness,
        kasteleynDressedDispersionSourceWith,
        kasteleynFamilyChart,kasteleynFamilyPoint,physicalPlaneToComplex,Complex.equivRealProd,
        A,S] using hball
    have hCd : C.scale ≤ firstIntegrationBoundaryScale w/4 := by
      rw [hscale]
      have h := (le_div_iff₀ hA).mp
        (hsε.trans ((min_le_right _ _).trans (min_le_left _ _)))
      simpa [A,S,mul_comm] using h
    have hCs : C.scale ≤ ‖liquidRootPlus w-liquidRootMinus w‖/12 := by
      rw [hscale]
      have h := (le_div_iff₀ hA).mp
        (hsε.trans ((min_le_right _ _).trans (min_le_right _ _)))
      simpa [A,S,mul_comm] using h
    rw [ht]
    exact firstStepFamilyPeriodicExternal_one_of_lift w firstParametersProfile.support
      firstParametersProfile.plateau (by have := C.scale_pos; positivity) (by linarith)
      (by linarith) t m n
      (hball'.imp (fun h => h.trans (by have := C.scale_pos; linarith))
        (fun h => h.trans (by have := C.scale_pos; linarith)))
  all_goals
    have hsmall' : firstStepFamilyExternalCostConstant C (2*Real.exp 1*c)*Real.sqrt C.scale ≤
        freeDimerPressure K.weights/32 := by simpa only [hw] using hsmall
  · exact firstStepFamilyUniformNodeBounds_of_smallScale_and_externalInputs hexistence hparity K F c hc hsmall'
  · exact firstStepFamilyUniformKernelBounds_of_smallScale_and_externalInputs hexistence hparity K F c hc hsmall'
  · exact firstStepFamilyUniformSourceBounds_of_smallScale_and_externalInputs hexistence hparity K F c hc hsmall'
  · exact firstStepFamilyQuantitativeSourceBounds_of_smallScale_and_externalInputs hexistence hparity K F c hc hsmall'

/-!
## Statement — `lem:moving-first-integration#moving-cutoff-first-step`

Verbatim public declaration statement:

```lean
theorem movingCutoffFirstStepNode_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (F : RGAdmissible Ξ) (c : ℝ) (hc : 0 ≤ c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : {s : ℝ // 0 < s}, s.1 ≤ ε →
      ∀ b : ℝ, ∀ hb : 0 < b, b ≤ ε →
      ∃ hs : s.1 ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w),
      ∃ hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSource w),
      ∃ C : FirstStepFamilyConstants,
      ∃ K : FirstStepFamilyData (DressedSourceParameter s.1 b) C,
        C.scale = firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSource w)*s.1 ∧
        K.weights = w ∧
        (∀ y x, K.covariance.kernel y x = dressedSourceFastSpatialMatrixElement
          (kasteleynMovingFastFamily w s b hb hs hbsmall) y x) ∧
        (∀ y k, K.externalMultiplier y k = firstStepFamilyPeriodicExternal w
          firstParametersProfile.toFun (2*C.scale) k) ∧
        (∀ y k, physicalDispersionCutoff
          (sourceFastSetup (kasteleynMovingFastFamily w s b hb hs hbsmall) y) k ≠ 0 →
            K.externalMultiplier y k = 1) ∧
        FirstStepFamilyUniformNodeBounds K F c ∧
        FirstStepFamilyUniformKernelBounds K F c ∧
        FirstStepFamilyUniformSourceBounds K F c ∧
        FirstStepFamilyQuantitativeSourceBounds K F c
```

Clause map (the proof of Lemma 5.27 [`lem:moving-first-integration`]; first-step bounds being repeated are the proof of Proposition 5.12 [`prop:conditional-first-step`]):

* The honeycomb-parity and free-liquid law-existence inputs: `hparity` and `hexistence`.
  The weighted-bulk input is not needed for this fast-covariance summation node.
* Original model: `w` and the admissible interaction `F`; `c` is any fixed
  nonnegative field-degree weight. It is fixed before the scale choice.
* Sufficiently small fixed scales (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]): `∃ ε > 0` precedes
  `∀ s`, `∀ b`, and the entire parameter carrier `DressedSourceParameter s.1 b`.
  The latter is the source parameter ball `|y| ≤ b*s₀`.
* Correct quantifier order: `C`, the canonical packing, spatial exponent,
  source radius, constants and temperature thresholds in all four predicates
  precede every member. No member-dependent numerical witness is selected.
  The temperature can depend on the fixed class, as §5.4.3 [`sec:physical-matching`] permits.
* Actual fast covariance (the proof of Lemma 5.27 [`lem:moving-first-integration`]): the `∀ y x` equality identifies
  the class kernel with `dressedSourceFastSpatialMatrixElement` of the
  original Kasteleyn moving family. Its whole-torus multiplier identity is
  `kasteleynMovingFastFamily_multiplierIdentity`.
* Actual external cutoff (the proof of Lemma 5.27 [`lem:moving-first-integration`]): the `∀ y k` equality identifies the
  periodic multiplier; the next clause proves it equals one on the support
  of the original moving slow cutoff, on the whole momentum carrier.
* Convolution gains (the proof of Lemma 5.27 [`lem:moving-first-integration`]): `K.external_mass` and
  `K.external_interior_mass` bound the actual weighted lattice norms by
  `C.externalMass` and `C.externalMass*C.scale`. The first conclusion
  `C.scale = A*s₀` makes the second an `O(s₀)` bound. The Fourier fields in
  `FirstStepFamilyData` retain the actual multipliers and their original
  Kasteleyn-symbol product.
* Interior Gram gain (the proof of Lemma 5.27 [`lem:moving-first-integration`]): `FirstStepFamilyUniformNodeBounds`
  supplies actual vectors with the white/interior/ordinary tradeoff and
  the common numerical mass. Vector dependence on `y` is permitted.
* Original determinant (the proof of Lemma 5.27 [`lem:moving-first-integration`]): every actual patch envelope and
  canonical activity divides by `selectedPatchMatrix ... K.weights`;
  `K.weights=w` retains the original Kasteleyn operator. Active determinant
  nonvanishing is a conclusion, not a source premise.
* Common weighted summable envelope (the proof of Lemma 5.27 [`lem:moving-first-integration`]): `K.envelope`,
  `K.envelope_summable`, `K.ordinary_le`, and `K.restricted_le` cover the
  whole family. `firstStepFamilyEndpointEdges_row_le` gives the common
  row bound `8*C.rowMass` at every reserved exponent.
* Strict negative fat exponent and small thin sum (the proof of Lemma 5.27 [`lem:moving-first-integration`]):
  `FirstStepFamilyUniformNodeBounds` bounds literal canonical activities
  by `firstTreeFatPatternActivity ... (freeDimerPressure w/2)` (exponent
  `-P/4` per dimer) and the thin activity with common constant and rate
  `rgFermionThinRate F β`. The explicit scale inequality is proved inside
  `kasteleynMovingFastFamily_fullClass_margin`, applied with the padded
  cost `2*exp(1)*c`; it is not a hypothesis of this declaration.
* Canonical cumulant summation (the proof of Lemma 5.27 [`lem:moving-first-integration`]):
  `FirstStepFamilyUniformKernelBounds` is an all-order marked bound and
  absolute summability of the actual original paired-source coefficients
  at every nonempty output, retaining the exact logarithmic factorial.
  Its spatial exponent, packing and all temperature thresholds precede `y`
  and the finite output window. The actual-to-transformed equality is
  `firstStepFamilyCanonicalSourceSeriesTerm_coordinate_norm`.
* First-source continuation (Step 6 of the proof of Proposition 5.12 [`st:first-sources`], invoked in the proof of Lemma 5.27 [`lem:moving-first-integration`]):
  `FirstStepFamilyUniformSourceBounds` gives a common positive source
  radius and finite marked bound for actual mixed original Gaussian
  cumulants. Pure free-edge sources are inside the same cumulant, with
  arbitrary finite source set quantified after the radius and threshold.
* Quantitative smallness (the proof of Theorem 5.13 [`thm:bulk-first-step`], invoked in the proof of Lemma 5.27 [`lem:moving-first-integration`]):
  `FirstStepFamilyQuantitativeSourceBounds` retains
  `M*exp(-q*β^(2/5))+H*ρ`, uniformly over all members and source positions;
  at zero source this is the first-step interaction smallness rate.
* Scope: this is the first-step summation node. The further Fermi-field
  endpoint norm, quadratic/quartic jets and continuity (the proof of Lemma 5.27 [`lem:moving-first-integration`]) belong
  to `#endpoint-jets-continuity`; Gaussian replacement (Lemma 5.27 [`lem:moving-first-integration`]) belongs
  to `#gaussian-reorganization`. Neither separate node is asserted here.
-/

end TiltedIsing.Impl.RG
