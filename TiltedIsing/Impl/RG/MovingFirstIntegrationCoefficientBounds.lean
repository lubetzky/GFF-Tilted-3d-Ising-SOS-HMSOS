-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationKernelEnvelope
public import TiltedIsing.Impl.RG.MovingFirstIntegrationTreeRate
import Mathlib.Tactic

/-! # Uniform quantitative estimates and continuity of signed coefficients

Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. The continuity and decay estimates
concern the same choice of packing and the same signed series in the
original fields.
-/

public section
open Classical Filter
open scoped ENNReal BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- Uniform quantitative estimates on the literal signed first-step series
before splitting the slow fields into Fermi flavors. -/
@[expose] def FirstStepFamilyQuantitativeMovingCoefficients
    {ι : Type*} [TopologicalSpace ι] {Ξ : Type} [TopologicalSpace Ξ]
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (F : RGAdmissible Ξ) (c : ℝ) : Prop :=
    ∃ a : ℝ, 0 < a ∧ 2*a ≤ C.externalExponent ∧ 2*a ≤ 1 ∧
    ∃ L : ℕ+, ∃ T : Dimers.PlaneHoneycombMatching, ∃ C₀ q : ℝ, 0 < C₀ ∧ 0 < q ∧
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
    ∀ ξ : Ξ, ∀ hξ : ξ ∈ F.parameterRange,
    ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
    ∀ twist : Fin 3 → ℂ, (∀ r, ‖twist r‖ = 1) →
    ∀ (d : ℕ) (site : Fin d → ℤ × ℤ), Function.Injective site →
      (∀ (y : ι) (colour : Fin (2*d) → Fin 4) (root : Fin (2*d)),
        (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
          firstTreeMarkedPolynomialNorm
            (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c site i)
            (fun j => (colour j, firstTreeOutputCoordinate site j)) a root) ≤
          ENNReal.ofReal (C₀ * Real.exp (-q * Real.rpow β (2/5)))) ∧
      (∀ U : Finset (Fin (2*d)), U.Nonempty →
        Continuous fun y => ∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
          (monomialBasis d).coord U
            (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c site i))

/-- The actual coefficient series and the output-rooted polys have the
same packing witnesses. Their common positive rooted series retains a
stretched-exponential temperature bound before any endpoint splitting. -/
theorem firstStepFamilyCanonicalSourceCoefficients_of_smallScale_and_externalInputs
    {ι : Type*} [TopologicalSpace ι] {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ)
    (y₀ : ι) (c : ℝ) (hc : 0 ≤ c)
    (hsmall : firstStepFamilyExternalCostConstant C (2*Real.exp 1*c)*Real.sqrt C.scale ≤
      freeDimerPressure D.weights/32)
    (hfast : ∀ x, Continuous fun y => D.covariance.kernel y x)
    (hext : ∀ y, D.externalMultiplier y = D.externalMultiplier y₀) :
    FirstStepFamilyQuantitativeMovingCoefficients D F c := by
  obtain ⟨u,a,K,hu,ha,hab,haone,hK,L,T,hrow,hdom⟩ :=
    firstStepFamilyCanonicalDomination_of_smallScale_and_externalInputs hexistence hparity D F c hc hsmall
  let P := freeDimerPressure D.weights / 2
  have hP : 0 < P := half_pos (fatPatternPositivePressure D.weights).2
  obtain ⟨C₁,q,hC₁,hq,hrate⟩ := firstTreeAdmissiblePatternSeries_rate_of_row F K P hP
    (firstStepFamilyEndpointEdges D (2*a)) (8*C.rowMass)
    (by positivity [C.rowMass_pos]) hrow
  refine ⟨a,ha,hab,haone,L,T,36 * Real.exp (2*a) * C₁,q,by positivity,hq,?_⟩
  filter_upwards [hdom,hrate] with β hdom hrate
  intro hβ ξ hξ Q twist htwist d site hinj
  let δ := ENNReal.ofReal (C₁ * Real.exp (-q * Real.rpow β (2/5)))
  let support := fun p : FirstTreeCanonicalInput =>
    (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv
  let k := firstStepFamilyEndpointEdges D (2*a)
  let A (p : FirstTreeCanonicalInput) :=
    if p.2 then firstTreeFatPatternActivity F β ξ P p.1 else firstTreeThinPatternActivity F β K p.1
  have hA (x : HexVertex) : firstTreePatternSeries support A k x ≤ δ :=
    (firstTreeCanonicalPatternSeries_le A F β K ξ P (by intro p; rfl) (by intro p; rfl) k x).trans
      (hrate hβ ξ hξ x)
  have hdata (y : ι) : ∃ W B,
      FirstStepFamilyGramRepresentation D.covariance D.weights y (3*C.ordinaryMass) u W B ∧
      (∀ p : FirstTreeCanonicalInput,
        firstTreeCanonicalInputCoefficient Q D.weights twist p ≠ 0 →
        (selectedPatchMatrix (firstTreeCanonicalInputData L T p).2.2 D.weights).det ≠ 0) ∧
      ∀ p, firstStepFamilyCanonicalNodeActivity Q L T D y twist a c W B p ≤ A p := by
    obtain ⟨W,B,hgram,_⟩ := firstStepFamily_uniformGram D.covariance D.weights u hu y
    obtain ⟨hdet,ht,hf⟩ := hdom hβ ξ hξ Q y W B hgram twist htwist
    refine ⟨W,B,hgram,hdet,?_⟩
    rintro ⟨p, b⟩
    cases b
    · exact ht p
    · exact hf p
  have hbudget : 2*(δ*(18*ENNReal.ofReal (Real.exp (2*a)))) =
      ENNReal.ofReal ((36 * Real.exp (2*a) * C₁) * Real.exp (-q * Real.rpow β (2/5))) := by
    let t := Real.exp (-q * Real.rpow β (2/5))
    have ht : 0 ≤ C₁ * t := mul_nonneg hC₁.le (Real.exp_pos _).le
    change 2*(ENNReal.ofReal (C₁*t)*(18*ENNReal.ofReal (Real.exp (2*a)))) =
      ENNReal.ofReal ((36 * Real.exp (2*a) * C₁) * t)
    calc
      _ = ENNReal.ofReal (2 * ((C₁*t)*(18*Real.exp (2*a)))) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_mul ht,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 18)]
        norm_num only [ENNReal.ofReal_ofNat]
      _ = _ := congrArg ENNReal.ofReal (by ring)
  constructor
  · intro y colour root
    obtain ⟨W,B,hgram,hdet,hactivity⟩ := hdata y
    have hroot (x : HexVertex) :=
      (firstTreeCanonicalPatternSeries_le
        (firstStepFamilyCanonicalNodeActivity Q L T D y twist a c W B)
        F β K ξ P (fun p => hactivity (p,false)) (fun p => hactivity (p,true)) k x).trans
        (hrate hβ ξ hξ x)
    rw [← hbudget]
    exact (ENNReal.tsum_le_tsum (fun i =>
      (firstStepFamilySourceSeries_markedNorm_eq Q L T D y twist a c site
        (fun j => (colour j, firstTreeOutputCoordinate site j)) root hdet i).le)).trans
      (firstStepFamilyCanonicalSeries_marked_bound_of_rooted_bound Q L T D y twist a c ha.le
        C.externalExponent_pos.le hab haone hc (D.external_summable y) site hinj colour root
        (3*C.ordinaryMass) u W B hgram δ hroot)
  · intro U hU
    obtain ⟨_,_,_,hdet,_⟩ := hdata y₀
    apply firstStepFamilyCanonicalSourceCoefficient_continuous_of_rootedEnvelope Q D y₀ L T
      twist a c (3*C.ordinaryMass) u ha.le hab haone hc hfast hext hdet A δ
      ENNReal.ofReal_ne_top
    · intro y
      obtain ⟨W,B,hgram,_,hactivity⟩ := hdata y
      exact ⟨W,B,hgram,hactivity⟩
    · exact hA
    · exact hinj
    · exact hU

end TiltedIsing.Impl.RG

/-!
## Helper statements

### `firstStepFamilyCanonicalSourceCoefficients_of_smallScale_and_externalInputs`

```lean
theorem firstStepFamilyCanonicalSourceCoefficients_of_smallScale_and_externalInputs
    {ι : Type*} [TopologicalSpace ι] {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (F : RGAdmissible Ξ)
    (y₀ : ι) (c : ℝ) (hc : 0 ≤ c)
    (hsmall : firstStepFamilyExternalCostConstant C (2*Real.exp 1*c)*Real.sqrt C.scale ≤
      freeDimerPressure D.weights/32)
    (hfast : ∀ x, Continuous fun y => D.covariance.kernel y x)
    (hext : ∀ y, D.externalMultiplier y = D.externalMultiplier y₀) :
    FirstStepFamilyQuantitativeMovingCoefficients D F c
```

The numerical scale condition, fast continuity and common external profile are helper inputs. The conclusion chooses a single packing and rate for the marked bounds and coefficient continuity in `FirstStepFamilyQuantitativeMovingCoefficients`.
-/
