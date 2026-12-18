-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformMatchedInitialDegreeStates
public import TiltedIsing.Impl.RG.CoefficientRgUniformKasteleynClass
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFlowBound
public import TiltedIsing.Impl.RG.HmsosRgAdmissible
public import TiltedIsing.Impl.RG.InfraredShellInstanceDispersion
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialReadoutUniform
import Mathlib.Tactic

/-! # Initial source data on the equal-weight HMSOS chart -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Dimers

/-- The nonempty compact slope set at the symmetric HMSOS sector. -/
theorem hmsosEqualWeight_compactPositiveSlopes :
    CompactPositiveSlopes ({(1, 1)} : Set (ℝ × ℝ)) := by
  refine ⟨isCompact_singleton, ?_⟩
  intro p hp
  rcases Set.mem_singleton_iff.mp hp with rfl
  norm_num

/-- The actual HMSOS family restricted to slopes `(1, 1)` (Definition 4.3 [`def:rg-admissible`]). -/
@[expose] noncomputable def hmsosEqualWeightFamily : TemperatureIndexedFamily Unit :=
  .constant (hmsosRgAdmissible {(1, 1)} hmsosEqualWeight_compactPositiveSlopes)

/-- The compact liquid chart with the single equal-weight point. -/
@[expose] def hmsosEqualWeightChart : CoefficientRgCompactLiquidWeightSet where
  weights := {honeycombUnitWeights}
  coordinates_compact := by rw [Set.image_singleton]; exact isCompact_singleton

/-- Every large temperature is available, and the physical diagonal tori
  at slopes `(1, 1)` are cofinal in each slice. -/
theorem hmsosEqualWeight_activeCofinal :
    (∀ᶠ β : ℝ in atTop, β ∈ (hmsosEqualWeightFamily.slice β).betaRange) ∧
    ∃ T : ℕ → RGTorusShape,
      (∀ β n, T n ∈ (hmsosEqualWeightFamily.slice β).tori) ∧
      Tendsto (fun n => (((T n).scale : ℕ) : ℝ)) atTop atTop := by
  constructor
  · change ∀ᶠ β : ℝ in atTop, _ ≤ β
    exact eventually_ge_atTop _
  · let p (n : ℕ) : ℕ+ := ⟨n + 1000, by omega⟩
    let T n := hmsosRgTorusShape (p n) (p n) (p n)
    refine ⟨T, ?_, ?_⟩
    · intro β n
      change T n ∈ hmsosRgTori _
      refine ⟨(p n, p n, p n), ⟨by change 1000 ≤ n + 1000; omega, ?_⟩, rfl⟩
      have hn : ((p n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (p n).ne_zero
      change ((((p n : ℕ) : ℝ) / (p n : ℕ)),
        (((p n : ℕ) : ℝ) / (p n : ℕ))) ∈ ({(1, 1)} : Set (ℝ × ℝ))
      simp [hn]
    · exact (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1000)

/-- The fixed first-step class for the symmetric physical chart. The degree
reserve is fixed before choosing the cutoff (Lemma 5.27 [`lem:moving-first-integration`]; Lemma 5.30 [`lem:source-endpoints-localization`]). -/
structure HmsosEqualWeightMovingSourceClass (cDeg : ℝ) where
  s : {x : ℝ // 0 < x}
  s_le_one : s.val ≤ 1
  b : ℝ
  b_pos : 0 < b
  witness : DressedSourceWitness (kasteleynDressedDispersionSourceData honeycombUnitWeights)
  s_fast : s.val ≤ dressedSourceFastScale
    (kasteleynDressedDispersionSourceWith honeycombUnitWeights witness)
  b_fast : b ≤ dressedSourceFastScale
    (kasteleynDressedDispersionSourceWith honeycombUnitWeights witness)
  constants : FirstStepFamilyConstants
  data : FirstStepFamilyData (DressedSourceParameter s.val b) constants
  weight : data.weights = honeycombUnitWeights
  support_scale : constants.scale = firstStepFamilyMovingSupportConstant
    (kasteleynDressedDispersionSourceWith honeycombUnitWeights witness) * s.val
  fast_rows : ∀ y x, data.covariance.kernel y x = dressedSourceFastSpatialMatrixElement
    (kasteleynMovingFastFamilyOf honeycombUnitWeights witness s b b_pos s_fast b_fast) y x
  external_profile : ∀ y k, data.externalMultiplier y k = firstStepFamilyPeriodicExternal
    honeycombUnitWeights firstParametersProfile.toFun (2 * constants.scale) k
  exterior_margin : firstStepFamilyExternalCostConstant constants (2 * Real.exp 1 * cDeg) *
    Real.sqrt constants.scale ≤ freeDimerPressure honeycombUnitWeights / 32
  boundary_margin : constants.scale ≤ firstIntegrationBoundaryScale honeycombUnitWeights / 4

/-- The actual equal-weight class admits every prescribed finite degree
reserve, with one cutoff and one exterior margin independent of temperature. -/
theorem hmsosEqualWeightMovingSourceClass_nonempty {cDeg : ℝ} (hcDeg : 1 ≤ cDeg) :
    Nonempty (HmsosEqualWeightMovingSourceClass cDeg) := by
  obtain ⟨ε, hε, hclasses⟩ :=
    coefficientRgKasteleynMovingClass_uniform hmsosEqualWeightChart (zero_le_one.trans hcDeg)
  let s : {x : ℝ // 0 < x} := ⟨min ε 1, lt_min hε zero_lt_one⟩
  obtain ⟨C, K, _, _, _, _, htie⟩ :=
    hclasses s (min_le_left _ _) s.val s.property (min_le_left _ _)
  let i : hmsosEqualWeightChart.weights := ⟨honeycombUnitWeights, Set.mem_singleton _⟩
  obtain ⟨W, hs, hb, hscale, hw, hfast, hprofile, hmargin, hboundary, _⟩ := htie i
  exact ⟨⟨s, min_le_right _ _, s.val, s.property, W, hs, hb, C, K i,
    hw, hscale, hfast, hprofile, hmargin, hboundary⟩⟩

/-- At degree one the same class has the exterior margin required by the
fixed-class scale-zero readout estimate. -/
theorem HmsosEqualWeightMovingSourceClass.readoutMargin
    {cDeg : ℝ} (A : HmsosEqualWeightMovingSourceClass cDeg) (hcDeg : 1 ≤ cDeg) :
    firstStepFamilyExternalCostConstant A.constants (2 * Real.exp 1 * 1) *
      Real.sqrt A.constants.scale ≤ freeDimerPressure A.data.weights / 32 := by
  rw [A.weight]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) A.exterior_margin
  unfold firstStepFamilyExternalCostConstant
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcDeg (by positivity))
    (by positivity [A.constants.externalMass_pos])

/-- Scale-zero readout and centered remainder estimates on one and the same
actual sourced recursion. The centering translates the source's black site
to the origin in the anchored remainder chart. -/
structure CoefficientRgHmsosInitialSourceBounds [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κ ρ)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (bare : Finset FieldOccurrence → ℂ) (e : CoefficientRgEdge)
    (B : ℝ) (state free : SourceRGRawSourceSpace) : Prop where
  initial_readout : ‖coefficientRgPhysicalSourceReadout D O
    (coefficientRgFirstStepSourceField (F := {e}) w D.shell.p) (fun _ => 1) 0‖ ≤ B
  free_coordinate : ∀ k : SourceRGRawSourceIndex,
    let u := -(firstTreePlanarOccurrence (blackVertex e.1)).2
    free k = (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell 0) k : ℂ) *
      coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel bare D.shell.p)
        (2 * k.1 + 2) k.2.1 (fun j => k.2.2 j + u)
  state_coordinate : ∀ k : SourceRGRawSourceIndex,
    let u := -(firstTreePlanarOccurrence (blackVertex e.1)).2
    state k = (sourceRGRawAnchoredRemainderWeight 0 κ ρ (infraredScale D.shell 0) k : ℂ) *
      sourceRGRawOneSource (F := {e}) (sourceRGSourceFieldDifference D O.normalizedShells
        O.prescribedHistory O.initialInteraction (coefficientRgFirstStepSourceField w D.shell.p) 0)
        (fun _ => 1) (2 * k.1 + 2) k.2.1 (fun j => k.2.2 j + u)
  initial_defect : ‖state - free‖ ≤ B * O.dBeta

/-- At the fixed HMSOS chart, the free inputs and the chosen degree
reserve supply both physical scale-zero estimates. The bound, rate, and
spatial margin precede temperature, the matched chart point and the marked
edge. `Cd` is a common lower bound on the decay prefactor in the scalar flow parameters
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem hmsosEqualWeight_initialSourceBounds_of_externalInputs
    [LinearOrder FieldOccurrence] {cDeg Cd : ℝ}
    (hcDeg : 1 ≤ cDeg) (hCd : 0 < Cd) (A : HmsosEqualWeightMovingSourceClass cDeg)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput) :
    ∃ B rate b : ℝ, 1 ≤ B ∧ 0 < rate ∧ 0 < b ∧
      ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (hmsosEqualWeightFamily.slice β).betaRange),
        ∀ (Q : RGCoefficientSplitCertificate (hmsosEqualWeightFamily.slice β) β hβ () trivial)
          (y : DressedSourceParameter A.s.val A.b) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
          (sites : ℕ ≃ HexCoord) (E : TorusFirstTreesPlanarSourceEdge)
          (D : AdaptedInfraredCutoffData) {κ ρ : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κ ρ),
          O.beta = β → Cd ≤ O.movingConstant → O.movingExponent ≤ rate →
          0 ≤ κ → 0 ≤ ρ → 2 * ρ ≤ cDeg → D.shell.dStar.val = A.s.val →
          κ * Real.sqrt A.s.val ≤ min b (A.constants.externalExponent / 4) →
          ∃ state free, CoefficientRgHmsosInitialSourceBounds O
            (movingFirstStepBulkKernel Q A.data L T sites y)
            (movingFirstStepBareSingleEdge (hmsosEqualWeightFamily.slice β) β () A.data y L T sites E)
            E.toFirstSourceEdge B state free := by
  let W := hmsosEqualWeightChart
  let C := A.constants
  let K (_ : W.weights) := A.data
  let F (_ : W.weights) := kasteleynMovingFastFamilyOf honeycombUnitWeights A.witness A.s A.b
    A.b_pos A.s_fast A.b_fast
  let P := freeDimerPressure honeycombUnitWeights
  let cost := firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * cDeg)
  have hc : 0 < cDeg := zero_lt_one.trans_le hcDeg
  have hP : 0 < P := by
    have hcost_pos : 0 < cost := by
      dsimp [cost, firstStepFamilyExternalCostConstant]
      positivity [C.externalMass_pos]
    have hm : cost * Real.sqrt C.scale ≤ P / 32 := A.exterior_margin
    linarith [mul_pos hcost_pos (Real.sqrt_pos.mpr C.scale_pos)]
  have hw (i : W.weights) : (K i).weights = i.val :=
    A.weight.trans (Set.mem_singleton_iff.mp i.property).symm
  have hboundary (i : W.weights) : 2 * C.scale < firstIntegrationBoundaryScale (K i).weights := by
    change 2 * C.scale < firstIntegrationBoundaryScale A.data.weights
    rw [A.weight]
    linarith [A.boundary_margin, C.scale_pos]
  have hspatial : CoefficientRgFirstStepSpatialUniformInputs (fun _ : W.weights => C)
      (fun i => freeDimerPressure (K i).weights) 1 P C.scale C.ordinaryMass cost
      (min C.rowExponent C.externalExponent) C.externalMass C.rowMass := by
    refine ⟨⟨by positivity, hP, C.scale_pos, A.exterior_margin, ?_, fun _ => rfl,
      fun _ => le_rfl, ?_⟩, zero_le_one, lt_min C.rowExponent_pos C.externalExponent_pos,
      fun _ => min_le_left _ _, fun _ => min_le_right _ _, fun _ => le_rfl, fun _ => le_rfl⟩
    · intro i
      change P ≤ freeDimerPressure A.data.weights
      rw [A.weight]
    · intro i
      dsimp [cost, firstStepFamilyExternalCostConstant]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcDeg (by positivity))
        (by positivity [C.externalMass_pos])
  have hcost : cDeg * Real.exp 1 * C.externalMass ≤ cost := by
    calc
      _ ≤ (6 * Real.exp C.externalExponent) * (cDeg * Real.exp 1 * C.externalMass) :=
        le_mul_of_one_le_left (by positivity [C.externalMass_pos]) (by
          linarith [Real.one_le_exp C.externalExponent_pos.le])
      _ = cost := by dsimp [cost, firstStepFamilyExternalCostConstant]; ring
  have hmargin := (mul_le_mul_of_nonneg_right hcost (Real.sqrt_nonneg C.scale)).trans A.exterior_margin
  obtain ⟨b, rate, M₀, hb, hrate, hM₀, hdefect⟩ :=
    coefficientRgMatchedInitialSourceStates_uniform_of_degreeReserve_and_externalInputs
      hmsosEqualWeightFamily hparity hexistence W F K hw hboundary hc hmargin hspatial
  obtain ⟨M, hM, hreadout⟩ :=
    coefficientRgPhysicalSourceInitialReadout_uniform_of_movingClass_and_externalInputs
      A.data hmsosEqualWeightFamily hexistence hparity (A.readoutMargin hcDeg)
  obtain ⟨Tcof, hTcof, htend⟩ := hmsosEqualWeight_activeCofinal.2
  let B := max M (M₀ / Cd)
  refine ⟨B, rate, b, hM.trans (le_max_left _ _), hrate, hb, ?_⟩
  filter_upwards [hdefect, hreadout] with β hd hr
  intro hβ Q y L T sites E D κ ρ O hβeq hCdle hcd hκ hρ hρdeg hscale hκs
  let i : W.weights := ⟨honeycombUnitWeights, Set.mem_singleton _⟩
  have hs : infraredScale D.shell 0 = A.s.val := by simpa [infraredScale] using hscale
  have hμ : (sourceFastSetup (F i) y).mu = kasteleynSymbol (K i).weights := by
    change (sourceFastSetup (F i) y).mu = kasteleynSymbol A.data.weights
    rw [A.weight]
    exact kasteleynMovingFastFamilyOf_mu honeycombUnitWeights A.witness A.s A.b
      A.b_pos A.s_fast A.b_fast y
  have hprofile (k) : (K i).externalMultiplier y k =
      firstStepFamilyPeriodicExternal (K i).weights firstParametersProfile.toFun (2 * C.scale) k := by
    change A.data.externalMultiplier y k =
      firstStepFamilyPeriodicExternal A.data.weights firstParametersProfile.toFun (2 * C.scale) k
    rw [A.weight]
    exact A.external_profile y k
  obtain ⟨free, state, hfree, hstate, hnorm, _⟩ :=
    hd hβ i () trivial Q y (A.fast_rows y) hμ hprofile Tcof (hTcof β) htend L T sites E O κ ρ
      hβeq hcd hκ hρ hρdeg (hs.trans_le A.s_le_one) (hs.symm ▸ hκs)
  refine ⟨state, free, ⟨?_, hfree, hstate, hnorm.trans ?_⟩⟩
  · exact (hr hβ () trivial Q y L T sites D κ ρ O E.toFirstSourceEdge).trans (le_max_left _ _)
  · exact mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_left hM₀.le hCd hCdle).trans (le_max_right _ _)) O.dBeta_pos.le

/-! ## Statement

`hmsosEqualWeight_initialSourceBounds_of_externalInputs` specializes the
one-edge scale-zero estimates (Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]) to the actual
HMSOS slices at equal weights. The common scale and degree margin are in
`A`, and the lower bound `Cd` precedes the temperature. The same `Q`, `y`, and first-step
kernel appear in the readout and the remainder. The running-radius reserve
is `2 * ρ ≤ cDeg`. The result is conditional on the output and its running
parameters, so construction of the matched output is a separate obligation.
-/

end TiltedIsing.Impl.RG
