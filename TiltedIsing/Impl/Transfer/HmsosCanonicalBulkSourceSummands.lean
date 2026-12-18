-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSourceIdentification
public import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationProducer
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceTaylor
public import TiltedIsing.Impl.RG.CoefficientRgSourceTupleExpansion
import TiltedIsing.Impl.RG.CoefficientRgMovingSourceSummable
import TiltedIsing.Impl.RG.CoefficientRgMovingSourceMajorant
import TiltedIsing.Impl.RG.CoefficientRgMovingSliceSummable
import TiltedIsing.Impl.RG.CoefficientRgUniformSliceMixedSource
import TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletUniform

/-! # Signed source sums on the finite source carrier -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers Filter
open scoped ENNReal

/-- All split certificates of a fixed slice give the same data. Both
pieces of the planar and torus split are prescribed, and the remaining
fields are proofs (the proof of Proposition 4.6 [`prop:fermion-input`]). -/
private theorem splitCertificate_eq
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange}
    (Q Q' : RGCoefficientSplitCertificate F β hβ ξ hξ) : Q = Q' := by
  have ht : Q.planarThinPart = Q'.planarThinPart :=
    funext fun P => (Q.planar_thin_part_definition P).trans (Q'.planar_thin_part_definition P).symm
  have hf : Q.planarFatPart = Q'.planarFatPart :=
    funext fun P => (Q.planar_fat_part_definition P).trans (Q'.planar_fat_part_definition P).symm
  have hTt : Q.torusThinPart = Q'.torusThinPart := by
    funext T hT P
    exact (Q.torus_thin_part_definition T hT P).trans (Q'.torus_thin_part_definition T hT P).symm
  have hTf : Q.torusFatPart = Q'.torusFatPart := by
    funext T hT P
    exact (Q.torus_fat_part_definition T hT P).trans (Q'.torus_fat_part_definition T hT P).symm
  cases Q
  cases Q'
  cases ht
  cases hf
  cases hTt
  cases hTf
  rfl

/-- On the tied moving first step, reindex the centered signed sum by the
finite source carrier used by the canonical comparison. Every omitted tuple
has a pure source vertex outside the source support and vanishes both at
the given source and at zero (Theorem 5.13 [`thm:bulk-first-step`]; Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem hmsosMovingFirstStepSourceSummand_hasSum_of_doubleSummable
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {ι : Type} {C : FirstStepFamilyConstants}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (K : FirstStepFamilyData ι C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (E : Finset CoefficientRgEdge) (R : ℝ)
    (h : MovingFirstStepSourceDoubleSummable Q K L M sites y R E)
    (A : CoefficientRgFiniteSource E) (hA : ∀ e, ‖A e‖ < R)
    (S : Finset FieldOccurrence) :
    HasSum (hmsosMovingFirstStepSourceSummand Q K L M sites y E A S)
      (coefficientRgFirstStepSourcePart (movingFirstStepBulkKernel Q K L M sites y) A S) := by
  classical
  have hmono := movingFirstStepSignedSourceExpansion_of_summable Q K L M sites y R E h A hA S
  change HasSum _ (movingFirstStepSignedSourcePartAt Q K L M sites y E A S) at hmono
  rw [show coefficientRgFirstStepSourcePart (movingFirstStepBulkKernel Q K L M sites y) A S =
    movingFirstStepSignedSourcePartAt Q K L M sites y E A S from hmono.tsum_eq]
  by_cases hS : FirstTreePhysicalSupport S
  · let d := firstTreeSupportWindowSize sites S
    let U := firstTreeWindowLabels sites d S
    let site := firstTreeWindowSite sites d
    let f (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) :=
      (monomialBasis d).coord U (movingFirstSourceSeriesTerm Q L M K y E A site i -
        movingFirstSourceSeriesTerm Q L M K y E 0 site i)
    let g := movingSourceDoubleTerm Q K L M sites y E A S
    have hg : Summable g := h A hA S hS
    have hfibre (i) : HasSum (fun m => g (i, m)) (f i) := by
      have hi := (movingSourceTupleTaylor_hasSum_sourcePart Q K.weights E A i).mul_right
        ((monomialBasis d).coord U (movingFirstSourceUnitTerm L M K y site i))
      dsimp only [f]
      rw [movingFirstSourceSeriesTerm_eq_smul, movingFirstSourceSeriesTerm_eq_smul,
        ← sub_smul, map_smul, smul_eq_mul]
      convert hi using 1
      funext m
      by_cases hm : m = 0 <;> simp [g, movingSourceDoubleTerm, hm, d, U, site]
    have hf := hg.hasSum.prod_fiberwise hfibre
    have hOutside : ∀ i ∉ Set.range (movingSourceFiniteTupleMap E), f i = 0 := by
      intro i hi
      have hnot : ¬ ∀ v e, i.2 v = .inr e → e ∈ E :=
        fun hall => hi (movingSourceFiniteTupleMap_surj E i hall)
      push Not at hnot
      obtain ⟨v, e, hve, he⟩ := hnot
      have hterm (B : CoefficientRgFiniteSource E) :
          movingFirstSourceSeriesTerm Q L M K y E B site i = 0 := by
        rw [movingFirstSourceSeriesTerm_eq_smul, Finset.prod_eq_zero (Finset.mem_univ v), zero_smul]
        rw [hve, movingFirstSourceCoefficient_inr]
        simp [movingSourceExtend, he]
      simp [f, hterm]
    have hsum := (movingSourceFiniteTupleMap_injective E).hasSum_iff hOutside |>.mpr hf
    have hsigned := hsum.mul_left (initialEndpoint_supportSign sites S)
    rw [movingFirstStepSignedSourcePartAt, ite_eq_left hS, hf.tsum_eq]
    convert hsigned using 1
    funext i
    rw [hmsosMovingFirstStepSourceSummand, ite_eq_left hS]
    dsimp only [Function.comp_apply, f]
    rw [map_sub]
    rfl
  · have hzero : hmsosMovingFirstStepSourceSummand Q K L M sites y E A S = fun _ => 0 := by
      funext i
      simp [hmsosMovingFirstStepSourceSummand, hS]
    rw [hzero, movingFirstStepSignedSourcePartAt, ite_eq_right hS]
    exact hasSum_zero

/-- Read the common pressure, spatial exponents and row masses on
the selected physical first step. The finitely supported sources use
the unit first-step degree weight (Theorem 5.13 [`thm:bulk-first-step`]; §5.5.1 [`sec:bulk-sources`]). -/
private theorem hmsosSampledFirstStepSpatialUniformInputs_of_pressureMargin
    {U : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep U cap extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters) (hs : MP.s₀ = S.s) (hb : MP.bStar = S.b.val)
    {p : ℝ} (hp : 0 < p) (hfloor : ∀ w : U, p ≤ freeDimerPressure w.val.toLiquidHoneycombWeights)
    (hcost : firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * 1) *
      Real.sqrt S.constants.scale ≤ p / 32) :
    let K (w : U) := S.familyAt w MP.s₀ MP.bStar hs.symm hb.symm
    let e := min S.constants.rowExponent S.constants.externalExponent
    let cost := firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * 1)
    CoefficientRgFirstStepSpatialUniformInputs (fun _ : U => S.constants)
      (fun w => freeDimerPressure (K w).weights) 1 p S.constants.scale S.constants.ordinaryMass
      cost e S.constants.externalMass S.constants.rowMass := by
  intro K e cost
  have hweights (w : U) : (K w).weights = w.val.toLiquidHoneycombWeights := by
    have hk : ∀ (s : {x : ℝ // 0 < x}) (b : ℝ)
        (hs' : (S.exactZero w).s₀ = s) (hb' : (S.exactZero w).bStar = b),
        (cast (congrArg₂ (fun (s' : {x : ℝ // 0 < x}) b' =>
          FirstStepFamilyData (DressedSourceParameter s'.val b') S.constants) hs' hb')
          (S.family w)).weights = w.val.toLiquidHoneycombWeights := by
      intro s b hs' hb'
      subst s b
      simpa only [cast_eq] using S.weights_eq w
    exact hk _ _ ((S.s_eq w).trans hs.symm) ((S.b_eq w).trans hb.symm)
  exact ⟨⟨by positivity, hp, S.constants.scale_pos, hcost, fun w => hweights w ▸ hfloor w,
        fun _ => rfl, fun _ => le_rfl, fun _ => le_rfl⟩,
      zero_le_one, lt_min S.constants.rowExponent_pos S.constants.externalExponent_pos,
      fun _ => min_le_left _ _, fun _ => min_le_right _ _, fun _ => le_rfl, fun _ => le_rfl⟩

/-- The physical ultraviolet Taylor series on the selected first step
has a common radius and a pointwise stretched-exponential bound. The
outer scale is the scale of the sampled member used by the law
(the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem hmsosSampledBulkUltravioletTaylor_of_pressureMargin_and_externalInputs
    [LinearOrder FieldOccurrence]
    (F : TemperatureIndexedFamily (ℝ × ℝ))
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {U : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep U cap extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters) (hs : MP.s₀ = S.s) (hb : MP.bStar = S.b.val)
    {p : ℝ} (hp : 0 < p) (hfloor : ∀ w : U, p ≤ freeDimerPressure w.val.toLiquidHoneycombWeights)
    (hcost : firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * 1) *
      Real.sqrt S.constants.scale ≤ p / 32) :
    ∃ C c R : ℝ, 0 < C ∧ 0 < c ∧ 0 < R ∧
      ∀ᶠ β : ℝ in atTop,
        ∀ (hβ : β ∈ (F.slice β).betaRange) ξ (hξ : ξ ∈ (F.slice β).parameterRange)
          (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
          (w : U) (y : DressedSourceParameter MP.s₀.val MP.bStar)
          (L : ℕ+) (M : Dimers.PlaneHoneycombMatching),
        let K := S.familyAt w MP.s₀ MP.bStar hs.symm hb.symm
        let kernel := movingFirstStepBulkKernel Q K L M S.sites y
        (∀ E, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (coefficientRgFirstStepUltravioletSource kernel E)
          p 0 (ENNReal.ofReal R)) ∧
        ∀ (m : ℕ) (e : Fin m → CoefficientRgEdge),
          ‖coefficientRgSourceTupleReadout (coefficientRgFirstStepUltravioletSource kernel) e‖ ≤
            C ^ m * Real.exp (-c * Real.sqrt (MP.s₀.val * coefficientRgEdgeTupleDiameter e)) := by
  let K (w : U) := S.familyAt w MP.s₀ MP.bStar hs.symm hb.symm
  have hInputs := hmsosSampledFirstStepSpatialUniformInputs_of_pressureMargin S MP hs hb hp hfloor hcost
  obtain ⟨C, c, R, hC, hc, hR, he⟩ :=
    movingFirstStepBulkKernel_ultravioletTaylor_slice_uniform_of_inputs_and_externalInputs
      hexistence hparity K F MP.s₀.property hInputs
  refine ⟨C, c, R, hC, hc, hR, ?_⟩
  filter_upwards [he] with β hβ
  exact fun hb' ξ hξ Q w y L M => hβ hb' ξ hξ Q w y L M S.sites

/-- The finite-carrier ultraviolet readout has one source radius on the
selected compact first step. The pressure and spatial reserves precede
temperature, weights, certificates and source support. The reindexed
family is exactly the one in the sampled member tie
(Theorem 5.13 [`thm:bulk-first-step`]; Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem hmsosSampledBulkSourceSummands_of_pressureMargin_and_externalInputs
    [LinearOrder FieldOccurrence]
    (F : TemperatureIndexedFamily (ℝ × ℝ))
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {U : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep U cap extExponent extBound)
    (MP : CoefficientRgMatchedFlowParameters) (hs : MP.s₀ = S.s) (hb : MP.bStar = S.b.val)
    {p : ℝ} (hp : 0 < p) (hfloor : ∀ w : U, p ≤ freeDimerPressure w.val.toLiquidHoneycombWeights)
    (hcost : firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * 1) *
      Real.sqrt S.constants.scale ≤ p / 32) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ β : ℝ in Filter.atTop,
      ∀ (hβ : β ∈ (F.slice β).betaRange) ξ (hξ : ξ ∈ (F.slice β).parameterRange)
        (Q Q₀ : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
        (w : U) (y : DressedSourceParameter MP.s₀.val MP.bStar)
        (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
        (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E),
      ‖A‖ < R → ∀ V : Finset FieldOccurrence,
        let K := S.familyAt w MP.s₀ MP.bStar hs.symm hb.symm
        HasSum (hmsosMovingFirstStepSourceSummand Q K L M S.sites y E A V)
          (coefficientRgFirstStepSourcePart (movingFirstStepBulkKernel Q₀ K L M S.sites y) A V) := by
  let K (w : U) := S.familyAt w MP.s₀ MP.bStar hs.symm hb.symm
  have hInputs := hmsosSampledFirstStepSpatialUniformInputs_of_pressureMargin S MP hs hb hp hfloor hcost
  obtain ⟨u, a, R, hu, ha, _, _, hR, _, L₀, M₀, B₀, hB₀, hcrit⟩ :=
    coefficientRgSourceCombinedSpatial_slice_uniform_of_inputs_and_externalInputs
      hexistence hparity K F hInputs
  refine ⟨R, hR, ?_⟩
  filter_upwards [hcrit] with β hβcrit
  intro hβ ξ hξ Q Q₀ w y L M E A hA V
  rw [← splitCertificate_eq Q Q₀]
  obtain ⟨G, B, hgram, _⟩ := firstStepFamily_uniformGram (K w).covariance (K w).weights u hu y
  obtain ⟨hdet, hroot⟩ := hβcrit hβ ξ hξ Q w y G B hgram (fun _ => 1) (fun _ => by simp)
  have hsum := movingFirstStepSourceDoubleSummable_of_finiteCarrierCriterion
    Q (K w) L₀ L (M₀ w) M S.sites y E ha.le hB₀ G B hgram hdet
    (hroot E (fun edge => ∑ e : E, if torusFirstStepSourceEdge e.val = edge then (R : ℂ) else 0)
      (fun e => if h : e ∈ E then (R : ℂ) else 0)
      (fun e => movingSource_edgeSource_real_norm_le E hR.le e)
      (fun e he => by simp [he, abs_of_pos hR]))
  exact hmsosMovingFirstStepSourceSummand_hasSum_of_doubleSummable Q (K w) L M S.sites
    y E R hsum A (fun e => (norm_le_pi_norm A e).trans_lt hA) V

end TiltedIsing.Impl.Transfer

end
