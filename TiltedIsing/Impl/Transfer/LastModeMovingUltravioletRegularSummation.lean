-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularPhysicalRow
public import TiltedIsing.Impl.Transfer.WitnessMovingInsertionTreeBound

/-! # The signed ultraviolet comparison after summing regular cumulants -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal Topology

private theorem lastMode_weightedTsumError_le {I U : Type*} [Fintype U]
    (f g : I → U → ℂ) (W : U → ℝ) (hW : ∀ U, 0 ≤ W U)
    (hf : ∀ U, Summable (fun i => f i U))
    (hfin : (∑' i, ENNReal.ofReal (∑ U, W U * ‖f i U - g i U‖)) ≠ ⊤) :
    (ENNReal.ofReal (∑ U, W U * ‖(∑' i, f i U) - (∑' i, g i U)‖) ≤
      ∑' i, ENNReal.ofReal (∑ U, W U * ‖f i U - g i U‖)) ∧
    (∀ U, 0 < W U → Summable (fun i => g i U)) := by
  have hrearrange : (∑' i, ENNReal.ofReal (∑ U, W U * ‖f i U - g i U‖)) =
      ∑ U, ∑' i, ENNReal.ofReal (W U * ‖f i U - g i U‖) := by
    simp only [ENNReal.ofReal_sum_of_nonneg (fun U _ => mul_nonneg (hW U) (norm_nonneg _))]
    exact Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)
  rw [hrearrange] at hfin ⊢
  have hsum (U : U) (hpos : 0 < W U) : Summable (fun i => ‖f i U - g i U‖) := by
    have hmass : (∑' i, ENNReal.ofReal (W U * ‖f i U - g i U‖)) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (Finset.single_le_sum
        (f := fun u => ∑' i, ENNReal.ofReal (W u * ‖f i u - g i u‖))
        (fun _ _ => bot_le) (Finset.mem_univ U))
    have hfinite : (∑' i, ENNReal.ofReal ‖f i U - g i U‖) ≠ ⊤ := by
      intro h
      rw [show (∑' i, ENNReal.ofReal (W U * ‖f i U - g i U‖)) =
        ENNReal.ofReal (W U) * ∑' i, ENNReal.ofReal ‖f i U - g i U‖ by
          simp only [ENNReal.ofReal_mul (hW U), ENNReal.tsum_mul_left],
        h, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hpos)] at hmass
      exact hmass rfl
    simpa only [Function.comp_apply, ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.summable_toReal hfinite
  have hg (U : U) (hpos : 0 < W U) : Summable (fun i => g i U) :=
    ((hf U).sub (hsum U hpos).of_norm).congr (fun _ => sub_sub_cancel _ _)
  refine ⟨?_, hg⟩
  rw [ENNReal.ofReal_sum_of_nonneg (fun U _ => mul_nonneg (hW U) (norm_nonneg _))]
  apply Finset.sum_le_sum
  intro U _
  by_cases h : W U = 0
  · simp [h]
  have hpos : 0 < W U := lt_of_le_of_ne (hW _) (Ne.symm h)
  rw [← (hf U).tsum_sub (hg U hpos)]
  simp only [ENNReal.ofReal_mul (hW U), ofReal_norm, ENNReal.tsum_mul_left]
  exact mul_le_mul_of_nonneg_left enorm_tsum_le_tsum_enorm bot_le

/-- The absolute signed regular-series comparison at one temperature. -/
@[expose] def LastModeMovingRegularSummedPhysicalBound
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (β : ℝ) (F : DressedDispersionSourceFastFamily)
    {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁)
    (sites : ℕ ≃ HexCoord) (r : ℝ) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (a cD C c : ℝ) : Prop :=
    ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ A.tori)
      (cut : TorusFirstStepCutoff), cut.profile = firstParametersProfile →
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
      (member : ι),
    (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights →
    D.weights = cut.cutoff.weights →
    (∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement F z x) →
    C₁.scale = cut.cutoff.d.1 →
    (∀ k, D.externalMultiplier member k = firstStepFamilyPeriodicExternal
      cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k) →
    ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    WitnessMovingOrdinaryTupleSummable A β ξ hT F z cut y r out →
    let Γ := torusFirstStepModePeriodLattice T
    let V := Fintype.card (HexCoord ⧸ Γ)
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let weight (U : Finset (Fin (2 * d))) :=
      if 2 ≤ U.card then Real.exp (cD * Real.sqrt (lastModeOutputDiameter Γ x U)) else 0
    let Regular (m : ℕ) := {P : Fin (m + 1) → TorusFirstTreesSmallPattern A T //
      ∀ v, (rgTorusPatternSize (P v).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)}
    let p {m : ℕ} (P : Regular m) (v : Fin (m + 1)) : RGPlanarPattern :=
      A.planarLift T hT (P.val v).val (P.val v).property
    let hInj {m : ℕ} (P : Regular m) (v : Fin (m + 1)) :=
      torusFirstTrees_canonicalLift_injective A T hT (P.val v)
    let torus {m : ℕ} (P : Regular m) :=
      gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T F z y)
        (fun v => witnessOrdinaryCoef A β ξ hT cut.cutoff.weights y (P.val v).val •
          witnessPatternInput cut y r out (P.val v).val)
    let decay := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
    let bulk {m : ℕ} (P : Regular m) := lastMode_regularBulkFibreCoordinate
      Q L M (p P) (hInj P) y D member r out sites
    (V : ℝ≥0∞)⁻¹ * ENNReal.ofReal (∑ U, weight U *
      ‖(∑' m : ℕ, ∑' P : Regular m, (monomialBasis d).coord U (torus P) /
          ((m + 1).factorial : ℂ)) -
        (∑' m : ℕ, ∑' P : Regular m, bulk P U / ((m + 1).factorial : ℂ))‖) ≤
      ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay)

set_option backward.isDefEq.respectTransparency false in
/-- The summed regular signed error has a common temperature rate
over the moving families satisfying the shared fast bounds and pressure floor
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The numerical bounds are uniform in the recorded exterior cutoff. -/
theorem lastMode_movingUltraviolet_regularSummedPhysicalError_uniform_of_cutoffFloor
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₁ : FirstStepFamilyConstants)
    (a₀ C₀ Cfast : ℝ) (ha₀ : 0 < a₀) (hC₀ : 0 < C₀)
    (sites : ℕ ≃ HexCoord) (r : ℝ) (hr : 0 < r) :
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (a cD C c : ℝ),
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧
    ∀ᶠ β : ℝ in atTop,
      ∀ (F : DressedDispersionSourceFastFamily), LastModeMovingFastBounds F a₀ C₀ Cfast →
      ∀ {ι : Type*} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf),
      pressure ≤ freeDimerPressure D.weights → C₁.scale ≤ Cf.scale →
      Cf.ordinaryMass = C₁.ordinaryMass → Cf.rowExponent = C₁.rowExponent →
      Cf.rowMass = C₁.rowMass → Cf.externalExponent = C₁.externalExponent →
      Cf.externalMass = C₁.externalMass →
      r * lastMode_ultravioletExteriorCost Cf * Real.sqrt Cf.scale ≤ pressure / 128 →
      firstStepFamilyExternalCostConstant Cf (2 * Real.exp 1 * r) *
      Real.sqrt Cf.scale ≤ pressure / 32 →
      LastModeMovingRegularSummedPhysicalBound A β F D sites r L (matching D.weights) a cD C c := by
  obtain ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, herr⟩ :=
    lastMode_movingUltraviolet_regularPhysicalRowError_uniform_of_cutoffFloor
      A hexistence hparity pressure hp C₁ a₀ C₀ Cfast ha₀ hC₀ sites r hr
  refine ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, ?_⟩
  filter_upwards [herr] with β herr
  intro F hfast ι Cf D hpD hfloor hord hrowExp hrowMass hextExp hextMass hRegularCost hPlanarCost
  let M := matching D.weights
  intro hβ ξ hξ Q T hT cut hprofile y hy₀ hy₁ hy₂ z member hbare hw hf hd hm d out htuple
    Γ V x weight Regular p hInj torus decay bulk
  let I := Σ m : ℕ, Regular m
  let term (i : I) (U : Finset (Fin (2 * d))) :=
    (monomialBasis d).coord U (torus i.2) / ((i.1 + 1).factorial : ℂ)
  let reference (i : I) (U : Finset (Fin (2 * d))) :=
    bulk i.2 U / ((i.1 + 1).factorial : ℂ)
  let emb (i : I) : FirstTreeInputTupleIndex (RGTorusPattern T) :=
    ⟨i.1, fun j => (i.2.val j).val⟩
  have hinj : Function.Injective emb := by
    rintro ⟨n, P⟩ ⟨m, R⟩ he
    have hnm : n = m := congrArg Sigma.fst he
    subst m
    apply congrArg (Sigma.mk n)
    apply Subtype.ext
    funext j
    apply Subtype.ext
    exact congrFun (eq_of_heq (Sigma.mk.inj_iff.mp he).2) j
  have hs (U : Finset (Fin (2 * d))) : Summable (fun i => term i U) :=
    ((htuple U).comp_injective hinj).of_norm
  let mass i := ENNReal.ofReal (∑ U, weight U * ‖term i U - reference i U‖)
  have hmass (i : I) : mass i =
      ENNReal.ofReal (∑ U, weight U * ‖(monomialBasis d).coord U (torus i.2) - bulk i.2 U‖) /
        ((i.1 + 1).factorial : ℝ≥0∞) := by
    unfold mass
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro U _
    dsimp only [term, reference]
    rw [← sub_div, norm_div, Complex.norm_natCast, mul_div_assoc]
  have htotal : (V : ℝ≥0∞)⁻¹ * (∑' i, mass i) ≤
      ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay) := by
    rw [ENNReal.tsum_sigma']
    simpa only [hmass] using
      herr F hfast D hpD hfloor hord hrowExp hrowMass hextExp hextMass hRegularCost hPlanarCost hβ ξ hξ Q T hT cut hprofile y hy₀ hy₁ hy₂ z member hbare hw hf hd hm out out.injective
  have hV : (V : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hfin : (∑' i, mass i) ≠ ⊤ := by
    intro he
    rw [he, ENNReal.mul_top hV] at htotal
    exact ENNReal.ofReal_ne_top (top_le_iff.mp htotal)
  have hW (U : Finset (Fin (2 * d))) : 0 ≤ weight U := by
    dsimp only [weight]
    split_ifs <;> positivity
  have hreg U : (∑' i : I, term i U) = ∑' m : ℕ, ∑' P : Regular m, term ⟨m, P⟩ U :=
    (hs U).tsum_sigma
  obtain ⟨herrMass, hsumBulk⟩ := lastMode_weightedTsumError_le term reference weight hW hs hfin
  have hbulk U (hU : 2 ≤ U.card) :
      (∑' i : I, reference i U) = ∑' m : ℕ, ∑' P : Regular m, reference ⟨m, P⟩ U := by
    have hwpos : 0 < weight U := by dsimp only [weight]; rw [ite_eq_left hU]; positivity
    exact (hsumBulk U hwpos).tsum_sigma
  have heq : (∑ U, weight U * ‖(∑' m : ℕ, ∑' P : Regular m, term ⟨m, P⟩ U) -
      (∑' m : ℕ, ∑' P : Regular m, reference ⟨m, P⟩ U)‖) =
      ∑ U, weight U * ‖(∑' i, term i U) - (∑' i, reference i U)‖ := by
    apply Finset.sum_congr rfl
    intro U _
    by_cases h : 2 ≤ U.card
    · rw [hreg U, hbulk U h]
    · simp [weight, h]
  refine le_trans ?_ htotal
  change (V : ℝ≥0∞)⁻¹ * ENNReal.ofReal (∑ U, weight U * ‖(∑' m, ∑' P : Regular m,
    term ⟨m, P⟩ U) - (∑' m, ∑' P : Regular m, reference ⟨m, P⟩ U)‖) ≤ _
  rw [heq]
  exact mul_le_mul_of_nonneg_left herrMass bot_le

set_option backward.isDefEq.respectTransparency false in
/-- The summed regular signed error has a common temperature rate
over the moving families satisfying the shared fast bounds and pressure floor
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltraviolet_regularSummedPhysicalError_uniform_of_fastBounds
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₁ : FirstStepFamilyConstants)
    (a₀ C₀ Cfast : ℝ) (ha₀ : 0 < a₀) (hC₀ : 0 < C₀)
    (sites : ℕ ≃ HexCoord) (r : ℝ) (hr : 0 < r)
    (hRegularCost : r * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤ pressure / 128)
    (hPlanarCost : firstStepFamilyExternalCostConstant C₁ (2 * Real.exp 1 * r) *
      Real.sqrt C₁.scale ≤ pressure / 32) :
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (a cD C c : ℝ),
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧
    ∀ᶠ β : ℝ in atTop,
      ∀ (F : DressedDispersionSourceFastFamily), LastModeMovingFastBounds F a₀ C₀ Cfast →
      ∀ {ι : Type*} (D : FirstStepFamilyData ι C₁), pressure ≤ freeDimerPressure D.weights →
      LastModeMovingRegularSummedPhysicalBound A β F D sites r L (matching D.weights) a cD C c := by
  obtain ⟨L, M, a, cD, C, c, ha, hcD, hC, hc, H⟩ :=
    lastMode_movingUltraviolet_regularSummedPhysicalError_uniform_of_cutoffFloor
      A hexistence hparity pressure hp C₁ a₀ C₀ Cfast ha₀ hC₀ sites r hr
  exact ⟨L, M, a, cD, C, c, ha, hcD, hC, hc,
    H.mono fun _ H F hF _ D hpD =>
      H F hF D hpD le_rfl rfl rfl rfl rfl rfl hRegularCost hPlanarCost⟩

/-- At the common representative radius, summing the regular moving
cumulants preserves the physical bulk-fibre comparison. The summability
of the signed planar approximation follows from the torus series and
the absolute comparison, at each positive-degree support
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltraviolet_regularSummedPhysicalError_of_matchedMember
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (F : DressedDispersionSourceFastFamily)
    {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁)
    (sites : ℕ ≃ HexCoord) (r : ℝ) (hr : 0 < r)
    (hRegularCost : r * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤
      freeDimerPressure D.weights / 128)
    (hPlanarCost : firstStepFamilyExternalCostConstant C₁ (2 * Real.exp 1 * r) *
      Real.sqrt C₁.scale ≤ freeDimerPressure D.weights / 32) :
    ∃ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (a cD C c : ℝ),
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧
    ∀ᶠ β : ℝ in atTop,
      LastModeMovingRegularSummedPhysicalBound A β F D sites r L M a cD C c := by
  obtain ⟨a₀, C₀, Cfast, hfast⟩ := lastMode_movingFastBounds F
  obtain ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, hbound⟩ :=
    lastMode_movingUltraviolet_regularSummedPhysicalError_uniform_of_fastBounds A hexistence hparity
      (freeDimerPressure D.weights) (fatPatternPositivePressure D.weights).2 C₁
      a₀ C₀ Cfast hfast.exponent_pos hfast.column_pos sites r hr hRegularCost hPlanarCost
  exact ⟨L, matching D.weights, a, cD, C, c, ha, hcD, hC, hc,
    hbound.mono fun _ h => h F hfast D le_rfl⟩

end TiltedIsing.Impl.Transfer
