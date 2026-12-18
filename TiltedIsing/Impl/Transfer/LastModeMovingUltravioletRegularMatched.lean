-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarLabelError
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularChartComparison
import Mathlib.Tactic

/-! # The regular ultraviolet comparison on the matched moving family -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal Topology

/-- The signed, diameter-weighted regular chart comparison at one temperature.
The planar labels use the same fast kernel, external multiplier and cutoff
scale as the physical torus cumulants. -/
@[expose] def LastModeMovingRegularChartBound
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (β : ℝ)
    (F : DressedDispersionSourceFastFamily)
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
    ∀ {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)), Function.Injective out →
    let Γ := torusFirstStepModePeriodLattice T
    let V := Fintype.card (HexCoord ⧸ Γ)
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let weight (U : Finset (Fin (2 * d))) :=
      if 2 ≤ U.card then Real.exp (cD * Real.sqrt (lastModeOutputDiameter Γ x U)) else 0
    let Regular (m : ℕ) := {P : Fin (m + 1) → TorusFirstTreesSmallPattern A T //
      ∀ v, (rgTorusPatternSize (P v).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)}
    let p {m : ℕ} (P : Regular m) (b : Fin (m + 1) → Bool) (v : Fin (m + 1)) :
        FirstTreeCanonicalInput :=
      (A.planarLift T hT (P.val v).val (P.val v).property, b v)
    let torus {m : ℕ} (P : Regular m) :=
      gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T F z y)
        (fun v => witnessOrdinaryCoef A β ξ hT cut.cutoff.weights y (P.val v).val •
          witnessPatternInput cut y r out (P.val v).val)
    let decay := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
    (∀ m (P : Regular m) b v,
      firstTreeCanonicalInputCoefficient Q D.weights (fun _ => 1) (p P b v) ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L M (p P b v)).2.2 D.weights).det ≠ 0) ∧
    ∃ planar : ∀ m, Regular m → (Fin (m + 1) → Bool) → Finset (Fin (2 * d)) → ℂ,
      (∀ m P b, LastModeMovingPlanarLabelCoefficient Q L M (p P b) cut y D member r out sites
        (planar m P b)) ∧
      (V : ℝ≥0∞)⁻¹ * (∑' m : ℕ, ∑' P : Regular m,
        ENNReal.ofReal (∑ U, weight U * ‖(monomialBasis d).coord U (torus P) -
          ∑ b, planar m P b U‖) / ((m + 1).factorial : ℝ≥0∞)) ≤
        ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay)

/-- The regular chart comparison with a shared pressure floor, fast bounds
and exterior radius. The numerical rates and the packing rule are fixed
before the physical weight and the moving fast family (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The numerical bounds are uniform in the recorded exterior cutoff. -/
theorem lastMode_movingUltraviolet_regularChartError_uniform_of_cutoffFloor
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₁ : FirstStepFamilyConstants)
    (a₀ C₀ Cfast : ℝ) (ha₀ : 0 < a₀) (hC₀ : 0 < C₀)
    (sites : ℕ ≃ HexCoord) (r : ℝ) (hr : 0 < r)
    :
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
      LastModeMovingRegularChartBound A β F D sites r L (matching D.weights) a cD C c := by
  let c₀ := Real.sqrt (pressure / 16)
  have hc₀ : 0 < c₀ := Real.sqrt_pos.2 (by positivity)
  let ε := pressure / 128
  have hε : 0 < ε := by unfold ε; positivity
  let Cg := 3 * (Cfast + 1)
  let a := min a₀ (min (C₁.rowExponent / 4) ε)
  let cD := min (C₁.rowExponent / 4) (min (C₁.externalExponent / 2) ε)
  have ha : 0 < a := lt_min ha₀ (lt_min (by have := C₁.rowExponent_pos; positivity) hε)
  have hcD : 0 < cD := lt_min (by have := C₁.rowExponent_pos; positivity)
    (lt_min (by have := C₁.externalExponent_pos; positivity) hε)
  have ha₀' : a ≤ a₀ := min_le_left _ _
  have hac : a ≤ C₁.rowExponent / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hcDa : cD ≤ C₁.rowExponent / 4 := min_le_left _ _
  have hcDe : cD ≤ C₁.externalExponent / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have haε : a ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  have hcDε : cD ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  let B₀ := max 1 (max (3 * C₁.ordinaryMass) Cg / c₀) + lastMode_ultravioletBoundaryCost C₁ r
  have hB₀ : 1 ≤ B₀ := (le_max_left _ _).trans (le_add_of_nonneg_right (by
    unfold lastMode_ultravioletBoundaryCost lastMode_ultravioletExteriorCost
    positivity [C₁.externalMass_pos]))
  let H := C₀ * (2 / ε ^ 2)
  let reserve := 2 * a + ε + 2 * cD + 2 * ε
  have hH : 0 < H := by unfold H; positivity
  have hres : reserve ≤ pressure / 16 := by dsimp [reserve, ε] at *; linarith
  obtain ⟨L, matching, C, c, hC, hc, hchart⟩ :=
    lastMode_movingUltraviolet_regularChartError_uniform_of_labelComparisons_and_rowMass A hexistence hparity
      pressure hp C₁.rowMass C₁.rowMass_pos B₀ hB₀
  refine ⟨L, matching, a, cD, H * C, c, ha, hcD, mul_pos hH hC, hc, ?_⟩
  filter_upwards [hchart] with β hchart
  intro F hfast ι Cf D hpD hfloor hord hrowExp hrowMass hextExp hextMass hcost
  let M := matching D.weights
  have hlabel := lastMode_movingCanonicalCumulant_diameterWeightedLabelError_of_fastBounds
    F hfast D ε r hε hr hcost
  intro hβ ξ hξ Q T hT cut hprofile y hy₀ hy₁ hy₂ z member hbare hw hf hd hm d out hout
    Γ V x weight Regular p torus decay
  obtain ⟨hdet, hsupport, hcompare⟩ :=
    hchart hβ ξ hξ Q F D hrowMass.le hpD T hT cut y hy₀ hy₁ hy₂ z r a cD H reserve hH.le hres out
  have hsmall {m : ℕ} (P : Regular m) (b : Fin (m + 1) → Bool) (v : Fin (m + 1)) :
      (rgPlanarPatternSize (p P b v).1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ) := by
    change (rgPlanarPatternSize (A.planarLift T hT (P.val v).val (P.val v).property) : ℝ) < _
    rw [← A.planarLift_size T hT (P.val v).val (P.val v).property]
    exact P.property v
  constructor
  · intro m P b v hv
    have hone := (hchart hβ ξ hξ Q F D hrowMass.le hpD T hT cut (fun _ => 1) rfl (norm_one) (norm_one)
      z r a cD H reserve hH.le hres out).1 m P b v
    have hd := hone (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hv)
    have hnorm := lastMode_movingVacuum_canonicalPatch_det_norm A hT L M (p P b v)
      (torusFirstTrees_canonicalLift_injective A T hT (P.val v)) (hsmall P b v)
      D.weights (fun _ => 1) rfl norm_one norm_one
    exact norm_pos_iff.mp (hnorm ▸ norm_pos_iff.mpr hd)
  have hlocal (m : ℕ) (P : Regular m) (b : Fin (m + 1) → Bool) := by
    let hi := fun v => torusFirstTrees_canonicalLift_injective A T hT (P.val v)
    exact hlabel a cD ha ha₀' hcD.le A hT Q L M (p P b) hi (hsmall P b) cut hprofile
      y hy₀ hy₁ hy₂ z hbare member hw hf hd hm (by rw [hrowExp]; linarith only [hac, hcDa])
      (by rw [hextExp]; linarith only [hcDe]) c₀ ε hc₀ hε
      out hout sites (by simpa only [hw] using hdet m P b)
  let planar (m : ℕ) (P : Regular m) (b : Fin (m + 1) → Bool) := (hlocal m P b).choose
  refine ⟨planar, fun m P b => (hlocal m P b).choose_spec.1, hcompare planar ?_⟩
  intro m P b
  let q (v : Fin (m + 1)) := p P b v
  let hi (v : Fin (m + 1)) := torusFirstTrees_canonicalLift_injective A T hT (P.val v)
  let patch (v : Fin (m + 1)) := (firstTreeCanonicalInputData L M (q v)).2.2
  let matrix (w : LiquidHoneycombWeights) (v : Fin (m + 1)) :=
    rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (q v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T w y)
  let coef (w : LiquidHoneycombWeights) (v : Fin (m + 1)) :=
    (-1 : ℂ) ^ rgPlanarPatternSize (q v).1 * firstTreeCanonicalInputCoefficient Q w y (q v)
  let cov := witnessMovingPhysicalSiteCovariance T F z y
  let term (inp : Fin (m + 1) → RGTorusPattern T) :=
    gaussianCovarianceJointCumulant cov
      (fun v => torusFirstTreesPhysicalSiteInput cut y (r / Real.sqrt cut.cutoff.d.1)
        (r * Real.sqrt cut.cutoff.d.1) out (inp v) (coef cut.cutoff.weights v))
  let mode (v : QuotientHexVertex (rgPeriodLattice T.basis)) : QuotientHexVertex Γ :=
    (torusFirstStepModeQuotientEquiv T (-v.1), v.2)
  let supp (v : Fin (m + 1)) := (rgTorusPatternSupport (P.val v).val).image mode
  let edge u v := 2 * lastMode_movingVacuumSupportEdge D Γ u v
  let trees (support : Fin (m + 1) → Finset (QuotientHexVertex Γ)) :=
    ∑ S : {S : Finset (ForestPair (Fin (m + 1))) // S ∈ wickSpanningTrees},
      ∏ j : Fin m, firstTreeSupportEdge edge
        (support (firstTreeLabelledParent S j)) (support j.succ)
  let size (w : LiquidHoneycombWeights) (B : ℝ) := ENNReal.ofReal (∏ v,
    lastMode_movingVacuumNodeBudget (patch v) (coef w v) (matrix w v).det c₀ B reserve)
  let Bactual := max 1 (max (3 * Cf.ordinaryMass) Cg / c₀) + lastMode_ultravioletBoundaryCost Cf r
  let mass (X : Algebra d) := ENNReal.ofReal (∑ U, weight U *
    ‖(monomialBasis d).coord U X - planar m P b U‖)
  let rate := ENNReal.ofReal (H * decay)
  change mass (term (fun v => (P.val v).val)) ≤ rate * (size D.weights B₀ * trees supp)
  have h : mass (term (fun v => torusFirstTrees_projectPlanarPattern T (q v).1 (hi v))) ≤
      rate * (size cut.cutoff.weights Bactual * trees (fun v => (firstTreePatchSupport (patch v)).image
        (quotientHex Γ))) := (hlocal m P b).choose_spec.2
  have hproject : (fun v => torusFirstTrees_projectPlanarPattern T (q v).1 (hi v)) =
      (fun v => (P.val v).val) :=
    funext fun v => torusFirstTrees_project_canonicalLift A T hT (P.val v)
  have hsupp : (fun v => (firstTreePatchSupport (patch v)).image (quotientHex Γ)) = supp :=
    funext (hsupport m P b)
  rw [hproject, hsupp, ← hw] at h
  refine h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le) bot_le)
  have hboundary : lastMode_ultravioletBoundaryCost Cf r ≤ lastMode_ultravioletBoundaryCost C₁ r := by
    unfold lastMode_ultravioletBoundaryCost lastMode_ultravioletExteriorCost
    rw [hextExp, hextMass]
    exact div_le_div_of_nonneg_left (by positivity [C₁.externalMass_pos])
      (Real.sqrt_pos.2 C₁.scale_pos) (Real.sqrt_le_sqrt hfloor)
  have hslot : Bactual ≤ B₀ := by
    dsimp only [Bactual, B₀]
    rw [hord]
    exact add_le_add le_rfl hboundary
  have hboundary₀ : 0 ≤ lastMode_ultravioletBoundaryCost Cf r := by
    unfold lastMode_ultravioletBoundaryCost lastMode_ultravioletExteriorCost
    positivity [Cf.externalMass_pos, Cf.scale_pos]
  have hBactual : 0 ≤ Bactual :=
    (zero_le_one.trans (le_max_left _ _)).trans (le_add_of_nonneg_right hboundary₀)
  apply Finset.prod_le_prod₀
  · intro v _
    exact lastMode_movingVacuumNodeBudget_nonneg _ _ _ _ _ _ hBactual
  · intro v _
    unfold lastMode_movingVacuumNodeBudget
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) (norm_nonneg _)) (Real.exp_nonneg _)
    apply Finset.prod_le_prod₀
    · intro l _
      split_ifs
      · exact zero_le_one
      · exact hBactual
    · intro l _
      split_ifs
      · exact le_rfl
      · exact hslot

/-- The regular chart comparison with a shared pressure floor, fast bounds
and exterior radius. The numerical rates and the packing rule are fixed
before the physical weight and the moving fast family (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltraviolet_regularChartError_uniform_of_fastBounds
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₁ : FirstStepFamilyConstants)
    (a₀ C₀ Cfast : ℝ) (ha₀ : 0 < a₀) (hC₀ : 0 < C₀)
    (sites : ℕ ≃ HexCoord) (r : ℝ) (hr : 0 < r)
    (hcost : r * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤ pressure / 128) :
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (a cD C c : ℝ),
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧
    ∀ᶠ β : ℝ in atTop,
      ∀ (F : DressedDispersionSourceFastFamily), LastModeMovingFastBounds F a₀ C₀ Cfast →
      ∀ {ι : Type*} (D : FirstStepFamilyData ι C₁), pressure ≤ freeDimerPressure D.weights →
      LastModeMovingRegularChartBound A β F D sites r L (matching D.weights) a cD C c := by
  obtain ⟨L, M, a, cD, C, c, ha, hcD, hC, hc, H⟩ :=
    lastMode_movingUltraviolet_regularChartError_uniform_of_cutoffFloor
      A hexistence hparity pressure hp C₁ a₀ C₀ Cfast ha₀ hC₀ sites r hr
  exact ⟨L, M, a, cD, C, c, ha, hcD, hC, hc,
    H.mono fun _ H F hF _ D hpD => H F hF D hpD le_rfl rfl rfl rfl rfl rfl hcost⟩

/-- At the matched moving cutoff, the regular part of the torus Taylor
series differs from the signed planar BBF coefficients by the product
of the temperature and finite-size rates (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltraviolet_regularChartError_of_matchedMember
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (F : DressedDispersionSourceFastFamily)
    {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁)
    (sites : ℕ ≃ HexCoord) (r : ℝ) (hr : 0 < r)
    (hcost : r * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤
      freeDimerPressure D.weights / 128) :
    ∃ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (a cD C c : ℝ),
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧
    ∀ᶠ β : ℝ in atTop,
      LastModeMovingRegularChartBound A β F D sites r L M a cD C c := by
  obtain ⟨a₀, C₀, Cfast, hfast⟩ := lastMode_movingFastBounds F
  obtain ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, hbound⟩ :=
    lastMode_movingUltraviolet_regularChartError_uniform_of_fastBounds A hexistence hparity
      (freeDimerPressure D.weights) (fatPatternPositivePressure D.weights).2 C₁
      a₀ C₀ Cfast hfast.exponent_pos hfast.column_pos sites r hr hcost
  exact ⟨L, matching D.weights, a, cD, C, c, ha, hcD, hC, hc,
    hbound.mono fun _ h => h F hfast D le_rfl⟩

end TiltedIsing.Impl.Transfer
