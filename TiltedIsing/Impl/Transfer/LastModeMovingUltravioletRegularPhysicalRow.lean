-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletProjectedFibre
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOutputCollision
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularMatched
import TiltedIsing.Impl.RG.TorusFirstStepImageBulkMass
import Mathlib.Tactic

/-! # The regular moving ultraviolet error against signed physical bulk fibres -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal Topology

/-- A positive-degree support coordinate of one regular periodized planar
tuple. The output word fixes the first site and its sign. The bulk fibre
is indexed by the quotient tuple in those relative coordinates
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def lastMode_regularBulkFibreCoordinate
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (cert : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {T : RGTorusShape} {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (p : Fin (m + 1) → RGPlanarPattern)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v) : Set HexVertex))
    (y : Fin 3 → ℂ) {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁)
    (a₁ : ι) (r : ℝ) {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (sites : ℕ ≃ HexCoord) (U : Finset (Fin (2 * d))) : ℂ :=
  if hU₂ : 2 ≤ U.card then
    let n := U.card - 2
    let hU : U.card = n + 2 := by omega
    let Γ := rgPeriodLattice T.basis
    let pin : Fin U.card := ⟨0, by omega⟩
    let en : Fin U.card ≃ U :=
      (finCongr (Fintype.card_coe U).symm).trans (Fintype.equivFin U).symm
    let gT (j : Fin U.card) := (en j).val
    let colour (j : Fin U.card) := (out (gT j)).2
    let pos (j : Fin U.card) := (out (gT j)).1
    let root := pos pin
    let tail (j : Fin (n + 1)) := pos (finCongr hU.symm j.succ)
    let col := colour ∘ finCongr hU.symm
    let E := lastModeUltravioletRelativeOutputLifts Γ root tail
    let row : TorusFirstStepImageRow Γ n := (col, fun j => tail j - root)
    let offset := ∏ j, torusFirstStepImageTwist T y n col j (E ⟨0, rfl⟩ j)
    let phase := ∏ j, torusFirstStepImageVertexPhase y (infraredTorusImageEquiv Γ (pos j, 0), colour j)
    let sign := (monomialBasis d).coord U
      (ExteriorAlgebra.ιMulti ℂ U.card (fun j => Pi.single (gT j) 1))
    let rootRep := infraredTorusImageEquiv Γ (root, 0)
    let P v := torusFirstTrees_projectPlanarPattern T (firstBulkTranslatePattern (-rootRep) (p v))
      (lastMode_bulkTranslatePattern_quotient_inj (-rootRep) (p v) (hi v))
    let projected : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :=
      ⟨m, fun v => .inl (P v)⟩
    let f := lastMode_movingBulkRowTerm cert L M D a₁ r sites T y n row
    offset⁻¹ * ((phase⁻¹ * sign * ((m + 1).factorial : ℂ)) *
      ∑' x : (Fin (n + 1) → Γ) ×
          {i : FirstTreeInputTupleIndex FirstTreeCanonicalInput //
            ∃ h, torusFirstStepCanonicalTupleProject T i h = projected},
        f (x.1, x.2.val))
  else 0

/-- The regular moving torus cumulants compared with the actual signed
periodized planar fibres at one temperature (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] def LastModeMovingRegularPhysicalRowBound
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
    ∀ {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)), Function.Injective out →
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
    (V : ℝ≥0∞)⁻¹ * (∑' m : ℕ, ∑' P : Regular m,
      ENNReal.ofReal (∑ U, weight U * ‖(monomialBasis d).coord U (torus P) -
        lastMode_regularBulkFibreCoordinate Q L M (p P) (hInj P) y D member r out sites U‖) /
        ((m + 1).factorial : ℝ≥0∞)) ≤
      ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay)

set_option backward.isDefEq.respectTransparency false in
/-- The regular signed bulk-fibre error has one rate and temperature
threshold for all first-step data and fast families satisfying the
common pressure and row bounds (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The numerical bounds are uniform in the recorded exterior cutoff. -/
theorem lastMode_movingUltraviolet_regularPhysicalRowError_uniform_of_cutoffFloor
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
      LastModeMovingRegularPhysicalRowBound A β F D sites r L (matching D.weights) a cD C c := by
  obtain ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, hregular⟩ :=
    lastMode_movingUltraviolet_regularChartError_uniform_of_cutoffFloor A hexistence hparity
      pressure hp C₁ a₀ C₀ Cfast ha₀ hC₀ sites r hr
  obtain ⟨_, _, _, _, _, _, hbulk⟩ :=
    lastMode_movingPhysicalBulkRow_outputCollisionTail_uniform_of_cutoffFloor
      A hexistence hparity pressure hp C₁ r hr.le
  refine ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, ?_⟩
  filter_upwards [hregular, hbulk] with β hregular hbulk
  intro F hfast ι Cf D hpD hfloor hord hrowExp hrowMass hextExp hextMass hRegularCost hPlanarCost
  let M := matching D.weights
  intro hβ ξ hξ Q T hT cut hprofile y hy₀ hy₁ hy₂ z member hbare hw hf hd hm d out hout
    Γ V x weight Regular p hInj torus decay
  obtain ⟨hdet, planar, hplanar, herr⟩ :=
    hregular F hfast D hpD hfloor hord hrowExp hrowMass hextExp hextMass hRegularCost hβ ξ hξ Q T hT cut hprofile y hy₀ hy₁ hy₂ z member hbare hw hf hd hm out hout
  have hsum := (hbulk L M hβ ξ hξ Q D hpD hfloor hord hrowExp hrowMass hextExp hextMass hPlanarCost member sites T hT y).1
  refine le_trans (le_of_eq ?_) herr
  congr 1
  apply tsum_congr
  intro m
  apply tsum_congr
  intro P
  apply congrArg (fun s : ℝ => ENNReal.ofReal s / ((m + 1).factorial : ℝ≥0∞))
  apply Finset.sum_congr rfl
  intro U _
  by_cases hU₂ : 2 ≤ U.card
  · let n := U.card - 2
    have hU : U.card = n + 2 := by omega
    have hsmallP (j : Fin (m + 1)) :
        (rgPlanarPatternSize (p P j) : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ) := by
      dsimp only [p]
      rw [← A.planarLift_size T hT]
      exact P.property j
    have he := lastMode_movingPlanarLabel_sum_mul_offset_eq_projectedFibre Q L M (p P) hT
      hsmallP (hInj P) cut y D member r out sites (planar m P) (hplanar m P) hout hw
      (hdet m P) U n hU
    have hoff (col : Fin (n + 2) → Bool) (γ : Fin (n + 1) → rgPeriodLattice T.basis) :
        (∏ j, torusFirstStepImageTwist T y n col j (γ j)) ≠ 0 := by
      apply norm_ne_zero_iff.mp
      unfold torusFirstStepImageTwist
      rw [norm_prod, Finset.prod_eq_one (fun j _ =>
        torusFirstStepImageBoundaryCharacter_norm T y (col j.succ) (γ j))]
      exact one_ne_zero
    have hcoord : lastMode_regularBulkFibreCoordinate Q L M (p P) (hInj P) y D member r out sites U =
        ∑ b, planar m P b U := by
      unfold lastMode_regularBulkFibreCoordinate
      rw [dite_eq_left hU₂]
      dsimp only
      rw [← he (hsum n _), ← mul_assoc, inv_mul_cancel₀ (hoff _ _), one_mul]
    rw [hcoord]
  · simp only [weight, ite_eq_right hU₂, zero_mul]

set_option backward.isDefEq.respectTransparency false in
/-- The regular signed bulk-fibre error has one rate and temperature
threshold for all first-step data and fast families satisfying the
common pressure and row bounds (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltraviolet_regularPhysicalRowError_uniform_of_fastBounds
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
      LastModeMovingRegularPhysicalRowBound A β F D sites r L (matching D.weights) a cD C c := by
  obtain ⟨L, M, a, cD, C, c, ha, hcD, hC, hc, H⟩ :=
    lastMode_movingUltraviolet_regularPhysicalRowError_uniform_of_cutoffFloor
      A hexistence hparity pressure hp C₁ a₀ C₀ Cfast ha₀ hC₀ sites r hr
  exact ⟨L, M, a, cD, C, c, ha, hcD, hC, hc,
    H.mono fun _ H F hF _ D hpD =>
      H F hF D hpD le_rfl rfl rfl rfl rfl rfl hRegularCost hPlanarCost⟩

/-- The regular moving torus cumulants differ from the actual signed
periodized planar fibres by the normalized diameter-weighted finite-size
rate. The shared radius satisfies the planar pressure reserve before
the temperature, bounded-shape torus, and matched member are chosen
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltraviolet_regularPhysicalRowError_of_matchedMember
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
      LastModeMovingRegularPhysicalRowBound A β F D sites r L M a cD C c := by
  obtain ⟨a₀, C₀, Cfast, hfast⟩ := lastMode_movingFastBounds F
  obtain ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, hbound⟩ :=
    lastMode_movingUltraviolet_regularPhysicalRowError_uniform_of_fastBounds A hexistence hparity
      (freeDimerPressure D.weights) (fatPatternPositivePressure D.weights).2 C₁
      a₀ C₀ Cfast hfast.exponent_pos hfast.column_pos sites r hr hRegularCost hPlanarCost
  exact ⟨L, matching D.weights, a, cD, C, c, ha, hcD, hC, hc,
    hbound.mono fun _ h => h F hfast D le_rfl⟩

end TiltedIsing.Impl.Transfer
