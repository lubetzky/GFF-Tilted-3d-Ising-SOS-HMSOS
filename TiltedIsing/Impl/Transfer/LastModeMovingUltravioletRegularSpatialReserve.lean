-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularMatched
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalRegularChart
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularSummation
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularBalance
import TiltedIsing.Impl.RG.TorusFirstStepImageBulkMass
import Mathlib.Tactic

/-! # The scaled spatial reserve of the regular ultraviolet estimate -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal Topology

/-- The signed regular ultraviolet comparison retains its output-diameter
rate at the selected first step. Fast and exterior row exponents of order
`√s` give a reserve of order `√s` at the same rate used in the estimate.
The pressure floor and packing rule precede the weight and moving chart
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltraviolet_regularChartError_with_scaledReserve
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₁ : FirstStepFamilyConstants)
    (a₀ C₀ Cfast : ℝ) (ha₀ : 0 < a₀) (hC₀ : 0 < C₀)
    (sites : ℕ ≃ HexCoord) (r : ℝ) (hr : 0 < r)
    :
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (a cD C c : ℝ),
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧
      (∀ s η : ℝ, s ≤ 1 → 0 ≤ η → 4 * η * Real.sqrt s ≤ C₁.rowExponent →
        2 * η * Real.sqrt s ≤ C₁.externalExponent → 128 * η ≤ pressure →
        η * Real.sqrt s ≤ cD) ∧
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
  refine ⟨L, matching, a, cD, H * C, c, ha, hcD, mul_pos hH hC, hc, ?_, ?_⟩
  · intro s η hs hη hRow hExt hPressure
    have hsqrt : Real.sqrt s ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hs
    have hηε : η ≤ ε := by dsimp only [ε]; linarith only [hPressure]
    have hηs := (mul_le_of_le_one_right hη hsqrt).trans hηε
    dsimp only [cD]
    exact le_min (by linarith only [hRow]) (le_min (by linarith only [hExt]) hηs)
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

set_option backward.isDefEq.respectTransparency false in
/-- Transport the reserve to the signed planar bulk-fibre coefficients. -/
theorem lastMode_movingUltraviolet_regularPhysicalRowError_with_scaledReserve
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₁ : FirstStepFamilyConstants)
    (a₀ C₀ Cfast : ℝ) (ha₀ : 0 < a₀) (hC₀ : 0 < C₀)
    (sites : ℕ ≃ HexCoord) (r : ℝ) (hr : 0 < r) :
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (a cD C c : ℝ),
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧
      (∀ s η : ℝ, s ≤ 1 → 0 ≤ η → 4 * η * Real.sqrt s ≤ C₁.rowExponent →
        2 * η * Real.sqrt s ≤ C₁.externalExponent → 128 * η ≤ pressure →
        η * Real.sqrt s ≤ cD) ∧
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
  obtain ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, hReserve, hregular⟩ :=
    lastMode_movingUltraviolet_regularChartError_with_scaledReserve A hexistence hparity
      pressure hp C₁ a₀ C₀ Cfast ha₀ hC₀ sites r hr
  obtain ⟨_, _, _, _, _, _, hbulk⟩ :=
    lastMode_movingPhysicalBulkRow_outputCollisionTail_uniform_of_cutoffFloor
      A hexistence hparity pressure hp C₁ r hr.le
  refine ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, hReserve, ?_⟩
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
/-- Sum the signed regular coefficients at the same diameter rate. -/
theorem lastMode_movingUltraviolet_regularSummedPhysicalError_with_scaledReserve
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₁ : FirstStepFamilyConstants)
    (a₀ C₀ Cfast : ℝ) (ha₀ : 0 < a₀) (hC₀ : 0 < C₀)
    (sites : ℕ ≃ HexCoord) (r : ℝ) (hr : 0 < r) :
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (a cD C c : ℝ),
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧
      (∀ s η : ℝ, s ≤ 1 → 0 ≤ η → 4 * η * Real.sqrt s ≤ C₁.rowExponent →
        2 * η * Real.sqrt s ≤ C₁.externalExponent → 128 * η ≤ pressure →
        η * Real.sqrt s ≤ cD) ∧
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
  obtain ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, hReserve, herr⟩ :=
    lastMode_movingUltraviolet_regularPhysicalRowError_with_scaledReserve
      A hexistence hparity pressure hp C₁ a₀ C₀ Cfast ha₀ hC₀ sites r hr
  refine ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, hReserve, ?_⟩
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
/-- The physical chart uses the same regular spatial reserve. -/
theorem lastMode_movingUltraviolet_physicalRegularChartError_with_scaledReserve
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₁ : FirstStepFamilyConstants)
    (a₀ C₀ Cfast : ℝ) (ha₀ : 0 < a₀) (hC₀ : 0 < C₀)
    (sites : ℕ ≃ HexCoord) (r : ℝ) (hr : 0 < r) :
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (a cD C c : ℝ),
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧
      (∀ s η : ℝ, s ≤ 1 → 0 ≤ η → 4 * η * Real.sqrt s ≤ C₁.rowExponent →
        2 * η * Real.sqrt s ≤ C₁.externalExponent → 128 * η ≤ pressure →
        η * Real.sqrt s ≤ cD) ∧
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
      LastModeMovingPhysicalRegularChartBound A β F D sites r L (matching D.weights) a cD C c := by
  obtain ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, hReserve, herr⟩ :=
    lastMode_movingUltraviolet_regularSummedPhysicalError_with_scaledReserve
      A hexistence hparity pressure hp C₁ a₀ C₀ Cfast ha₀ hC₀ sites r hr
  refine ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, hReserve, ?_⟩
  filter_upwards [herr] with β herr
  intro F hfast ι Cf D hpD hfloor hord hrowExp hrowMass hextExp hextMass hRegularCost hPlanarCost
  let M := matching D.weights
  intro hβ ξ hξ Q T hT cut hprofile y hy₀ hy₁ hy₂ S hF member hbare hw hf hd hm d out htuple
    Γ x Regular p hInj torus decay bulk torusCoeff bulkCoeff b v nsite fourier rB rW scale
    balanced τ hτ κ ρ s hρ hs hradius hweight rows bulkBalanced
  have hbal (U : Finset (Fin (2 * d))) (hU : torusCoeff U ≠ 0) : balanced U := by
    by_contra hn
    apply hU
    have hzero (m : ℕ) (P : Regular m) : (monomialBasis d).coord U (torus P) = 0 := by
      by_contra h
      exact hn (lastMode_movingUltraviolet_tuple_colourBalanced S β ξ hT cut r out
        (fun v => (P.val v).val) U h)
    simp only [torusCoeff, hzero, zero_div, tsum_zero]
  let err U := torusCoeff U - bulkCoeff U
  have hchart := lastMode_movingUltravioletPhysicalChartError_le T y cut out torusCoeff bulkCoeff
    r κ ρ s cD hr hρ hs hradius hweight hbal τ hτ
  refine hchart.trans ?_
  let V := Fintype.card (HexCoord ⧸ Γ)
  let weight (U : Finset (Fin (2 * d))) :=
    if 2 ≤ U.card then Real.exp (cD * Real.sqrt (lastModeOutputDiameter Γ x U)) else 0
  have hmass : (V : ℝ≥0∞)⁻¹ * ENNReal.ofReal (∑ U, weight U * ‖err U‖) ≤
      ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay) := by
    have h := herr F hfast D hpD hfloor hord hrowExp hrowMass hextExp hextMass hRegularCost hPlanarCost hβ ξ hξ Q T hT cut hprofile y hy₀ hy₁ hy₂
    subst F
    exact h S.member member hbare hw hf hd hm out htuple
  have hsum : (∑ U, if 2 ≤ U.card then
      ENNReal.ofReal (Real.exp (cD * Real.sqrt (lastModeOutputDiameter Γ x U)) * ‖err U‖)
      else 0) = ENNReal.ofReal (∑ U, weight U * ‖err U‖) := by
    rw [ENNReal.ofReal_sum_of_nonneg (by
      intro U _
      apply mul_nonneg _ (norm_nonneg _)
      unfold weight
      split_ifs <;> positivity)]
    apply Finset.sum_congr rfl
    intro U _
    by_cases h : 2 ≤ U.card <;> simp [weight, h]
  rw [hsum]
  exact (mul_le_mul_of_nonneg_left hmass bot_le).trans_eq
    (ENNReal.ofReal_mul (by positivity : 0 ≤ (s ^ 2)⁻¹)).symm

end TiltedIsing.Impl.Transfer
