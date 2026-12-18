-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularChartLabels
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletFiniteMass
import Mathlib.Tactic

/-! # The signed regular ultraviolet error summed over all Taylor orders -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal Topology

private theorem weightedNorm_sub_sum_le {I U : Type*} [Fintype I] [Fintype U]
    (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (x y : I → U → ℂ) :
    ENNReal.ofReal (∑ u, w u * ‖(∑ i, x i u) - ∑ i, y i u‖) ≤
      ∑ i, ENNReal.ofReal (∑ u, w u * ‖x i u - y i u‖) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg
    fun u _ => mul_nonneg (hw u) (norm_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u _
  rw [← Finset.sum_sub_distrib, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw u)

private theorem normalizedRegularSeries_le {I : ℕ → Type*} (regular : ∀ m, I m → Prop)
    (err : ∀ m, Subtype (regular m) → ℝ≥0∞) (tree : ∀ m, I m → ℝ≥0∞)
    (volume rate bound : ℝ≥0∞) (herr : ∀ m p, err m p ≤ rate * tree m p.val)
    (hmass : volume * (∑' m : ℕ, ∑' p : I m, tree m p / ((m + 1).factorial : ℝ≥0∞)) ≤ bound) :
    volume * (∑' m : ℕ, ∑' p : Subtype (regular m), err m p / ((m + 1).factorial : ℝ≥0∞)) ≤
      rate * bound := by
  have hsum :
      (∑' m : ℕ, ∑' p : Subtype (regular m), err m p / ((m + 1).factorial : ℝ≥0∞)) ≤
        rate * ∑' m : ℕ, ∑' p : I m, tree m p / ((m + 1).factorial : ℝ≥0∞) := by
    simp only [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro m
    let majorant (p : I m) := rate * (tree m p / ((m + 1).factorial : ℝ≥0∞))
    calc
      _ ≤ ∑' p : Subtype (regular m), majorant p.val := by
        apply ENNReal.tsum_le_tsum
        intro p
        unfold majorant
        rw [← mul_div_assoc]
        exact ENNReal.div_le_div_right (herr m p) _
      _ ≤ ∑' p : I m, majorant p :=
        ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective majorant
  refine (mul_le_mul_of_nonneg_left hsum bot_le).trans ?_
  rw [mul_left_comm volume rate]
  exact mul_le_mul_of_nonneg_left hmass bot_le

set_option backward.isDefEq.respectTransparency false in
/-- Sum the signed regular ultraviolet comparisons on the actual
source-free torus tuples. Each input comparison has its BBF diameter
majorant, and the regular chart budget fixes the patches before the
temperature and the twist. The logarithmic factorial and one quotient
volume division give the regular part of the Taylor bound
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The numerical bounds are uniform in the recorded exterior cutoff. -/
theorem lastMode_movingUltraviolet_regularChartError_uniform_of_labelComparisons_and_rowMass
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (rowMass : ℝ) (hMass : 0 < rowMass)
    (B₀ : ℝ) (hB₀ : 1 ≤ B₀) :
    let c₀ := Real.sqrt (pressure / 16)
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (C c : ℝ), 0 < C ∧ 0 < c ∧
    ∀ᶠ β : ℝ in atTop,
    ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (F : DressedDispersionSourceFastFamily) {ι : Type*} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf),
      Cf.rowMass ≤ rowMass →
      pressure ≤ freeDimerPressure D.weights →
      let M := matching D.weights
      ∀ (T : RGTorusShape) (hT : T ∈ A.tori)
      (cut : TorusFirstStepCutoff),
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
      (r a cD H reserve : ℝ), 0 ≤ H → reserve ≤ pressure / 16 →
    ∀ {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)),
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
    let labelled {m : ℕ} (P : Regular m) (b : Fin (m + 1) → Bool) :=
      gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T F z y)
        (fun v => torusFirstTreesPhysicalSiteInput cut y (r / Real.sqrt cut.cutoff.d.1)
          (r * Real.sqrt cut.cutoff.d.1) out (P.val v).val
          ((-1 : ℂ) ^ rgPlanarPatternSize (p P b v).1 *
            firstTreeCanonicalInputCoefficient Q cut.cutoff.weights y (p P b v)))
    let decay := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
    let rate := ENNReal.ofReal (H * decay)
    let mode (v : QuotientHexVertex (rgPeriodLattice T.basis)) : QuotientHexVertex Γ :=
      (torusFirstStepModeQuotientEquiv T (-v.1), v.2)
    let support (P : TorusFirstTreesSmallPattern A T) := (rgTorusPatternSupport P.val).image mode
    let edge u v := 2 * lastMode_movingVacuumSupportEdge D Γ u v
    let patch {m : ℕ} (P : Regular m) (b : Fin (m + 1) → Bool) (v : Fin (m + 1)) :=
      (firstTreeCanonicalInputData L M (p P b v)).2.2
    let coef {m : ℕ} (P : Regular m) (b : Fin (m + 1) → Bool) (v : Fin (m + 1)) :=
      (-1 : ℂ) ^ rgPlanarPatternSize (p P b v).1 *
        firstTreeCanonicalInputCoefficient Q D.weights y (p P b v)
    let det {m : ℕ} (P : Regular m) (b : Fin (m + 1) → Bool) (v : Fin (m + 1)) :=
      (rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p P b v)
        (torusFirstTrees_canonicalLift_injective A T hT (P.val v)))
        (torusEntropyPatches_actualBerezinPatchKernel T D.weights y)).det
    let budget {m : ℕ} (P : Regular m) (b : Fin (m + 1) → Bool) :=
      ENNReal.ofReal (∏ v, lastMode_movingVacuumNodeBudget
        (patch P b v) (coef P b v) (det P b v) c₀ B₀ reserve) *
      ∑ S : {S : Finset (ForestPair (Fin (m + 1))) // S ∈ wickSpanningTrees},
        ∏ j : Fin m, firstTreeSupportEdge edge
          (support (P.val (firstTreeLabelledParent S j))) (support (P.val j.succ))
    (∀ m (P : Regular m) b v, coef P b v ≠ 0 → det P b v ≠ 0) ∧
    (∀ m (P : Regular m) b v,
      (firstTreePatchSupport (patch P b v)).image (quotientHex Γ) = support (P.val v)) ∧
    ∀ (planar : ∀ m, Regular m → (Fin (m + 1) → Bool) → Finset (Fin (2 * d)) → ℂ),
      (∀ m P b, ENNReal.ofReal (∑ U, weight U *
        ‖(monomialBasis d).coord U (labelled P b) - planar m P b U‖) ≤ rate * budget P b) →
      (V : ℝ≥0∞)⁻¹ * (∑' m : ℕ, ∑' P : Regular m,
        ENNReal.ofReal (∑ U, weight U * ‖(monomialBasis d).coord U (torus P) -
          ∑ b, planar m P b U‖) / ((m + 1).factorial : ℝ≥0∞)) ≤
        ENNReal.ofReal (H * C * Real.exp (-c * Real.rpow β (2 / 5)) * decay) := by
  intro c₀
  obtain ⟨L, matching, K₀, _, hbudget⟩ :=
    lastMode_movingUltraviolet_regularTupleBudget_uniform_of_recordedCutoff A hexistence hparity
      pressure hp B₀ hB₀
  obtain ⟨C, c, hC, hc, hseries⟩ :=
    lastMode_movingUltraviolet_regularChartSeries_rate_uniform_of_rowMass A K₀ pressure hp rowMass hMass
  refine ⟨L, matching, C, c, hC, hc, ?_⟩
  filter_upwards [hbudget, hseries] with β hbudget hseries
  intro hβ ξ hξ Q F ι Cf D hRow hpD M T hT cut y hy₀ hy₁ hy₂ z r a cD H reserve hH hreserve
    d out Γ V x weight Regular p torus labelled decay rate mode support edge patch coef det budget
  have hlocal (m : ℕ) (P : Regular m) :=
    hbudget hβ ξ hξ Q D hpD T hT P.val P.property y hy₀ hy₁ hy₂ reserve hreserve
  refine ⟨fun m P b v => (hlocal m P).1 v (b v),
    fun m P b v => (hlocal m P).2.1 v (b v), ?_⟩
  intro planar herr
  let activity (P : TorusFirstTreesSmallPattern A T) :=
    lastMode_movingVacuumActiveActivity Q K₀ pressure (A.planarLift T hT P.val P.property)
  have hbound (m : ℕ) (P : Regular m) :
      ENNReal.ofReal (∑ U, weight U * ‖(monomialBasis d).coord U (torus P) -
          ∑ b, planar m P b U‖) ≤ rate * firstTreePatternTupleWeight support activity edge P.val := by
    have hsplit : torus P = ∑ b, labelled P b :=
      lastMode_movingUltraviolet_regularCumulant_eq_sum_labels A hT Q F z cut y r out P.val P.property
    have hs := (hlocal m P).2.2
    calc
      _ ≤ ∑ b, ENNReal.ofReal (∑ U, weight U *
          ‖(monomialBasis d).coord U (labelled P b) - planar m P b U‖) := by
        simp only [hsplit, map_sum]
        exact weightedNorm_sub_sum_le weight (fun U => by unfold weight; split <;> positivity)
          (fun b U => (monomialBasis d).coord U (labelled P b)) (planar m P)
      _ ≤ ∑ b, rate * budget P b := Finset.sum_le_sum fun b _ => herr m P b
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hs bot_le
  let err (m : ℕ) (P : Regular m) := ENNReal.ofReal (∑ U, weight U *
    ‖(monomialBasis d).coord U (torus P) - ∑ b, planar m P b U‖)
  let tree (m : ℕ) (P : Fin (m + 1) → TorusFirstTreesSmallPattern A T) :=
    firstTreePatternTupleWeight support activity edge P
  let bound := ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2 / 5)))
  have hmass : (V : ℝ≥0∞)⁻¹ *
      (∑' m : ℕ, ∑' P : Fin (m + 1) → TorusFirstTreesSmallPattern A T,
        tree m P / ((m + 1).factorial : ℝ≥0∞)) ≤ bound :=
    hseries hβ ξ hξ Q T hT D hRow
  refine (normalizedRegularSeries_le _ err tree (V : ℝ≥0∞)⁻¹ rate bound hbound hmass).trans_eq ?_
  change ENNReal.ofReal (H * decay) * ENNReal.ofReal (C * Real.exp _) = _
  rw [← ENNReal.ofReal_mul (mul_nonneg hH (Real.exp_nonneg _))]
  congr 1
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Sum the signed regular ultraviolet comparisons on the actual
source-free torus tuples. Each input comparison has its BBF diameter
majorant, and the regular chart budget fixes the patches before the
temperature and the twist. The logarithmic factorial and one quotient
volume division give the regular part of the Taylor bound
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltraviolet_regularChartError_uniform_of_labelComparisons
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (C₁ : FirstStepFamilyConstants)
    (B₀ : ℝ) (hB₀ : 1 ≤ B₀) :
    let c₀ := Real.sqrt (pressure / 16)
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (C c : ℝ), 0 < C ∧ 0 < c ∧
    ∀ᶠ β : ℝ in atTop,
    ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (F : DressedDispersionSourceFastFamily) {ι : Type*} (D : FirstStepFamilyData ι C₁),
      pressure ≤ freeDimerPressure D.weights →
      let M := matching D.weights
      ∀ (T : RGTorusShape) (hT : T ∈ A.tori)
      (cut : TorusFirstStepCutoff),
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
      (r a cD H reserve : ℝ), 0 ≤ H → reserve ≤ pressure / 16 →
    ∀ {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)),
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
    let labelled {m : ℕ} (P : Regular m) (b : Fin (m + 1) → Bool) :=
      gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T F z y)
        (fun v => torusFirstTreesPhysicalSiteInput cut y (r / Real.sqrt cut.cutoff.d.1)
          (r * Real.sqrt cut.cutoff.d.1) out (P.val v).val
          ((-1 : ℂ) ^ rgPlanarPatternSize (p P b v).1 *
            firstTreeCanonicalInputCoefficient Q cut.cutoff.weights y (p P b v)))
    let decay := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
    let rate := ENNReal.ofReal (H * decay)
    let mode (v : QuotientHexVertex (rgPeriodLattice T.basis)) : QuotientHexVertex Γ :=
      (torusFirstStepModeQuotientEquiv T (-v.1), v.2)
    let support (P : TorusFirstTreesSmallPattern A T) := (rgTorusPatternSupport P.val).image mode
    let edge u v := 2 * lastMode_movingVacuumSupportEdge D Γ u v
    let patch {m : ℕ} (P : Regular m) (b : Fin (m + 1) → Bool) (v : Fin (m + 1)) :=
      (firstTreeCanonicalInputData L M (p P b v)).2.2
    let coef {m : ℕ} (P : Regular m) (b : Fin (m + 1) → Bool) (v : Fin (m + 1)) :=
      (-1 : ℂ) ^ rgPlanarPatternSize (p P b v).1 *
        firstTreeCanonicalInputCoefficient Q D.weights y (p P b v)
    let det {m : ℕ} (P : Regular m) (b : Fin (m + 1) → Bool) (v : Fin (m + 1)) :=
      (rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p P b v)
        (torusFirstTrees_canonicalLift_injective A T hT (P.val v)))
        (torusEntropyPatches_actualBerezinPatchKernel T D.weights y)).det
    let budget {m : ℕ} (P : Regular m) (b : Fin (m + 1) → Bool) :=
      ENNReal.ofReal (∏ v, lastMode_movingVacuumNodeBudget
        (patch P b v) (coef P b v) (det P b v) c₀ B₀ reserve) *
      ∑ S : {S : Finset (ForestPair (Fin (m + 1))) // S ∈ wickSpanningTrees},
        ∏ j : Fin m, firstTreeSupportEdge edge
          (support (P.val (firstTreeLabelledParent S j))) (support (P.val j.succ))
    (∀ m (P : Regular m) b v, coef P b v ≠ 0 → det P b v ≠ 0) ∧
    (∀ m (P : Regular m) b v,
      (firstTreePatchSupport (patch P b v)).image (quotientHex Γ) = support (P.val v)) ∧
    ∀ (planar : ∀ m, Regular m → (Fin (m + 1) → Bool) → Finset (Fin (2 * d)) → ℂ),
      (∀ m P b, ENNReal.ofReal (∑ U, weight U *
        ‖(monomialBasis d).coord U (labelled P b) - planar m P b U‖) ≤ rate * budget P b) →
      (V : ℝ≥0∞)⁻¹ * (∑' m : ℕ, ∑' P : Regular m,
        ENNReal.ofReal (∑ U, weight U * ‖(monomialBasis d).coord U (torus P) -
          ∑ b, planar m P b U‖) / ((m + 1).factorial : ℝ≥0∞)) ≤
        ENNReal.ofReal (H * C * Real.exp (-c * Real.rpow β (2 / 5)) * decay) := by
  obtain ⟨L, M, C, c, hC, hc, H⟩ :=
    lastMode_movingUltraviolet_regularChartError_uniform_of_labelComparisons_and_rowMass
      A hexistence hparity pressure hp C₁.rowMass C₁.rowMass_pos B₀ hB₀
  exact ⟨L, M, C, c, hC, hc, H.mono fun _ H hβ ξ hξ Q F _ D => H hβ ξ hξ Q F D le_rfl⟩

end TiltedIsing.Impl.Transfer
