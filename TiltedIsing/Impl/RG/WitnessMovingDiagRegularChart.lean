-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularSpatialReserve
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularChartComparison
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularChartBudget
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalBudget
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularChartSeries
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularLift
public import TiltedIsing.Impl.RG.FirstTreesPatternRooting
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularChartLabels
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletFiniteMass
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedSeries
public import TiltedIsing.Impl.RG.FirstTreesInputWindowRoot
public import TiltedIsing.Impl.Transfer.WitnessSlotSplit
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularMatched
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalRegularChart
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularSummation
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularBalance
public import TiltedIsing.Impl.RG.TorusFirstStepImageBulkMass
public import TiltedIsing.Impl.RG.WitnessMovingDiagRegularDensity
public import TiltedIsing.Impl.RG.WitnessMovingDiagBulkRowTail
public import TiltedIsing.Impl.RG.WitnessMovingDiagPlanarVacuum
public import TiltedIsing.Impl.RG.WitnessMovingDiagShapeAux
import Mathlib.Tactic

/-! # The regular-chart error with scaled reserve on the diagonal slices (ports of `...RegularChartBudget`, `...RegularChartSeries`, `...RegularChartComparison`, `...RegularSpatialReserve`) -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach
open RG Lozenge Dimers Filter
open scoped Classical ENNReal Topology
open RG Lozenge Grassmann Dimers Filter
open RG Lozenge Filter

noncomputable section

theorem signedNodeBudget_eq_cp {n t : ℕ} (S : SelectedPatchSupport n t)
    (j : ℕ) (coef det : ℂ) (c₀ B₀ reserve : ℝ) :
    lastMode_movingVacuumNodeBudget S ((-1 : ℂ) ^ j * coef) det c₀ B₀ reserve =
      lastMode_movingVacuumNodeBudget S coef det c₀ B₀ reserve := by
  simp only [lastMode_movingVacuumNodeBudget, norm_div, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul]

theorem labelledTreeBudget_le_cp {I X : Type*} {m : ℕ}
    (P : Fin (m + 1) → I) (support : I → Finset X) (activity : I → ℝ≥0∞)
    (edge : X → X → ℝ≥0∞) (cost : (Fin (m + 1) → Bool) → ℝ≥0∞)
    (E : Fin (m + 1) → Bool → ℝ≥0∞)
    (hcost : ∀ b, cost b ≤ ∏ v, E v (b v))
    (he : ∀ v, (∑ b : Bool, E v b) = activity (P v)) :
    (∑ b : Fin (m + 1) → Bool, cost b *
      ∑ S : {S : Finset (ForestPair (Fin (m + 1))) // S ∈ wickSpanningTrees},
        ∏ j : Fin m, firstTreeSupportEdge edge
          (support (P (firstTreeLabelledParent S j))) (support (P j.succ))) ≤
      firstTreePatternTupleWeight support activity edge P := by
  let trees := ∑ S : {S : Finset (ForestPair (Fin (m + 1))) // S ∈ wickSpanningTrees},
    ∏ j : Fin m, firstTreeSupportEdge edge
      (support (P (firstTreeLabelledParent S j))) (support (P j.succ))
  change (∑ b : Fin (m + 1) → Bool, cost b * trees) ≤ _
  calc
    _ ≤ ∑ b : Fin (m + 1) → Bool, (∏ v, E v (b v)) * trees :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hcost b) bot_le
    _ = (∏ v, activity (P v)) * trees := by
      rw [← Finset.sum_mul, ← Fintype.prod_sum]
      simp only [he]
    _ = _ := by simp only [trees, firstTreePatternTupleWeight, firstTreePatternUnrootedTerm, Finset.mul_sum]

theorem weightedNorm_sub_sum_le_cp {I U : Type*} [Fintype I] [Fintype U]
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

theorem normalizedRegularSeries_le_cp {I : ℕ → Type*} (regular : ∀ m, I m → Prop)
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

/-- The canonical projected patches have one pressure budget for all the
regular tuples. The signs in the actual torus inputs preserve the chart
budget, and summing over the independent thin and fat labels gives the
activity of the regular torus tree series (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The numerical bounds are uniform in the recorded exterior cutoff. -/
theorem lastMode_movingUltraviolet_regularTupleBudget_uniform_of_recordedCutoff_diag
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ) (hHpos : 0 < F.shapeConstant)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (B₀ : ℝ) (hB₀ : 1 ≤ B₀) :
    let c₀ := Real.sqrt (pressure / 16)
    ∃ L : ℕ+, ∃ matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching,
      ∃ K₀ : ℝ, 1 ≤ K₀ ∧
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
        (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
        {ι : Type*} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf),
      let w := D.weights
      pressure ≤ freeDimerPressure w →
      let M := matching w
      ∀ (T : RGTorusShape) (hT : T ∈ (F.slice β).tori) {m : ℕ}
        (P : Fin (m + 1) → TorusFirstTreesSmallPattern (F.slice β) T),
      (∀ v, (rgTorusPatternSize (P v).val : ℝ) < (18 * (F.slice β).shapeConstant)⁻¹ * (T.scale : ℝ)) →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ reserve : ℝ, reserve ≤ pressure / 16 →
      let Γ := torusFirstStepModePeriodLattice T
      let mode (v : QuotientHexVertex (rgPeriodLattice T.basis)) : QuotientHexVertex Γ :=
        (torusFirstStepModeQuotientEquiv T (-v.1), v.2)
      let support (P : TorusFirstTreesSmallPattern (F.slice β) T) := (rgTorusPatternSupport P.val).image mode
      let lift (P : TorusFirstTreesSmallPattern (F.slice β) T) := (F.slice β).planarLift T hT P.val P.property
      let activity (P : TorusFirstTreesSmallPattern (F.slice β) T) :=
        lastMode_movingVacuumActiveActivity Q K₀ pressure (lift P)
      let edge u v := 2 * lastMode_movingVacuumSupportEdge D Γ u v
      let p (v : Fin (m + 1)) (b : Bool) : FirstTreeCanonicalInput := (lift (P v), b)
      let patch v b := (firstTreeCanonicalInputData L M (p v b)).2.2
      let coef v b := (-1 : ℂ) ^ rgPlanarPatternSize (lift (P v)) *
        firstTreeCanonicalInputCoefficient Q w y (p v b)
      let det v b := (rgTorusPatchMatrix
        (torusFirstStepCanonicalProjectedPatch T L M (p v b)
          (torusFirstTrees_canonicalLift_injective (F.slice β) T hT (P v)))
        (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
      let cost (b : Fin (m + 1) → Bool) := ENNReal.ofReal
        (∏ v, lastMode_movingVacuumNodeBudget (patch v (b v)) (coef v (b v)) (det v (b v)) c₀ B₀ reserve)
      (∀ v b, coef v b ≠ 0 → det v b ≠ 0) ∧
      (∀ v b, ((firstTreePatchSupport (patch v b)).image (quotientHex Γ)) = support (P v)) ∧
      (∑ b : Fin (m + 1) → Bool, cost b *
        ∑ S : {S : Finset (ForestPair (Fin (m + 1))) // S ∈ wickSpanningTrees},
          ∏ j : Fin m, firstTreeSupportEdge edge
            (support (P (firstTreeLabelledParent S j))) (support (P j.succ))) ≤
        firstTreePatternTupleWeight support activity edge P := by
  intro c₀
  obtain ⟨L, K₀, hK₀, matching, hbudget⟩ :=
    lastMode_movingVacuum_canonicalBudget_uniform_of_pressureFloor_diag F hexistence hparity
      pressure hp B₀ hB₀
  refine ⟨L, matching, K₀, hK₀, ?_⟩
  filter_upwards [hbudget] with β hbudget
  intro hβ ξ hξ Q ι Cf D w hw M T hT m P hsize y hy₀ hy₁ hy₂ reserve hreserve
    Γ mode support lift activity edge p patch coef det cost
  have hFshape : 0 < F.shapeConstant := lt_of_lt_of_le (F.slice β).shapeConstant_pos (F.shapeConstant_bound β hβ)
  have hsmall (v : Fin (m + 1)) :
      (rgPlanarPatternSize (lift (P v)) : ℝ) < (18 * (F.slice β).shapeConstant)⁻¹ * (T.scale : ℝ) := by
    unfold lift
    rw [← (F.slice β).planarLift_size T hT (P v).val (P v).property]
    exact hsize v
  have hlocal (v : Fin (m + 1)) (b : Bool) :=
    hbudget hβ ξ hξ Q w hw hT (p v b) (torusFirstTrees_canonicalLift_injective (F.slice β) T hT (P v))
      (hsmall v) y hy₀ hy₁ hy₂ reserve hreserve
  refine ⟨?_, ?_, ?_⟩
  · intro v b h
    dsimp only [det]
    exact (hlocal v b).1 (fun hz => h (by simp only [coef, hz, mul_zero]))
  · intro v b
    unfold patch
    rw [firstTreeCanonicalInputData_support]
    have hp := lastMode_movingVacuum_projectedSupport T (lift (P v))
      (torusFirstTrees_canonicalLift_injective (F.slice β) T hT (P v))
    rw [torusFirstTrees_project_canonicalLift (F.slice β) T hT (P v)] at hp
    exact hp
  · let E (v : Fin (m + 1)) (b : Bool) : ℝ≥0∞ :=
      if b then
        if Q.planarFatPart (lift (P v)) = 0 then 0
        else ENNReal.ofReal (Real.exp ((-pressure / 2) * (rgPlanarPatternSize (lift (P v)) : ℝ)))
      else firstTreeThinPatternActivity (F.slice β) β K₀ (lift (P v))
    let node v b := lastMode_movingVacuumNodeBudget (patch v b) (coef v b) (det v b) c₀ B₀ reserve
    have hn (v : Fin (m + 1)) (b : Bool) : 0 ≤ node v b :=
      lastMode_movingVacuumNodeBudget_nonneg _ _ _ _ _ _ (zero_le_one.trans hB₀)
    have hnode (v : Fin (m + 1)) (b : Bool) : ENNReal.ofReal (node v b) ≤ E v b := by
      have hs : node v b = lastMode_movingVacuumNodeBudget (patch v b)
          (firstTreeCanonicalInputCoefficient Q w y (p v b)) (det v b) c₀ B₀ reserve :=
        signedNodeBudget_eq_cp _ _ _ _ _ _ _
      have hb : ENNReal.ofReal (node v b) ≤
          if b then firstTreeFatPatternActivity (F.slice β) β ξ pressure (lift (P v))
          else firstTreeThinPatternActivity (F.slice β) β K₀ (lift (P v)) := by
        rw [hs]
        exact (hlocal v b).2.2
      cases b
      · exact hb
      · by_cases hz : Q.planarFatPart (lift (P v)) = 0
        · have hc : firstTreeCanonicalInputCoefficient Q w y (p v true) = 0 := by
            simp [firstTreeCanonicalInputCoefficient, p, hz]
          simp [E, hz, hs, lastMode_movingVacuumNodeBudget, hc]
        · have hf := Q.planar_fat_support (lift (P v)) hz
          simpa only [E, ite_true, ite_eq_right hz, firstTreeFatPatternActivity, ite_eq_left hf] using hb
    have hcost (b : Fin (m + 1) → Bool) : cost b ≤ ∏ v, E v (b v) := by
      change ENNReal.ofReal (∏ v, node v (b v)) ≤ _
      rw [ENNReal.ofReal_prod_of_nonneg (fun v _ => hn v (b v))]
      exact Finset.prod_le_prod fun v _ => hnode v (b v)
    have he (v : Fin (m + 1)) : (∑ b : Bool, E v b) = activity (P v) := by
      simp [E, activity, lastMode_movingVacuumActiveActivity, add_comm]
    exact labelledTreeBudget_le_cp P support activity edge cost E hcost he

/-- The regular pattern activity and doubled support edge used in the
ultraviolet cumulant comparison sum over all Taylor orders with one
division by the Fourier quotient volume. The two colours contribute a
factor of two in the root count (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The numerical bounds are uniform in the recorded exterior cutoff. -/
theorem lastMode_movingUltraviolet_regularChartSeries_rate_uniform_of_rowMass_diag
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ) (hHpos : 0 < F.shapeConstant)
    (K pressure : ℝ) (hp : 0 < pressure)
    (rowMass : ℝ) (hMass : 0 < rowMass) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
      (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ (F.slice β).tori)
      {ι : Type*} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf),
      Cf.rowMass ≤ rowMass →
    let Γ := torusFirstStepModePeriodLattice T
    let mode (v : QuotientHexVertex (rgPeriodLattice T.basis)) : QuotientHexVertex Γ :=
      (torusFirstStepModeQuotientEquiv T (-v.1), v.2)
    let support (P : TorusFirstTreesSmallPattern (F.slice β) T) := (rgTorusPatternSupport P.val).image mode
    let activity (P : TorusFirstTreesSmallPattern (F.slice β) T) :=
      lastMode_movingVacuumActiveActivity Q K pressure ((F.slice β).planarLift T hT P.val P.property)
    let edge u v := 2 * lastMode_movingVacuumSupportEdge D Γ u v
    let V := Fintype.card (HexCoord ⧸ Γ)
    (V : ℝ≥0∞)⁻¹ *
      (∑' r : ℕ, ∑' p : Fin (r + 1) → TorusFirstTreesSmallPattern (F.slice β) T,
        firstTreePatternTupleWeight support activity edge p / ((r + 1).factorial : ℝ≥0∞)) ≤
      ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2 / 5))) := by
  obtain ⟨C, c, hC, hc, hroot⟩ := lastMode_movingVacuum_regularRootedSeries_rate_uniform_of_rowMass_diag F K pressure hp rowMass hMass
  refine ⟨2 * C, c, by positivity, hc, ?_⟩
  filter_upwards [hroot] with β hroot
  intro hβ ξ hξ Q T hT ι Cf D hRow Γ mode support activity edge V
  have hFshape : 0 < F.shapeConstant := lt_of_lt_of_le (F.slice β).shapeConstant_pos (F.shapeConstant_bound β hβ)
  let X := QuotientHexVertex Γ
  let δ := ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2 / 5)))
  have hne (P : TorusFirstTreesSmallPattern (F.slice β) T) : (support P).Nonempty :=
    (rgTorusPatternSupport_nonempty' P.val).image _
  have hwin := firstTreePatternTupleWeight_window_le support activity edge (Finset.univ : Finset X) hne
  simp only [Finset.subset_univ, ite_true] at hwin
  have hcard : Fintype.card X = 2 * V := by
    change Fintype.card ((HexCoord ⧸ Γ) × Bool) = _
    rw [Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]
  have hmass :
      (∑' r : ℕ, ∑' p : Fin (r + 1) → TorusFirstTreesSmallPattern (F.slice β) T,
        firstTreePatternTupleWeight support activity edge p / ((r + 1).factorial : ℝ≥0∞)) ≤
      (2 * (V : ℝ≥0∞)) * δ := by
    calc
      _ ≤ ∑' r : ℕ, ∑' p : Fin (r + 1) → TorusFirstTreesSmallPattern (F.slice β) T,
          firstTreePatternTupleWeight support activity edge p / (r.factorial : ℝ≥0∞) := by
        apply ENNReal.tsum_le_tsum
        intro r
        apply ENNReal.tsum_le_tsum
        intro p
        exact ENNReal.div_le_div_left (by exact_mod_cast Nat.factorial_le (Nat.le_succ r)) _
      _ ≤ ∑ x : X, firstTreePatternSeries support activity edge x := hwin
      _ ≤ ∑ _x : X, δ := Finset.sum_le_sum (fun x _ => hroot hβ ξ hξ Q T hT D hRow x)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
        Nat.cast_mul, Nat.cast_ofNat]
  have hV : (V : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : V ≠ 0)
  refine (mul_le_mul_of_nonneg_left hmass bot_le).trans_eq ?_
  calc
    _ = ((V : ℝ≥0∞)⁻¹ * V) * (2 * δ) := by ac_rfl
    _ = _ := by
      rw [ENNReal.inv_mul_cancel hV (by simp), one_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
      congr 1
      ring

set_option backward.isDefEq.respectTransparency false in
/-- Sum the signed regular ultraviolet comparisons on the actual
source-free torus tuples. Each input comparison has its BBF diameter
majorant, and the regular chart budget fixes the patches before the
temperature and the twist. The logarithmic factorial and one quotient
volume division give the regular part of the Taylor bound
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The numerical bounds are uniform in the recorded exterior cutoff. -/
theorem lastMode_movingUltraviolet_regularChartError_uniform_of_labelComparisons_and_rowMass_diag
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ) (hHpos : 0 < F.shapeConstant)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (rowMass : ℝ) (hMass : 0 < rowMass)
    (B₀ : ℝ) (hB₀ : 1 ≤ B₀) :
    let c₀ := Real.sqrt (pressure / 16)
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching) (C c : ℝ), 0 < C ∧ 0 < c ∧
    ∀ᶠ β : ℝ in atTop,
    ∀ (hβ : β ∈ (F.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
      (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
      (Fst : DressedDispersionSourceFastFamily) {ι : Type*} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf),
      Cf.rowMass ≤ rowMass →
      pressure ≤ freeDimerPressure D.weights →
      let M := matching D.weights
      ∀ (T : RGTorusShape) (hT : T ∈ (F.slice β).tori)
      (cut : TorusFirstStepCutoff),
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter Fst.toSmall.s₀.1 Fst.toSmall.bStar)
      (r a cD H reserve : ℝ), 0 ≤ H → reserve ≤ pressure / 16 →
    ∀ {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)),
    let Γ := torusFirstStepModePeriodLattice T
    let V := Fintype.card (HexCoord ⧸ Γ)
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let weight (U : Finset (Fin (2 * d))) :=
      if 2 ≤ U.card then Real.exp (cD * Real.sqrt (lastModeOutputDiameter Γ x U)) else 0
    let Regular (m : ℕ) := {P : Fin (m + 1) → TorusFirstTreesSmallPattern (F.slice β) T //
      ∀ v, (rgTorusPatternSize (P v).val : ℝ) < (18 * (F.slice β).shapeConstant)⁻¹ * (T.scale : ℝ)}
    let p {m : ℕ} (P : Regular m) (b : Fin (m + 1) → Bool) (v : Fin (m + 1)) :
        FirstTreeCanonicalInput :=
      ((F.slice β).planarLift T hT (P.val v).val (P.val v).property, b v)
    let torus {m : ℕ} (P : Regular m) :=
      gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T Fst z y)
        (fun v => witnessOrdinaryCoef (F.slice β) β ξ hT cut.cutoff.weights y (P.val v).val •
          witnessPatternInput cut y r out (P.val v).val)
    let labelled {m : ℕ} (P : Regular m) (b : Fin (m + 1) → Bool) :=
      gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T Fst z y)
        (fun v => torusFirstTreesPhysicalSiteInput cut y (r / Real.sqrt cut.cutoff.d.1)
          (r * Real.sqrt cut.cutoff.d.1) out (P.val v).val
          ((-1 : ℂ) ^ rgPlanarPatternSize (p P b v).1 *
            firstTreeCanonicalInputCoefficient Q cut.cutoff.weights y (p P b v)))
    let decay := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * (F.slice β).shapeConstant)))
    let rate := ENNReal.ofReal (H * decay)
    let mode (v : QuotientHexVertex (rgPeriodLattice T.basis)) : QuotientHexVertex Γ :=
      (torusFirstStepModeQuotientEquiv T (-v.1), v.2)
    let support (P : TorusFirstTreesSmallPattern (F.slice β) T) := (rgTorusPatternSupport P.val).image mode
    let edge u v := 2 * lastMode_movingVacuumSupportEdge D Γ u v
    let patch {m : ℕ} (P : Regular m) (b : Fin (m + 1) → Bool) (v : Fin (m + 1)) :=
      (firstTreeCanonicalInputData L M (p P b v)).2.2
    let coef {m : ℕ} (P : Regular m) (b : Fin (m + 1) → Bool) (v : Fin (m + 1)) :=
      (-1 : ℂ) ^ rgPlanarPatternSize (p P b v).1 *
        firstTreeCanonicalInputCoefficient Q D.weights y (p P b v)
    let det {m : ℕ} (P : Regular m) (b : Fin (m + 1) → Bool) (v : Fin (m + 1)) :=
      (rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p P b v)
        (torusFirstTrees_canonicalLift_injective (F.slice β) T hT (P.val v)))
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
    lastMode_movingUltraviolet_regularTupleBudget_uniform_of_recordedCutoff_diag F hHpos hexistence hparity
      pressure hp B₀ hB₀
  obtain ⟨C, c, hC, hc, hseries⟩ :=
    lastMode_movingUltraviolet_regularChartSeries_rate_uniform_of_rowMass_diag F hHpos K₀ pressure hp rowMass hMass
  refine ⟨L, matching, C, c, hC, hc, ?_⟩
  filter_upwards [hbudget, hseries] with β hbudget hseries
  intro hβ ξ hξ Q Fst ι Cf D hRow hpD M T hT cut y hy₀ hy₁ hy₂ z r a cD H reserve hH hreserve
    d out Γ V x weight Regular p torus labelled decay rate mode support edge patch coef det budget
  have hFshape : 0 < F.shapeConstant := lt_of_lt_of_le (F.slice β).shapeConstant_pos (F.shapeConstant_bound β hβ)
  have hlocal (m : ℕ) (P : Regular m) :=
    hbudget hβ ξ hξ Q D hpD T hT P.val P.property y hy₀ hy₁ hy₂ reserve hreserve
  refine ⟨fun m P b v => (hlocal m P).1 v (b v),
    fun m P b v => (hlocal m P).2.1 v (b v), ?_⟩
  intro planar herr
  let activity (P : TorusFirstTreesSmallPattern (F.slice β) T) :=
    lastMode_movingVacuumActiveActivity Q K₀ pressure ((F.slice β).planarLift T hT P.val P.property)
  have hbound (m : ℕ) (P : Regular m) :
      ENNReal.ofReal (∑ U, weight U * ‖(monomialBasis d).coord U (torus P) -
          ∑ b, planar m P b U‖) ≤ rate * firstTreePatternTupleWeight support activity edge P.val := by
    have hsplit : torus P = ∑ b, labelled P b :=
      lastMode_movingUltraviolet_regularCumulant_eq_sum_labels (F.slice β) hT Q Fst z cut y r out P.val P.property
    have hs := (hlocal m P).2.2
    calc
      _ ≤ ∑ b, ENNReal.ofReal (∑ U, weight U *
          ‖(monomialBasis d).coord U (labelled P b) - planar m P b U‖) := by
        simp only [hsplit, map_sum]
        exact weightedNorm_sub_sum_le_cp weight (fun U => by unfold weight; split <;> positivity)
          (fun b U => (monomialBasis d).coord U (labelled P b)) (planar m P)
      _ ≤ ∑ b, rate * budget P b := Finset.sum_le_sum fun b _ => herr m P b
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hs bot_le
  let err (m : ℕ) (P : Regular m) := ENNReal.ofReal (∑ U, weight U *
    ‖(monomialBasis d).coord U (torus P) - ∑ b, planar m P b U‖)
  let tree (m : ℕ) (P : Fin (m + 1) → TorusFirstTreesSmallPattern (F.slice β) T) :=
    firstTreePatternTupleWeight support activity edge P
  let bound := ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2 / 5)))
  have hmass : (V : ℝ≥0∞)⁻¹ *
      (∑' m : ℕ, ∑' P : Fin (m + 1) → TorusFirstTreesSmallPattern (F.slice β) T,
        tree m P / ((m + 1).factorial : ℝ≥0∞)) ≤ bound :=
    hseries hβ ξ hξ Q T hT D hRow
  refine (normalizedRegularSeries_le_cp _ err tree (V : ℝ≥0∞)⁻¹ rate bound hbound hmass).trans_eq ?_
  change ENNReal.ofReal (H * decay) * ENNReal.ofReal (C * Real.exp _) = _
  rw [← ENNReal.ofReal_mul (mul_nonneg hH (Real.exp_nonneg _))]
  congr 1
  ring

/-- The signed regular ultraviolet comparison retains its output-diameter
rate at the selected first step. Fast and exterior row exponents of order
`√s` give a reserve of order `√s` at the same rate used in the estimate.
The pressure floor and packing rule precede the weight and moving chart
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltraviolet_regularChartError_with_scaledReserve_diag
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ) (hHpos : 0 < F.shapeConstant)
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
      ∀ (Fst : DressedDispersionSourceFastFamily), LastModeMovingFastBounds Fst a₀ C₀ Cfast →
      ∀ {ι : Type*} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf),
      pressure ≤ freeDimerPressure D.weights → C₁.scale ≤ Cf.scale →
      Cf.ordinaryMass = C₁.ordinaryMass → Cf.rowExponent = C₁.rowExponent →
      Cf.rowMass = C₁.rowMass → Cf.externalExponent = C₁.externalExponent →
      Cf.externalMass = C₁.externalMass →
      r * lastMode_ultravioletExteriorCost Cf * Real.sqrt Cf.scale ≤ pressure / 128 →
      LastModeMovingRegularChartBound (F.slice β) β Fst D sites r L (matching D.weights) a cD C c := by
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
    lastMode_movingUltraviolet_regularChartError_uniform_of_labelComparisons_and_rowMass_diag F hHpos hexistence hparity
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
  intro Fst hfast ι Cf D hpD hfloor hord hrowExp hrowMass hextExp hextMass hcost
  let M := matching D.weights
  have hlabel := lastMode_movingCanonicalCumulant_diameterWeightedLabelError_of_fastBounds
    Fst hfast D ε r hε hr hcost
  intro hβ ξ hξ Q T hT cut hprofile y hy₀ hy₁ hy₂ z member hbare hw hf hd hm d out hout
    Γ V x weight Regular p torus decay
  have hFshape : 0 < F.shapeConstant := lt_of_lt_of_le (F.slice β).shapeConstant_pos (F.shapeConstant_bound β hβ)
  obtain ⟨hdet, hsupport, hcompare⟩ :=
    hchart hβ ξ hξ Q Fst D hrowMass.le hpD T hT cut y hy₀ hy₁ hy₂ z r a cD H reserve hH.le hres out
  have hsmall {m : ℕ} (P : Regular m) (b : Fin (m + 1) → Bool) (v : Fin (m + 1)) :
      (rgPlanarPatternSize (p P b v).1 : ℝ) < (18 * (F.slice β).shapeConstant)⁻¹ * (T.scale : ℝ) := by
    change (rgPlanarPatternSize ((F.slice β).planarLift T hT (P.val v).val (P.val v).property) : ℝ) < _
    rw [← (F.slice β).planarLift_size T hT (P.val v).val (P.val v).property]
    exact P.property v
  constructor
  · intro m P b v hv
    have hone := (hchart hβ ξ hξ Q Fst D hrowMass.le hpD T hT cut (fun _ => 1) rfl (norm_one) (norm_one)
      z r a cD H reserve hH.le hres out).1 m P b v
    have hd := hone (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hv)
    have hnorm := lastMode_movingVacuum_canonicalPatch_det_norm (F.slice β) hT L M (p P b v)
      (torusFirstTrees_canonicalLift_injective (F.slice β) T hT (P.val v)) (hsmall P b v)
      D.weights (fun _ => 1) rfl norm_one norm_one
    exact norm_pos_iff.mp (hnorm ▸ norm_pos_iff.mpr hd)
  have hlocal (m : ℕ) (P : Regular m) (b : Fin (m + 1) → Bool) := by
    let hi := fun v => torusFirstTrees_canonicalLift_injective (F.slice β) T hT (P.val v)
    exact hlabel a cD ha ha₀' hcD.le (F.slice β) hT Q L M (p P b) hi (hsmall P b) cut hprofile
      y hy₀ hy₁ hy₂ z hbare member hw hf hd hm (by rw [hrowExp]; linarith only [hac, hcDa])
      (by rw [hextExp]; linarith only [hcDe]) c₀ ε hc₀ hε
      out hout sites (by simpa only [hw] using hdet m P b)
  let planar (m : ℕ) (P : Regular m) (b : Fin (m + 1) → Bool) := (hlocal m P b).choose
  refine ⟨planar, fun m P b => (hlocal m P b).choose_spec.1, hcompare planar ?_⟩
  intro m P b
  let q (v : Fin (m + 1)) := p P b v
  let hi (v : Fin (m + 1)) := torusFirstTrees_canonicalLift_injective (F.slice β) T hT (P.val v)
  let patch (v : Fin (m + 1)) := (firstTreeCanonicalInputData L M (q v)).2.2
  let matrix (w : LiquidHoneycombWeights) (v : Fin (m + 1)) :=
    rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (q v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T w y)
  let coef (w : LiquidHoneycombWeights) (v : Fin (m + 1)) :=
    (-1 : ℂ) ^ rgPlanarPatternSize (q v).1 * firstTreeCanonicalInputCoefficient Q w y (q v)
  let cov := witnessMovingPhysicalSiteCovariance T Fst z y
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
    funext fun v => torusFirstTrees_project_canonicalLift (F.slice β) T hT (P.val v)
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
theorem lastMode_movingUltraviolet_regularPhysicalRowError_with_scaledReserve_diag
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily Ξ) (hHpos : 0 < F.shapeConstant)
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
      ∀ (Fst : DressedDispersionSourceFastFamily), LastModeMovingFastBounds Fst a₀ C₀ Cfast →
      ∀ {ι : Type*} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf),
      pressure ≤ freeDimerPressure D.weights → C₁.scale ≤ Cf.scale →
      Cf.ordinaryMass = C₁.ordinaryMass → Cf.rowExponent = C₁.rowExponent →
      Cf.rowMass = C₁.rowMass → Cf.externalExponent = C₁.externalExponent →
      Cf.externalMass = C₁.externalMass →
      r * lastMode_ultravioletExteriorCost Cf * Real.sqrt Cf.scale ≤ pressure / 128 →
      firstStepFamilyExternalCostConstant Cf (2 * Real.exp 1 * r) *
      Real.sqrt Cf.scale ≤ pressure / 32 →
      LastModeMovingRegularPhysicalRowBound (F.slice β) β Fst D sites r L (matching D.weights) a cD C c := by
  obtain ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, hReserve, hregular⟩ :=
    lastMode_movingUltraviolet_regularChartError_with_scaledReserve_diag F hHpos hexistence hparity
      pressure hp C₁ a₀ C₀ Cfast ha₀ hC₀ sites r hr
  obtain ⟨_, _, _, _, _, _, hbulk⟩ :=
    lastMode_movingPhysicalBulkRow_outputCollisionTail_uniform_of_cutoffFloor_diag F hexistence hparity pressure hp C₁ r hr.le
  refine ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, hReserve, ?_⟩
  filter_upwards [hregular, hbulk] with β hregular hbulk
  intro Fst hfast ι Cf D hpD hfloor hord hrowExp hrowMass hextExp hextMass hRegularCost hPlanarCost
  let M := matching D.weights
  intro hβ ξ hξ Q T hT cut hprofile y hy₀ hy₁ hy₂ z member hbare hw hf hd hm d out hout
    Γ V x weight Regular p hInj torus decay
  have hFshape : 0 < F.shapeConstant := lt_of_lt_of_le (F.slice β).shapeConstant_pos (F.shapeConstant_bound β hβ)
  obtain ⟨hdet, planar, hplanar, herr⟩ :=
    hregular Fst hfast D hpD hfloor hord hrowExp hrowMass hextExp hextMass hRegularCost hβ ξ hξ Q T hT cut hprofile y hy₀ hy₁ hy₂ z member hbare hw hf hd hm out hout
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
        (rgPlanarPatternSize (p P j) : ℝ) < (18 * (F.slice β).shapeConstant)⁻¹ * (T.scale : ℝ) := by
      dsimp only [p]
      rw [← (F.slice β).planarLift_size T hT]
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
theorem lastMode_movingUltraviolet_regularSummedPhysicalError_with_scaledReserve_diag
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily Ξ) (hHpos : 0 < F.shapeConstant)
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
      ∀ (Fst : DressedDispersionSourceFastFamily), LastModeMovingFastBounds Fst a₀ C₀ Cfast →
      ∀ {ι : Type*} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf),
      pressure ≤ freeDimerPressure D.weights → C₁.scale ≤ Cf.scale →
      Cf.ordinaryMass = C₁.ordinaryMass → Cf.rowExponent = C₁.rowExponent →
      Cf.rowMass = C₁.rowMass → Cf.externalExponent = C₁.externalExponent →
      Cf.externalMass = C₁.externalMass →
      r * lastMode_ultravioletExteriorCost Cf * Real.sqrt Cf.scale ≤ pressure / 128 →
      firstStepFamilyExternalCostConstant Cf (2 * Real.exp 1 * r) *
      Real.sqrt Cf.scale ≤ pressure / 32 →
      LastModeMovingRegularSummedPhysicalBound (F.slice β) β Fst D sites r L (matching D.weights) a cD C c := by
  obtain ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, hReserve, herr⟩ :=
    lastMode_movingUltraviolet_regularPhysicalRowError_with_scaledReserve_diag F hHpos hexistence hparity pressure hp C₁ a₀ C₀ Cfast ha₀ hC₀ sites r hr
  refine ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, hReserve, ?_⟩
  filter_upwards [herr] with β herr
  intro Fst hfast ι Cf D hpD hfloor hord hrowExp hrowMass hextExp hextMass hRegularCost hPlanarCost
  let M := matching D.weights
  intro hβ ξ hξ Q T hT cut hprofile y hy₀ hy₁ hy₂ z member hbare hw hf hd hm d out htuple
    Γ V x weight Regular p hInj torus decay bulk
  have hFshape : 0 < F.shapeConstant := lt_of_lt_of_le (F.slice β).shapeConstant_pos (F.shapeConstant_bound β hβ)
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
      herr Fst hfast D hpD hfloor hord hrowExp hrowMass hextExp hextMass hRegularCost hPlanarCost hβ ξ hξ Q T hT cut hprofile y hy₀ hy₁ hy₂ z member hbare hw hf hd hm out out.injective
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
theorem lastMode_movingUltraviolet_physicalRegularChartError_with_scaledReserve_diag
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily Ξ) (hHpos : 0 < F.shapeConstant)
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
      ∀ (Fst : DressedDispersionSourceFastFamily), LastModeMovingFastBounds Fst a₀ C₀ Cfast →
      ∀ {ι : Type*} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf),
      pressure ≤ freeDimerPressure D.weights → C₁.scale ≤ Cf.scale →
      Cf.ordinaryMass = C₁.ordinaryMass → Cf.rowExponent = C₁.rowExponent →
      Cf.rowMass = C₁.rowMass → Cf.externalExponent = C₁.externalExponent →
      Cf.externalMass = C₁.externalMass →
      r * lastMode_ultravioletExteriorCost Cf * Real.sqrt Cf.scale ≤ pressure / 128 →
      firstStepFamilyExternalCostConstant Cf (2 * Real.exp 1 * r) *
      Real.sqrt Cf.scale ≤ pressure / 32 →
      LastModeMovingPhysicalRegularChartBound (F.slice β) β Fst D sites r L (matching D.weights) a cD C c := by
  obtain ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, hReserve, herr⟩ :=
    lastMode_movingUltraviolet_regularSummedPhysicalError_with_scaledReserve_diag F hHpos hexistence hparity pressure hp C₁ a₀ C₀ Cfast ha₀ hC₀ sites r hr
  refine ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, hReserve, ?_⟩
  filter_upwards [herr] with β herr
  intro Fst hfast ι Cf D hpD hfloor hord hrowExp hrowMass hextExp hextMass hRegularCost hPlanarCost
  let M := matching D.weights
  intro hβ ξ hξ Q T hT cut hprofile y hy₀ hy₁ hy₂ S hF member hbare hw hf hd hm d out htuple
    Γ x Regular p hInj torus decay bulk torusCoeff bulkCoeff b v nsite fourier rB rW scale
    balanced τ hτ κ ρ s hρ hs hradius hweight rows bulkBalanced
  have hFshape : 0 < F.shapeConstant := lt_of_lt_of_le (F.slice β).shapeConstant_pos (F.shapeConstant_bound β hβ)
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
    have h := herr Fst hfast D hpD hfloor hord hrowExp hrowMass hextExp hextMass hRegularCost hPlanarCost hβ ξ hξ Q T hT cut hprofile y hy₀ hy₁ hy₂
    subst Fst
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

end

end TiltedIsing.Impl.RG.Weak51

