-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalBudget
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularChartSeries
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularLift
import TiltedIsing.Impl.RG.FirstTreesPatternRooting
import Mathlib.Tactic

/-! # Summing the signed ultraviolet chart budgets over thin and fat labels -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Filter
open scoped Classical ENNReal Topology

private theorem signedNodeBudget_eq {n t : ℕ} (S : SelectedPatchSupport n t)
    (j : ℕ) (coef det : ℂ) (c₀ B₀ reserve : ℝ) :
    lastMode_movingVacuumNodeBudget S ((-1 : ℂ) ^ j * coef) det c₀ B₀ reserve =
      lastMode_movingVacuumNodeBudget S coef det c₀ B₀ reserve := by
  simp only [lastMode_movingVacuumNodeBudget, norm_div, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul]

private theorem labelledTreeBudget_le {I X : Type*} {m : ℕ}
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

/-- The canonical projected patches have one pressure budget for all the
regular tuples. The signs in the actual torus inputs preserve the chart
budget, and summing over the independent thin and fat labels gives the
activity of the regular torus tree series (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The numerical bounds are uniform in the recorded exterior cutoff. -/
theorem lastMode_movingUltraviolet_regularTupleBudget_uniform_of_recordedCutoff
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (B₀ : ℝ) (hB₀ : 1 ≤ B₀) :
    let c₀ := Real.sqrt (pressure / 16)
    ∃ L : ℕ+, ∃ matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching,
      ∃ K₀ : ℝ, 1 ≤ K₀ ∧
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
        {ι : Type*} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf),
      let w := D.weights
      pressure ≤ freeDimerPressure w →
      let M := matching w
      ∀ (T : RGTorusShape) (hT : T ∈ A.tori) {m : ℕ}
        (P : Fin (m + 1) → TorusFirstTreesSmallPattern A T),
      (∀ v, (rgTorusPatternSize (P v).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)) →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ reserve : ℝ, reserve ≤ pressure / 16 →
      let Γ := torusFirstStepModePeriodLattice T
      let mode (v : QuotientHexVertex (rgPeriodLattice T.basis)) : QuotientHexVertex Γ :=
        (torusFirstStepModeQuotientEquiv T (-v.1), v.2)
      let support (P : TorusFirstTreesSmallPattern A T) := (rgTorusPatternSupport P.val).image mode
      let lift (P : TorusFirstTreesSmallPattern A T) := A.planarLift T hT P.val P.property
      let activity (P : TorusFirstTreesSmallPattern A T) :=
        lastMode_movingVacuumActiveActivity Q K₀ pressure (lift P)
      let edge u v := 2 * lastMode_movingVacuumSupportEdge D Γ u v
      let p (v : Fin (m + 1)) (b : Bool) : FirstTreeCanonicalInput := (lift (P v), b)
      let patch v b := (firstTreeCanonicalInputData L M (p v b)).2.2
      let coef v b := (-1 : ℂ) ^ rgPlanarPatternSize (lift (P v)) *
        firstTreeCanonicalInputCoefficient Q w y (p v b)
      let det v b := (rgTorusPatchMatrix
        (torusFirstStepCanonicalProjectedPatch T L M (p v b)
          (torusFirstTrees_canonicalLift_injective A T hT (P v)))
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
    lastMode_movingVacuum_canonicalBudget_uniform_of_pressureFloor A hexistence hparity
      pressure hp B₀ hB₀
  refine ⟨L, matching, K₀, hK₀, ?_⟩
  filter_upwards [hbudget] with β hbudget
  intro hβ ξ hξ Q ι Cf D w hw M T hT m P hsize y hy₀ hy₁ hy₂ reserve hreserve
    Γ mode support lift activity edge p patch coef det cost
  have hsmall (v : Fin (m + 1)) :
      (rgPlanarPatternSize (lift (P v)) : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ) := by
    unfold lift
    rw [← A.planarLift_size T hT (P v).val (P v).property]
    exact hsize v
  have hlocal (v : Fin (m + 1)) (b : Bool) :=
    hbudget hβ ξ hξ Q w hw hT (p v b) (torusFirstTrees_canonicalLift_injective A T hT (P v))
      (hsmall v) y hy₀ hy₁ hy₂ reserve hreserve
  refine ⟨?_, ?_, ?_⟩
  · intro v b h
    dsimp only [det]
    exact (hlocal v b).1 (fun hz => h (by simp only [coef, hz, mul_zero]))
  · intro v b
    unfold patch
    rw [firstTreeCanonicalInputData_support]
    have hp := lastMode_movingVacuum_projectedSupport T (lift (P v))
      (torusFirstTrees_canonicalLift_injective A T hT (P v))
    rw [torusFirstTrees_project_canonicalLift A T hT (P v)] at hp
    exact hp
  · let E (v : Fin (m + 1)) (b : Bool) : ℝ≥0∞ :=
      if b then
        if Q.planarFatPart (lift (P v)) = 0 then 0
        else ENNReal.ofReal (Real.exp ((-pressure / 2) * (rgPlanarPatternSize (lift (P v)) : ℝ)))
      else firstTreeThinPatternActivity A β K₀ (lift (P v))
    let node v b := lastMode_movingVacuumNodeBudget (patch v b) (coef v b) (det v b) c₀ B₀ reserve
    have hn (v : Fin (m + 1)) (b : Bool) : 0 ≤ node v b :=
      lastMode_movingVacuumNodeBudget_nonneg _ _ _ _ _ _ (zero_le_one.trans hB₀)
    have hnode (v : Fin (m + 1)) (b : Bool) : ENNReal.ofReal (node v b) ≤ E v b := by
      have hs : node v b = lastMode_movingVacuumNodeBudget (patch v b)
          (firstTreeCanonicalInputCoefficient Q w y (p v b)) (det v b) c₀ B₀ reserve :=
        signedNodeBudget_eq _ _ _ _ _ _ _
      have hb : ENNReal.ofReal (node v b) ≤
          if b then firstTreeFatPatternActivity A β ξ pressure (lift (P v))
          else firstTreeThinPatternActivity A β K₀ (lift (P v)) := by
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
    exact labelledTreeBudget_le P support activity edge cost E hcost he

/-- The canonical projected patches have one pressure budget for all the
regular tuples. The signs in the actual torus inputs preserve the chart
budget, and summing over the independent thin and fat labels gives the
activity of the regular torus tree series (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltraviolet_regularTupleBudget_uniform_of_pressureFloor
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (B₀ : ℝ) (hB₀ : 1 ≤ B₀)
    (C₁ : FirstStepFamilyConstants) :
    let c₀ := Real.sqrt (pressure / 16)
    ∃ L : ℕ+, ∃ matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching,
      ∃ K₀ : ℝ, 1 ≤ K₀ ∧
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
        {ι : Type*} (D : FirstStepFamilyData ι C₁),
      let w := D.weights
      pressure ≤ freeDimerPressure w →
      let M := matching w
      ∀ (T : RGTorusShape) (hT : T ∈ A.tori) {m : ℕ}
        (P : Fin (m + 1) → TorusFirstTreesSmallPattern A T),
      (∀ v, (rgTorusPatternSize (P v).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)) →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ reserve : ℝ, reserve ≤ pressure / 16 →
      let Γ := torusFirstStepModePeriodLattice T
      let mode (v : QuotientHexVertex (rgPeriodLattice T.basis)) : QuotientHexVertex Γ :=
        (torusFirstStepModeQuotientEquiv T (-v.1), v.2)
      let support (P : TorusFirstTreesSmallPattern A T) := (rgTorusPatternSupport P.val).image mode
      let lift (P : TorusFirstTreesSmallPattern A T) := A.planarLift T hT P.val P.property
      let activity (P : TorusFirstTreesSmallPattern A T) :=
        lastMode_movingVacuumActiveActivity Q K₀ pressure (lift P)
      let edge u v := 2 * lastMode_movingVacuumSupportEdge D Γ u v
      let p (v : Fin (m + 1)) (b : Bool) : FirstTreeCanonicalInput := (lift (P v), b)
      let patch v b := (firstTreeCanonicalInputData L M (p v b)).2.2
      let coef v b := (-1 : ℂ) ^ rgPlanarPatternSize (lift (P v)) *
        firstTreeCanonicalInputCoefficient Q w y (p v b)
      let det v b := (rgTorusPatchMatrix
        (torusFirstStepCanonicalProjectedPatch T L M (p v b)
          (torusFirstTrees_canonicalLift_injective A T hT (P v)))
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
  obtain ⟨L, M, K₀, hK₀, H⟩ := lastMode_movingUltraviolet_regularTupleBudget_uniform_of_recordedCutoff
    A hexistence hparity pressure hp B₀ hB₀
  exact ⟨L, M, K₀, hK₀, H.mono fun _ H hβ ξ hξ Q _ D => H hβ ξ hξ Q D⟩

end TiltedIsing.Impl.Transfer
