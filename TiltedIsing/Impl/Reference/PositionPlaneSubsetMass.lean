-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellSubsets
public import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import TiltedIsing.Impl.Reference.PositionPlaneTrimMass
import TiltedIsing.Impl.Reference.LabelledHistoryMass
import TiltedIsing.Impl.RG.ReferenceUVBranchingVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusShellCapacity
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import TiltedIsing.Impl.RG.JetKernelOneStepHistorySum
import Mathlib.Tactic

/-! # Finite signed sums of plane histories at a Wick subset -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem planeHistory_line_cost_le {q n : ℕ}
    (H : ContractionHistory q n) (d e : Fin q → List (Fin 2))
    (B R : ℝ) (hB : 0 ≤ B) (hR : 0 < R) :
    let k (h : Fin n) := (d (jetKernelOneStepHistoryBlackEmbedding H h)).length +
      (e (jetKernelOneStepHistoryWhiteEmbedding H h)).length
    let residual := (∑ h, (d (contractionResidualBlack H h)).length) +
      (∑ h, (e (contractionResidualWhite H h)).length)
    (∏ h : Fin n, ENNReal.ofReal (B*R^(k h)/R)) *
        ENNReal.ofReal (((384/Real.pi^2)*R)^(q-n) * (2*R)^residual) ≤
      ENNReal.ofReal ((B/R)^n * ((384/Real.pi^2)*R)^(q-n) *
        (2*R)^((∑ h, (d h).length) + ∑ h, (e h).length)) := by
  intro k residual
  have hLine (h : Fin n) : B*R^(k h)/R ≤ (B/R)*(2*R)^(k h) := by
    rw [mul_div_right_comm]
    gcongr
    linarith
  refine (mul_le_mul' (Finset.prod_le_prod fun h _ => ENNReal.ofReal_le_ofReal (hLine h))
    le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity)]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hOrder : (∑ h, (d h).length) + (∑ h, (e h).length) = (∑ h, k h) + residual :=
    labelledHistory_contracted_order H d e
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum, hOrder, pow_add (2*R) (∑ h, k h) residual]
  exact mul_mul_mul_comm _ _ _ _

/-- For the plane covariance, each shared subset coefficient has finite
variation and the assigned Wick-tree budget. The selected lines and
the residual minor together pay every contracted derivative. -/
theorem selectedPositionPlaneRetainedSubset_weightedMass_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        {β : ∀ i, Fin (f i) → Bool × Bool} (K : NativePositionRetainedSubset f β)
        (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i))
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ),
        (∀ i, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U i).variation) < ⊤) →
        let d (h : Fin K.pairs) := dirs (K.pick (.inl h)).1 (K.pick (.inl h)).2
        let e (h : Fin K.pairs) := dirs (K.pick (.inr (.inl h))).1 (K.pick (.inr (.inl h))).2
        let kCon := (∑ h, (d h).length) + ∑ h, (e h).length
        let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k / 2)
        let C := ‖factor‖ₑ * ENNReal.ofReal ((B/R)^r * ((384/Real.pi^2)*R)^(K.pairs-r) * (2*R)^kCon)
        let ν := K.coefficient (nativePositionShellGeometryP D g j)
            root dirs keepSource U inputScale orderFactor
        IsFiniteMeasure ν.variation ∧
        (∫⁻ z, referencePlanar_steinerWeight κ (R • z) ∂ν.variation) ≤
          (∏ k, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U k).variation) *
            ((Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f l-(K.slots l).card)) : ℝ≥0∞) * C) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hBound⟩ := selectedPositionPlanePlacedHistory_weightedCoefficient P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap r m f src β K root dirs hDirs hSlots keepSource U inputScale orderFactor hWin
    d e kCon factor C ν
  let A := K.occurrences
  let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  have : ∀ k : Fin (r+1), IsFiniteMeasure (U k).variation := by
    intro k
    have := hSlots k
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ hκ (R • y)).trans_lt (hWin k)
  let χ (a : Fin K.pairs) := (β (K.pick (.inl a)).1 (K.pick (.inl a)).2).1
  let ψ (a : Fin K.pairs) := (β (K.pick (.inr (.inl a))).1 (K.pick (.inr (.inl a))).2).1
  let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0, K.degree_pos⟩
  let stepRow (H : Hist) := nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j)
    A K.pick H root χ ψ dirs keepSource anchor U factor
  let Win (k : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U k).variation
  let Wout (z : (Fin K.degree ⊕ Fin m) → ℝ × ℝ) := referencePlanar_steinerWeight κ (R • z)
  have hR : 0 < R := by dsimp [R]; positivity
  have hHistory (H : Hist) :
      IsFiniteMeasure (stepRow H).variation ∧
      (∫⁻ z, Wout z ∂(stepRow H).variation) ≤ (∏ k, Win k) * C := by
    have h := hBound i g j hz κ hκ hcap A K.pick rfl rfl H root χ ψ dirs hDirs hSlots keepSource anchor
      U factor hWin
    refine ⟨h.1, h.2.trans ?_⟩
    refine mul_le_mul' le_rfl ?_
    rw [mul_assoc]
    unfold C
    refine mul_le_mul' le_rfl ?_
    have hCount : H.1.val.toList.length = r :=
      wickSpanningTrees_toList_length H.1.val H.1.property
    have hCost := planeHistory_line_cost_le H.2.val d e B R hB.le hR
    exact hCost.trans_eq (by rw [hCount])
  change IsFiniteMeasure (∑ H : Hist, stepRow H).variation ∧
    (∫⁻ z, Wout z ∂(∑ H : Hist, stepRow H).variation) ≤ (∏ k, Win k) * (_ * C)
  have : IsFiniteMeasure (∑ H : Hist, (stepRow H).variation) := by
    constructor
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr (fun H _ => (hHistory H).1.measure_univ_lt_top)
  refine ⟨isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ stepRow), ?_⟩
  refine (referenceUV_weightedVariation_finsetSum_le Finset.univ stepRow Wout).trans ?_
  calc
    _ ≤ ∑ H : Hist, (∏ k, Win k) * C := Finset.sum_le_sum fun H _ => (hHistory H).2
    _ = (∏ k, Win k) * ((Fintype.card Hist : ℝ≥0∞) * C) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      ac_rfl
    _ ≤ _ := by
      let p := Classical.choice (centeredProjected_placement_exists K.slots)
      have hCapacity (l : Fin (r+1)) :
          Nat.card {v : Fin K.pairs ⊕ Fin K.pairs //
            Sum.elim A.blackVertex A.whiteVertex v = l} = f l-(K.slots l).card := by
        rw [← p.property.2]
        exact referenceUV_torusPlaced_capacity β p.val K.balanced l
      have hCard := jetKernelOneStep_wick_histories_card_le A.blackVertex A.whiteVertex
      rw [funext hCapacity] at hCard
      unfold Hist
      rw [← Nat.card_eq_fintype_card]
      exact mul_le_mul' le_rfl (mul_le_mul' (by exact_mod_cast hCard) le_rfl)

end TiltedIsing.Impl.Reference.Packet7R1
