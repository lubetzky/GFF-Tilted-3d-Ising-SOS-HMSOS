-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedPlacedDifference
import all TiltedIsing.Impl.Reference.PositionPlaneSubsetMass
import TiltedIsing.Impl.RG.ReferenceUVBranchingVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusShellCapacity
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import TiltedIsing.Impl.RG.JetKernelOneStepHistorySum
import Mathlib.Tactic

/-! # Weighted ratio variation across the Wick histories of one retained subset -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The finite signed Wick histories for a retained subset retain their
scale powers under a guarded change of ratio. -/
theorem selectedPositionPlaneRetainedSubset_weightedDifference_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z z' : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ‖z'‖ ≤ 1/4 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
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
        let C := ‖factor‖ₑ * (ENNReal.ofReal ((5*r+8) * ‖z-z'‖) *
          ENNReal.ofReal ((B/R)^r * ((384/Real.pi^2)*R)^(K.pairs-r) * (2*R)^kCon))
        let ν a := K.coefficient (nativePositionShellGeometryPAtRatio D j a)
            root dirs keepSource U inputScale orderFactor
        (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(ν z - ν z').variation) ≤
          (∏ k, ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U k).variation) *
            ((Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f l-(K.slots l).card)) : ℝ≥0∞) * C) := by
  classical
  obtain ⟨B, κ₀, hB, hκ₀, hBound⟩ := selectedPositionPlanePlacedHistoryAtRatio_weightedDifference P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j z z' D R hg hz hz' κ hκ hcap r m f src β K root dirs hDirs hSlots keepSource U inputScale orderFactor hWin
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
  let stepRow a (H : Hist) := nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j a)
    A K.pick H root χ ψ dirs keepSource anchor U factor
  let Win (k : Fin (r+1)) := ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U k).variation
  let Wout (z : (Fin K.degree ⊕ Fin m) → ℝ × ℝ) := referencePlanar_steinerWeight κ (R • z)
  have hR : 0 < R := by dsimp [R]; positivity
  have hHistory (H : Hist) :
      (∫⁻ x, Wout x ∂(stepRow z H - stepRow z' H).variation) ≤ (∏ k, Win k) * C := by
    have h := hBound i g j z z' hg hz hz' κ hκ hcap A K.pick rfl rfl H root χ ψ dirs hDirs hSlots
      keepSource anchor U factor hWin
    refine h.trans (mul_le_mul' le_rfl ?_)
    have hCount : H.1.val.toList.length = r :=
      wickSpanningTrees_toList_length H.1.val H.1.property
    have hCost := planeHistory_line_cost_le H.2.val d e B R hB.le hR
    dsimp only [C]
    rw [mul_assoc]
    apply mul_le_mul' le_rfl
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (5*(H.1.val.toList.length : ℝ)+8) * ‖z-z'‖)]
    refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl (hCost.trans_eq ?_))
    · rw [show (r : ℝ) = (H.1.val.toList.length : ℝ) from congrArg Nat.cast hCount.symm]
      ac_rfl
    · rw [hCount]
  change (∫⁻ x, Wout x ∂((∑ H : Hist, stepRow z H) - ∑ H : Hist, stepRow z' H).variation) ≤ _
  rw [← Finset.sum_sub_distrib]
  refine (referenceUV_weightedVariation_finsetSum_le Finset.univ
    (fun H => stepRow z H - stepRow z' H) Wout).trans ?_
  calc
    _ ≤ ∑ H : Hist, (∏ k, Win k) * C := Finset.sum_le_sum fun H _ => hHistory H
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

/-- Every signed retained-subset coefficient at a guarded prescribed ratio
has finite plane Steiner mass. -/
theorem selectedPositionPlaneRetainedSubset_weightedMass_lt_top_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        {β : ∀ i, Fin (f i) → Bool × Bool} (K : NativePositionRetainedSubset f β)
        (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i))
          (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ),
        (∀ i, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U i).variation) < ⊤) →
        let ν := K.coefficient (nativePositionShellGeometryPAtRatio D j z)
          root dirs keepSource U inputScale orderFactor
        (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂ν.variation) < ⊤ := by
  classical
  obtain ⟨κ₀, hκ₀, hMass⟩ := selectedPositionPlanePlacedHistoryAtRatio_weightedCoefficient P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g j z D R hg hz κ hκ hcap r m f src β K root dirs hDirs hSlots keepSource U
    inputScale orderFactor hWin ν
  let (k : Fin (r+1)) : IsFiniteMeasure (U k).variation := by
    let := hSlots k
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ hκ (R • y)).trans_lt (hWin k)
  let A := K.occurrences
  let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let χ (a : Fin K.pairs) := (β (K.pick (.inl a)).1 (K.pick (.inl a)).2).1
  let ψ (a : Fin K.pairs) := (β (K.pick (.inr (.inl a))).1 (K.pick (.inr (.inl a))).2).1
  let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0, K.degree_pos⟩
  let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k / 2)
  let row (H : Hist) := nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j z)
    A K.pick H root χ ψ dirs keepSource anchor U factor
  change (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(∑ H : Hist, row H).variation) < ⊤
  apply (referenceUV_weightedVariation_finsetSum_le Finset.univ row _).trans_lt
  exact ENNReal.sum_lt_top.mpr fun H _ => (hMass i g j z hg hz κ hκ hcap A K.pick rfl rfl H root
    χ ψ dirs hDirs hSlots keepSource anchor U factor hWin).2.2

end TiltedIsing.Impl.Reference.Packet7R1
