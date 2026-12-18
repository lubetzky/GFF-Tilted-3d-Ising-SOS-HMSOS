-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSignedHistoryWindingMass
import all TiltedIsing.Impl.Reference.PositionPlaneSubsetMass
import TiltedIsing.Impl.Reference.PositionTorusSubsetEngineering
import TiltedIsing.Impl.RG.WardAbsoluteSubsetMass
import Mathlib.Tactic

/-! # Winding bound for a retained subset at the window ratio -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann
open Packet7R1 GMT20Parameters
open TiltedIsing.Impl.RG.Weak51.WardMerger

/-- The summed signed defect of one retained subset has the ordinary
engineering budget with one volume tail and a linear tree-order factor. -/
theorem selectedWindowRetainedSubset_signedWinding_engineeringMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ηmax : ℝ) (hηmax : 0 < ηmax) :
    ∃ B Γ C η c κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < C ∧ 0 < η ∧ η ≤ ηmax ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (zIn : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖zIn‖ < 1/4 →
      ∀ (L : ℝ), 1 ≤ R*L →
      let T := (packet7InitialRadius D / 2) * L
      ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        {β : ∀ i, Fin (f i) → Bool × Bool} (K : NativePositionRetainedSubset f β)
        (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2)),
        (∀ i l, (dirs i l).length ≤ 2) →
        ∀ (keepSource : Fin m → Σ i, Fin (src i))
          (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) (a : ℝ), 0 ≤ a →
        ∀ (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation],
        let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ k, inputScale k ^ (f k / 2)
        let M := ∏ i, ∫⁻ y, referencePlanar_steinerWeight (κ+η) (R • y) ∂(U i).variation
        (∀ i, (∫⁻ y, referencePlanar_steinerWeight (κ+η) (R • y) ∂(U i).variation) < ⊤) →
        (∀ i, Nonempty (Fin (f i) ⊕ Fin (src i))) →
        let tor := K.coefficient (selectedTorusGeometryAtRatio D zIn j L) root dirs keepSource U
          inputScale orderFactor
        let pla := K.coefficient (nativePositionShellGeometryPAtRatio D j zIn) root dirs keepSource U
          inputScale orderFactor
        ENNReal.ofReal ((a*Real.sqrt R)^K.degree * R^(ordinaryJetOrder (K.directions dirs))) *
          (∫⁻ z, referenceUV_torusSteinerWeight (R*T) κ (R • z) ∂(tor-pla).variation) ≤
          ENNReal.ofReal ((2*(r : ℝ)+C)*Real.exp (-c*Real.sqrt (R*L))) *
          (M * (‖factor‖ₑ * ENNReal.ofReal ((Real.sqrt R)^(∑ k, f k) *
            R^(∑ k, ordinaryJetOrder (dirs k)) / R^(2*r))) *
          ((Nat.card (JetKernelOneStepAssignedWickTrees (fun l => f l-(K.slots l).card)) : ℝ≥0∞) *
            ENNReal.ofReal (a^K.degree * B^r * Γ^(K.pairs-r)))) := by
  classical
  obtain ⟨B, C, η, c, κ₀, hB, hC, hη, hηCap, hc, hκ₀, hHistory⟩ :=
    selectedWindowPlacedHistory_signedRow_windingMass_le P ηmax hηmax
  let G := (5/4 : ℝ)*(384/Real.pi^2)
  let Γ := max 1 (16*G)
  refine ⟨16*B, Γ, C, η, c, κ₀, by positivity, le_max_left _ _, hC, hη, hηCap, hc, hκ₀, ?_⟩
  intro i zIn j D R hz L hrL T _ _ κ hκ hcap r m f src β K root dirs hDirs
    keepSource inputScale orderFactor a ha U _ factor M hWin hSlots tor pla
  let A := K.occurrences
  let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  by_cases hPairs : r ≤ K.pairs
  · let χ (h : Fin K.pairs) := (β (K.pick (.inl h)).1 (K.pick (.inl h)).2).1
    let ψ (h : Fin K.pairs) := (β (K.pick (.inr (.inl h))).1 (K.pick (.inr (.inl h))).2).1
    let d (h : Fin K.pairs) := dirs (K.pick (.inl h)).1 (K.pick (.inl h)).2
    let e (h : Fin K.pairs) := dirs (K.pick (.inr (.inl h))).1 (K.pick (.inr (.inl h))).2
    let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0, K.degree_pos⟩
    let row (geom : NativePositionShellGeometry) (H : Hist) :=
      nativePositionPlacedHistoryRow geom A K.pick H root χ ψ dirs keepSource anchor U factor
    let Wout (z : (Fin K.degree ⊕ Fin m) → ℝ × ℝ) := referenceUV_torusSteinerWeight (R*T) κ (R • z)
    let F := ENNReal.ofReal ((2*(r : ℝ)+C)*Real.exp (-c*Real.sqrt (R*L)))
    let cost := ‖factor‖ₑ * ENNReal.ofReal (B/R)^r * ENNReal.ofReal ((G*R)^(K.pairs-r)) *
      ENNReal.ofReal ((2*R)^(ordinaryJetOrder d + ordinaryJetOrder e))
    let diff (H : Hist) := row (selectedTorusGeometryAtRatio D zIn j L) H -
      row (nativePositionShellGeometryPAtRatio D j zIn) H
    have hEach (H : Hist) : (∫⁻ z, Wout z ∂(diff H).variation) ≤ (F*M) * cost := by
      let n := H.1.val.toList.length
      have hN : n = r := wickSpanningTrees_toList_length H.1.val H.1.property
      have hDeg : K.pairs-n ≤ K.pairs-r := by rw [hN]
      let ks (h : Fin n) := (d (jetKernelOneStepHistoryBlackEmbedding H.2.val h)).length +
        (e (jetKernelOneStepHistoryWhiteEmbedding H.2.val h)).length
      let kr := (∑ h, (d (contractionResidualBlack H.2.val h)).length) +
        ∑ h, (e (contractionResidualWhite H.2.val h)).length
      let Q := ENNReal.ofReal ((4/5 : ℝ)^(K.pairs-r))
      let Q' := ENNReal.ofReal ((5/4 : ℝ)^(K.pairs-r))
      have hInv : Q'*Q = 1 := by
        dsimp only [Q', Q]
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, show (5/4:ℝ)*(4/5) = 1 by norm_num,
          one_pow, ENNReal.ofReal_one]
      have hWind := hHistory i zIn j hz L κ hrL hκ hcap K H root χ ψ dirs hDirs hSlots
        keepSource anchor U factor hDeg hWin
      change Q * (∫⁻ z, Wout z ∂(diff H).variation) ≤
        F * (M * ‖factor‖ₑ * ENNReal.ofReal (((384/Real.pi^2)*R)^(K.pairs-n) * (2*R)^kr) *
          ∏ h : Fin n, ENNReal.ofReal (B*R^(1+ks h)/R^2)) at hWind
      have hLine : (∏ h : Fin n, ENNReal.ofReal (B*R^(1+ks h)/R^2)) =
          ∏ h : Fin n, ENNReal.ofReal (B*R^(ks h)/R) := by
        apply Finset.prod_congr rfl
        intro h _
        congr 1
        rw [pow_add R 1 (ks h), pow_one]
        field_simp [hR.ne']
      rw [hLine] at hWind
      have hCost := planeHistory_line_cost_le H.2.val d e B R hB.le hR
      change (∏ h : Fin n, ENNReal.ofReal (B*R^(ks h)/R)) *
        ENNReal.ofReal (((384/Real.pi^2)*R)^(K.pairs-n) * (2*R)^kr) ≤ _ at hCost
      calc
        _ = Q' * (Q * (∫⁻ z, Wout z ∂(diff H).variation)) := by rw [← mul_assoc, hInv, one_mul]
        _ ≤ Q' * (F * (M * ‖factor‖ₑ *
            ((∏ h : Fin n, ENNReal.ofReal (B*R^(ks h)/R)) *
              ENNReal.ofReal (((384/Real.pi^2)*R)^(K.pairs-n) * (2*R)^kr)))) := by
          exact (mul_le_mul' le_rfl hWind).trans_eq (by ac_rfl)
        _ ≤ Q' * (F * (M * ‖factor‖ₑ * ENNReal.ofReal
            ((B/R)^n * ((384/Real.pi^2)*R)^(K.pairs-n) *
              (2*R)^(ordinaryJetOrder d + ordinaryJetOrder e)))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hCost))
        _ = _ := by
          dsimp only [cost]
          rw [hN, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          have hG : Q' * ENNReal.ofReal (((384/Real.pi^2)*R)^(K.pairs-r)) =
              ENNReal.ofReal ((G*R)^(K.pairs-r)) := by
            dsimp only [Q']
            rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
            congr 2
            dsimp only [G]
            ring
          calc
            _ = (Q' * ENNReal.ofReal (((384/Real.pi^2)*R)^(K.pairs-r))) *
                ((F*M) * ‖factor‖ₑ * ENNReal.ofReal ((B/R)^r) *
                  ENNReal.ofReal ((2*R)^(ordinaryJetOrder d + ordinaryJetOrder e))) := by ac_rfl
            _ = _ := by rw [hG, ENNReal.ofReal_pow (div_nonneg hB.le hR.le)]; ac_rfl
    have hCap (l : Fin (r+1)) :
        Nat.card {v : Fin K.pairs ⊕ Fin K.pairs //
          Sum.elim A.blackVertex A.whiteVertex v = l} = f l-(K.slots l).card := by
      let p := Classical.choice (centeredProjected_placement_exists K.slots)
      rw [← p.property.2]
      exact referenceUV_torusPlaced_capacity β p.val K.balanced l
    have hCard := jetKernelOneStep_wick_histories_card_le A.blackVertex A.whiteVertex
    rw [funext hCap] at hCard
    have hDiff : tor - pla = ∑ H : Hist, diff H := by
      change (∑ H : Hist, row _ H) - (∑ H : Hist, row _ H) = _
      rw [← Finset.sum_sub_distrib]
    rw [hDiff]
    refine (K.engineeringMass_le_of_historyMass hPairs dirs hDirs a B G R Γ ha hB.le
      (by dsimp only [G]; positivity) hR (le_max_right _ _) (F*M) _ factor ?_).trans_eq (by dsimp only [F]; ac_rfl)
    calc
      _ ≤ ∑ H : Hist, ∫⁻ z, Wout z ∂(diff H).variation :=
        referenceUV_weightedVariation_finsetSum_le Finset.univ diff Wout
      _ ≤ ∑ _ : Hist, (F*M) * cost := Finset.sum_le_sum fun H _ => hEach H
      _ = (F*M) * ((Fintype.card Hist : ℝ≥0∞) * cost) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        ac_rfl
      _ ≤ _ := by
        unfold Hist
        rw [← Nat.card_eq_fintype_card]
        exact mul_le_mul' le_rfl (mul_le_mul' (by exact_mod_cast hCard)
          (by simpa only [cost, mul_assoc] using (le_rfl : cost ≤ cost)))
  · letI : IsEmpty Hist := ⟨fun H => by
      have hN := wickSpanningTrees_toList_length H.1.val H.1.property
      have hLe := contractionHistory_le H.2.val
      omega⟩
    have hZero : tor - pla = 0 := by
      unfold tor pla NativePositionRetainedSubset.coefficient
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    simp only [hZero, VectorMeasure.variation_zero, lintegral_zero_measure, mul_zero, zero_le]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
