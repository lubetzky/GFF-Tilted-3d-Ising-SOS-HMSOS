-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioOrdinaryLists
import TiltedIsing.Impl.RG.FiniteWindowStagedBaseCumulant

/-! # The absolute ordinary bound for a signed outgoing shell -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TwoRun

/-- The signed normalized field log at a prescribed ratio has a uniform
ordinary bound after field division. The spatial price is paid on the
incoming presentation and the vacuum series supplies the signed readout. -/
theorem stagedNormalizedStep_ordinaryCost_le_of_prescribedRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ A Γ : ℝ, 0 < κ₀ ∧ 1 ≤ A ∧ 1 ≤ Γ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z d : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
      let C := stagedShellCov w j z
      ‖z‖ ≤ 1/2 → ‖d‖ ≤ 9/8 → 1 ≤ stagedScale j*L → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ H : ℝ, 16 * Real.sqrt Γ ≤ H → ∀ t : ℝ, 0 < t → 2*A*t ≤ 1/2 →
      ∀ X : PreparedCoords w, X ∈ PreparedTame w →
      stagedOrdinaryNuExt w H κ j X ≤ ENNReal.ofReal t →
      Summable (fun n => ‖scalarPart (stepLogCoefficient C
        (substitute (packet9ShellOfCoordinates X)) n)‖) →
      scalarPart (integrate C (packet9ShellOfCoordinates X)) ≠ 0 →
      stagedOrdinaryNuExt w H κ (j+1) (stagedFieldDivision w d (fun U =>
        (basis _).coord U (logNormalized (integrate C (packet9ShellOfCoordinates X))))) ≤
        ENNReal.ofReal (16*t) := by
  classical
  obtain ⟨κ₀, A, Γ, hκ₀, hA, hΓ, hBound⟩ := stagedOrdinaryCumulantCoords_outgoing_le_of_list P
  refine ⟨κ₀, A, Γ, hκ₀, hA, hΓ, ?_⟩
  intro i z d j L hL N w C hz hd hR κ hκ hκ₀' H hH t ht htA X hX hCost hVac hNonzero
  have hFinite : stagedOrdinaryNuExt w H κ j X < ENNReal.ofReal (2*t) :=
    hCost.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2*t)).2 (by linarith))
  have hPres := hFinite
  unfold stagedOrdinaryNuExt at hPres
  simp only [iInf_lt_iff] at hPres
  obtain ⟨l, hXl, hl⟩ := hPres
  let a := 2*t
  let q := A*a
  have ha : 0 < a := by dsimp [a]; positivity
  have hq : q ≤ 1/2 := by dsimp only [q,a]; linarith [htA]
  have hq₀ : 0 ≤ q := mul_nonneg (zero_le_one.trans hA) ha.le
  let v (p : ℕ) := stagedOrdinaryCumulantCoords w C p (fun _ => X)
  let M : ℕ → ℝ := fun
    | 0 => 0
    | r+1 => 4*a*q^r
  have hM : Summable M := (summable_nat_add_iff 1).mp
    ((summable_geometric_of_lt_one hq₀ (hq.trans_lt (by norm_num))).mul_left (4*a))
  have hM₀ : ∀ p, 0 ≤ M p := fun p => by cases p <;> dsimp [M] <;> positivity
  have hRange :
      stagedOrdinaryNuExt w H κ (j+1) (stagedFieldDivision w d (fun U => (basis _).coord U
        (logNormalized (integrate C (packet9ShellOfCoordinates X))))) ≤ ENNReal.ofReal (∑' p, M p) := by
    refine stagedNormalizedStep_ordinaryCost_le_of_conservingOrderMass w C d j H κ X hX
      ?_ hVac hNonzero v M hM hM₀ ?_ ?_ ?_
    · exact hCost.trans_lt ENNReal.ofReal_lt_top
    · intro p U hU
      by_contra h
      apply hU
      exact ite_eq_right h
    · intro p U hU
      exact ite_eq_left hU
    · intro p
      cases p with
      | zero =>
        have hZero : v 0 = 0 := by
          funext U
          unfold v stagedOrdinaryCumulantCoords
          split_ifs
          · rw [stagedCumulantTestWithCovariance_diag w C U 0 X]
            simp [stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
          · rfl
        rw [hZero, map_zero]
        refine (stagedOrdinaryNuExt_le w H κ (j+1) [] (a := 0)
          (by simp [stagedOrdinaryListValue])).trans ?_
        simp
      | succ r =>
        have h := hBound i z d j L hL N hz hd hR κ hκ hκ₀' H hH r l (hl.trans ENNReal.ofReal_lt_top)
        rw [hXl] at h
        refine h.trans ((mul_le_mul' le_rfl (pow_le_pow_left' hl.le _)).trans_eq ?_)
        show _ = ENNReal.ofReal (4*a*q^r)
        rw [← ENNReal.ofReal_pow ha.le, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp only [q]
        ring
  refine hRange.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hM.tsum_eq_zero_add, show M 0 = 0 from rfl, zero_add]
  change ∑' r, 4*a*q^r ≤ 16*t
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ (hq.trans_lt (by norm_num))]
  have hh : (1 - q)⁻¹ ≤ 2 :=
    (inv_anti₀ (by norm_num : (0 : ℝ) < 1/2) (by linarith : 1/2 ≤ 1 - q)).trans_eq (by norm_num)
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by dsimp [a]; ring)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
