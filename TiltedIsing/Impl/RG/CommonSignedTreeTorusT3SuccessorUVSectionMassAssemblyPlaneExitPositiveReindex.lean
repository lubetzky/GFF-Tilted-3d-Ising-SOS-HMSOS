-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyNamedInputs
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRowChartMono
import Mathlib.Tactic

/-! # Reindex the positive-order plane-exit cap -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Transfer Weak51
open scoped Topology

local notation "Window" => ℕ × Finset HexVertex
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The joint-member plane cap supplies the physical component cap after restricting to positive
orders and reindexing `(k,j)` by `(k-1,j)`. The zero-order component is handled by its definition,
so the producer row is never required to vanish at order one. -/
theorem physicalT3_uvSectionS8_exitCapAtWindow_of_jointPlaneExitContract_positiveReindex
    {Data : ℝ → Type*} {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b)
    (T : ∀ β : ℝ, Data β → RGTorusShape)
    (rows : ∀ β : ℝ, (d : Data β) → UVSectionS8PhysicalRows P (Γ[T β d]))
    (comparisonExponent ρ Cd cd rate budget κwork planeBudget planeRate : ℝ)
    (hExponent : comparisonExponent ≤ κwork / 2) (hρ : 0 < ρ)
    (hCd : 0 ≤ Cd) (hPlaneBudget : 0 ≤ planeBudget)
    (hBudget : planeBudget ≤ budget)
    (_hRate : 0 < rate)
    (hRateLe : rate ≤ planeRate)
    (exit readbackRows : ∀ β : ℝ, (d : Data β) →
      Window → ℕ → FiniteVolumeJetIndex Γ[T β d] → ℂ)
    (cut : ∀ β : ℝ, (d : Data β) →
      Window → ℕ → FiniteVolumeJetIndex Γ[T β d] → ℕ)
    (hRows : ∀ᶠ β : ℝ in Filter.atTop, ∀ d : Data β,
      ∀ I : Finset (ℕ × FiniteVolumeJetIndex Γ[T β d]), ∀ᶠ w in 𝓕,
        ∑ q ∈ I, finiteVolumeJetChartWeight Γ[T β d] (κwork / 2) ρ (s.val / 2) q.2 *
          ‖readbackRows β d w (q.1 + 1) q.2‖ ≤
        planeBudget *
          coefficientRgMovingScale Cd cd β *
          Real.exp (-planeRate * Real.sqrt ((T β d).scale * (s.val / 2))))
    (hCut : ∀ β d w k j, j.1 + 2 ≤ 2 * cut β d w k j)
    (hOdd : ∀ β d w k j, ¬ Even (j.1 + 2) → exit β d w (k + 1) j = 0)
    (hEven : ∀ β d w k j, Even (j.1 + 2) → j.1 + 2 ≤ 2 * cut β d w k j →
      exit β d w (k + 1) j = readbackRows β d w (k + 1) j)
    (hComponent : ∀ β d w k j, 0 < k →
      uvSectionS8Component (rows β d) 5 w k j = exit β d w k j) :
    exitCapAtWindow P T rows comparisonExponent ρ Cd cd rate budget := by
  classical
  filter_upwards [hRows] with β hRowsβ
  intro d I
  let Ipos := I.filter (fun q => q.1 ≠ 0)
  let reindex (q : ℕ × FiniteVolumeJetIndex Γ[T β d]) := (q.1 - 1, q.2)
  let J := Ipos.image reindex
  have hinj : Set.InjOn reindex (Ipos : Set (ℕ × FiniteVolumeJetIndex Γ[T β d])) := by
    intro q hq q' hq' heq
    have hqpos : 0 < q.1 := Nat.pos_of_ne_zero (Finset.mem_filter.mp hq).2
    have hq'pos : 0 < q'.1 := Nat.pos_of_ne_zero (Finset.mem_filter.mp hq').2
    have hfst : q.1 - 1 = q'.1 - 1 := (Prod.mk.inj heq).1
    have hsnd : q.2 = q'.2 := (Prod.mk.inj heq).2
    have hnum : q.1 = q'.1 := by omega
    exact Prod.ext hnum hsnd
  let rowMass (w : Window) (q : ℕ × FiniteVolumeJetIndex Γ[T β d]) :=
    finiteVolumeJetChartWeight Γ[T β d] (κwork / 2) ρ (s.val / 2) q.2 *
      ‖readbackRows β d w (q.1 + 1) q.2‖
  have hδ : 0 ≤ coefficientRgMovingScale Cd cd β := by
    unfold coefficientRgMovingScale
    exact mul_nonneg hCd (le_of_lt (Real.exp_pos _))
  have hX : 0 ≤ Real.sqrt ((T β d).scale * (s.val / 2)) := Real.sqrt_nonneg _
  have hExp : Real.exp (-planeRate * Real.sqrt ((T β d).scale * (s.val / 2))) ≤
      Real.exp (-rate * Real.sqrt ((T β d).scale * (s.val / 2))) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hRateLe hX])
  filter_upwards [hRowsβ d J] with w hw
  change
    ∑ q ∈ I, finiteVolumeJetChartWeight Γ[T β d] comparisonExponent ρ (s.val / 2) q.2 *
      ‖uvSectionS8Component (rows β d) 5 w q.1 q.2‖ ≤
      budget * coefficientRgMovingScale Cd cd β *
        Real.exp (-rate * Real.sqrt ((T β d).scale * (s.val / 2)))
  have hsum :
      ∑ q ∈ I, finiteVolumeJetChartWeight Γ[T β d] comparisonExponent ρ (s.val / 2) q.2 *
        ‖uvSectionS8Component (rows β d) 5 w q.1 q.2‖ ≤
      ∑ q ∈ Ipos, rowMass w (reindex q) := by
    calc
      _ ≤ ∑ q ∈ I, if q.1 = 0 then 0 else rowMass w (reindex q) := by
        apply Finset.sum_le_sum
        intro q hq
        by_cases hzero : q.1 = 0
        · simp [hzero, uvSectionS8Component]
        · have hpos : 0 < q.1 := Nat.pos_of_ne_zero hzero
          rw [hComponent β d w q.1 q.2 hpos]
          by_cases he : Even (q.2.1 + 2)
          · have hread := hEven β d w (q.1 - 1) q.2 he
              (hCut β d w (q.1 - 1) q.2)
            rw [show q.1 - 1 + 1 = q.1 by omega] at hread
            rw [hread]
            have hweight :
                finiteVolumeJetChartWeight Γ[T β d] comparisonExponent ρ (s.val / 2) q.2 ≤
                  finiteVolumeJetChartWeight Γ[T β d] (κwork / 2) ρ (s.val / 2) q.2 :=
              finiteVolumeJetChartWeight_mono_kappa Γ[T β d] ρ (s.val / 2)
                (κ := κwork / 2) (κ' := comparisonExponent) hExponent
                (le_of_lt hρ) (div_nonneg s.property.le (by norm_num)) q.2
            simpa [hzero, rowMass, reindex, Nat.sub_add_cancel hpos] using
              mul_le_mul_of_nonneg_right hweight (norm_nonneg _)
          · have hzeroExit := hOdd β d w (q.1 - 1) q.2 he
            rw [show q.1 - 1 + 1 = q.1 by omega] at hzeroExit
            rw [hzeroExit]
            simp only [norm_zero, mul_zero, if_neg hzero]
            change 0 ≤ rowMass w (reindex q)
            unfold rowMass reindex
            rw [Nat.sub_add_cancel hpos]
            exact mul_nonneg
              (le_of_lt (finiteVolumeJetChartWeight_pos Γ[T β d] (κwork / 2) ρ
                (s.val / 2) hρ (div_pos s.property (by norm_num)) q.2))
              (norm_nonneg _)
      _ = ∑ q ∈ Ipos, rowMass w (reindex q) := by
        calc
          _ = ∑ q ∈ I, if q.1 ≠ 0 then rowMass w (reindex q) else 0 := by
            apply Finset.sum_congr rfl
            intro q hq
            by_cases hzero : q.1 = 0 <;> simp [hzero]
          _ = ∑ q ∈ Ipos, rowMass w (reindex q) := by
            simp [Ipos, Finset.sum_filter]
  have hImage :
      ∑ q ∈ Ipos, rowMass w (reindex q) = ∑ q ∈ J, rowMass w q := by
    dsimp only [J]
    exact (Finset.sum_image (f := rowMass w) hinj).symm
  calc
    _ ≤ ∑ q ∈ J, rowMass w q := hsum.trans_eq hImage
    _ ≤ planeBudget * coefficientRgMovingScale Cd cd β *
        Real.exp (-planeRate * Real.sqrt ((T β d).scale * (s.val / 2))) := by
      simpa [rowMass] using hw
    _ ≤ budget * coefficientRgMovingScale Cd cd β *
        Real.exp (-rate * Real.sqrt ((T β d).scale * (s.val / 2))) := by
      calc
        _ ≤ budget * coefficientRgMovingScale Cd cd β *
              Real.exp (-planeRate * Real.sqrt ((T β d).scale * (s.val / 2))) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hBudget hδ)
            (Real.exp_nonneg _)
        _ ≤ budget * coefficientRgMovingScale Cd cd β *
              Real.exp (-rate * Real.sqrt ((T β d).scale * (s.val / 2))) := by
          exact mul_le_mul_of_nonneg_left hExp
            (mul_nonneg (le_trans hPlaneBudget hBudget) hδ)

end TiltedIsing.Impl.RG.Packet3
