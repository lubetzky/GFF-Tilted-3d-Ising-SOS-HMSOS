-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedWordMain
public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseCumulant

/-! # The free one-vertex term for varied shell ratios -/

public section

open MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock Packet7R1
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The projected free one-vertex output costs at most the incoming
seminorm on the same independently prescribed ratio pair. -/
theorem stagedFreeStep_outgoingSeminorm_le_atPrescribedRatios (w : Window) {H : ℝ}
    (hH : 20 * Real.sqrt stagedWordConst ≤ H) (j : ℕ) (z zNext : ℂ)
    (hz : ‖z‖ ≤ 1/2) (hzNext : ‖zNext‖ ≤ 1/201)
    (y : PreparedCoords w) (hy : stagedLowModeProjection w y = y) :
    stagedSeminormOf w H (j+1) (stagedFieldDivision w (1+zNext)⁻¹ (stagedFreeStep w j z y)) ≤
      stagedSeminormOf w H j y := by
  let F := stagedFieldDivision w (1+zNext)⁻¹
  let P := stagedLowModeProjection w
  let L := (P.comp F).comp (stagedFreeStep w j z)
  have hH₀ : 0 < H :=
    (mul_pos (by norm_num) (Real.sqrt_pos.2 stagedWordConst_pos)).trans_le hH
  have hSmall : stagedWordConst / H^2 ≤ 1/400 := by
    rw [div_le_iff₀ (by positivity : 0 < H^2)]
    linarith [stagedUnary_H0 stagedWordConst_pos hH]
  have hTerm (t : StagedTerm w) : stagedNuExt w H (j+1) (L t.value) ≤ t.mass H j := by
    obtain ⟨r, hr, hR⟩ := packet9StagedWordContraction_atPrescribedRatios w hH₀ j hz hzNext t
    have hPt : P t.value = t.value := by
      funext u
      rw [stagedLowModeProjection_apply]
      by_cases hu : stagedLowModeMask w u
      · exact ite_eq_left hu
      · have hzero : t.value u = 0 := not_ne_iff.mp (fun h => hu (t.mask_of_value_ne_zero u h))
        simp only [ite_eq_right hu, hzero]
    have hSplit : L t.value = stagedListValue r + F t.value := by
      rw [hr, stagedLowModeProjection_fieldDivision]
      change P (F (stagedFreeStep w j z t.value)) =
        F (P (stagedFreeStep w j z t.value - t.value)) + F t.value
      rw [map_sub, hPt, map_sub, sub_add_cancel, ← stagedLowModeProjection_fieldDivision]
    rw [hSplit]
    have hT := stagedNuExt_fieldDivision_le w H hH₀.le j zNext hzNext t.value
    have ht := stagedNuExt_le H j (y := t.value) [t] (by simp [stagedListValue])
    have hr₀ : stagedListMass H (j+1) r ≤ ENNReal.ofReal (1/50 : ℝ) * t.mass H j := by
      refine hR.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
      refine (stagedWickRatio_le _ (by have := stagedWordConst_pos; positivity) hSmall _).trans ?_
      linarith
    have hCarry : stagedNuExt w H (j+1) (F t.value) ≤
        ENNReal.ofReal (201/400) * t.mass H j :=
      hT.trans (mul_le_mul' le_rfl (by simpa [stagedListMass] using ht))
    calc
      _ ≤ stagedNuExt w H (j+1) (stagedListValue r) + stagedNuExt w H (j+1) (F t.value) :=
        stagedNuExt_add_le w H (j+1) _ _
      _ ≤ ENNReal.ofReal (1/50) * t.mass H j + ENNReal.ofReal (201/400) * t.mass H j :=
        add_le_add ((stagedNuExt_le H (j+1) r rfl).trans hr₀) hCarry
      _ ≤ t.mass H j := by
        rw [← add_mul, ← ENNReal.ofReal_add (by norm_num : 0 ≤ (1/50 : ℝ)) (by norm_num : 0 ≤ (201/400 : ℝ))]
        exact (mul_le_mul' (ENNReal.ofReal_le_one.mpr (by norm_num)) (le_refl _)).trans_eq (one_mul _)
  have hList (l : List (StagedTerm w)) :
      stagedNuExt w H (j+1) (L (stagedListValue l)) ≤ stagedListMass H j l := by
    induction l with
    | nil => simp [stagedListValue, stagedListMass, stagedNuExt_zero]
    | cons t l ih =>
      have hv : stagedListValue (t :: l) = t.value + stagedListValue l := by simp [stagedListValue]
      rw [hv, map_add]
      exact (stagedNuExt_add_le w H (j+1) _ _).trans
        (by simpa [stagedListMass] using add_le_add (hTerm t) ih)
  have hCost : stagedNuExt w H (j+1) (L y) ≤ stagedNuExt w H j y := by
    conv_rhs => unfold stagedNuExt
    refine le_iInf₂ fun l hl => ?_
    rw [← hl]
    exact hList l
  have hFin := packet9StagedHfin H w j y
  rw [hy] at hFin
  simpa only [stagedSeminormOf_apply, hy, L, F, P, LinearMap.comp_apply] using
    ENNReal.toReal_mono hFin hCost

/-- The zero-ordinary-vertex part of the first marked derivative is
the prescribed-covariance free Wick term. -/
theorem stagedCumulantTestWithCovariance_one_atPrescribedRatio
    (w : Window) (z : ℂ) (j : ℕ)
    (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (Y : PreparedCoords w) :
    stagedCumulantTestWithCovariance w (stagedShellCov w j z) U 1 (fun _ => Y) =
      stagedFreeStep w j z Y U := by
  rw [stagedCumulantTestWithCovariance_diag, stepLogCoefficient_one', stagedFreeStep_apply, stagedShellCov]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
