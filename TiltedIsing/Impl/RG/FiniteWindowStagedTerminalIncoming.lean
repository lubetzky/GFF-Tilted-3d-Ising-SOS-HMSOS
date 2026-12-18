-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseRemainder
import TiltedIsing.Impl.RG.FiniteWindowStagedBaseStructure
import TiltedIsing.Impl.RG.FiniteWindowStagedBaseTuple
public import TiltedIsing.Impl.RG.FiniteWindowStagedLowLineMass
import TiltedIsing.Impl.RG.FiniteWindowStagedBaseCost
import TiltedIsing.Impl.RG.ReferenceUVTorusShellArea

/-! # The incoming action at the terminal root -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Packet7R1
open TiltedIsing.Impl.RG

/-- At the last transition the prepared action is the undivided normalized
output of the preceding shell. -/
theorem packet9PreparedShellCoordinates_stop_eq_undivided
    (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (j : ℕ)
    (hj : j + 1 = jointStop w) (t : Fin m → ℂ) :
    packet9PreparedShellCoordinates w g F (jointStop w) t =
      stagedUndividedStep w g j (packet9PreparedShellCoordinates w g F j t) := by
  have h := packet9PreparedShellCoordinates_succ w g F j (by omega) t
  rw [hj] at h
  rw [h, packet9PreparedStep_eq_division]
  funext S
  simp only [stagedStepDivision, stagedFieldDivision_apply, stagedStepKinetic, stagedStepZ,
    hj, lt_irrefl, ite_false, Pi.sub_apply, sub_zero, add_zero, inv_one, one_pow, one_mul]

/-- Haar restoration near the stop converts the pinned ordinary mass to a
plain mass with a uniform area factor. -/
theorem stagedNuExt_le_ordinaryCap_at_lastRegular
    (w : Window) (hSize : 8 ≤ packet9TorusSize w.D w.L 0) (j : ℕ) (hj : j + 1 = jointStop w)
    (H κ t : ℝ) (hκ : 0 ≤ κ)
    (X : PreparedCoords w) (hX : stagedOrdinaryNuExt w H κ j X ≤ ENNReal.ofReal t) :
    stagedNuExt w H j (stagedLowModeProjection w X) ≤ ENNReal.ofReal (1024 * t) := by
  classical
  let T := stagedTorus w
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let R := stagedScale j
  have hR : 0 < R := stagedScale_pos j
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
  have hRT : R * T ≤ 32 := by
    have h := staged_jointStop_scaledTorus_lt w hSize
    have hScale : stagedScale (j+1) = R / 2 := by
      dsimp only [R, stagedScale]
      rw [pow_succ, mul_inv_rev]
      ring
    rw [← hj, hScale] at h
    change T * (R/2) < 16 at h
    linarith
  have hArea : T^2 ≤ 1024 * (R^2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    rw [← mul_pow, mul_comm T R]
    exact (pow_le_pow_left₀ (by positivity) hRT 2).trans_eq (by norm_num)
  let restore (a : StagedTerm w) : StagedTerm w := by
    letI : IsFiniteMeasure a.kernel.variation := a.finite_variation
    exact { a with
      kernel := referenceUV_restoreCoefficient T a.kernel
      finite_variation := isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T a.kernel) }
  have hValue (a : StagedTerm w) : (restore a).value = a.ordinaryValue := by
    funext S
    rw [StagedTerm.value, StagedTerm.ordinaryValue, TwoRun.finiteWindowTransferWord_coord]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rfl
  have hCost (a : StagedTerm w) : (restore a).mass H j ≤
      ENNReal.ofReal 1024 * (‖a.coeff‖ₑ * stagedOrdinaryMass w H κ j a.dirs a.kernel) := by
    letI : IsFiniteMeasure a.kernel.variation := a.finite_variation
    have hVar := referenceUV_restoreCoefficient_variation_le T a.kernel Set.univ
    rw [Measure.map_apply (referenceUV_restoreLift_measurable T) MeasurableSet.univ, Set.preimage_univ,
      ← Set.univ_prod_univ, Measure.prod_prod, referenceUV_squareTorus_haarArea T hT] at hVar
    let W := ENNReal.ofReal ((H * Real.sqrt R)^a.f * R^ordinaryJetOrder a.dirs)
    have hN := stagedOrdinaryMass_ge w H hκ j (by have := a.two_le; omega) a.dirs a.kernel
    change ‖a.coeff‖ₑ * (W * (referenceUV_restoreCoefficient T a.kernel).variation Set.univ) ≤ _
    have hOf := ENNReal.ofReal_le_ofReal hArea
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1024)] at hOf
    calc
      _ ≤ ‖a.coeff‖ₑ * (W * ((ENNReal.ofReal 1024 * ENNReal.ofReal (R^2)⁻¹) *
          a.kernel.variation Set.univ)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (hVar.trans (mul_le_mul' hOf le_rfl)))
      _ = ENNReal.ofReal 1024 * (‖a.coeff‖ₑ *
          (W * ENNReal.ofReal (R^2)⁻¹ * a.kernel.variation Set.univ)) := by ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl hN)
  have hList (l : List (StagedTerm w)) : stagedListMass H j (l.map restore) ≤
      ENNReal.ofReal 1024 * (l.map fun a => ‖a.coeff‖ₑ * stagedOrdinaryMass w H κ j a.dirs a.kernel).sum := by
    induction l with
    | nil => simp [stagedListMass]
    | cons a l ih =>
      simp only [List.map_cons, stagedListMass, List.sum_cons, mul_add] at ih ⊢
      exact add_le_add (hCost a) ih
  have hInf : stagedNuExt w H j (stagedLowModeProjection w X) ≤ ENNReal.ofReal 1024 * stagedOrdinaryNuExt w H κ j X := by
    unfold stagedOrdinaryNuExt
    have h1024 : ENNReal.ofReal 1024 ≠ 0 := by simp
    rw [ENNReal.mul_iInf_of_ne h1024 ENNReal.ofReal_ne_top]
    refine le_iInf fun l => ?_
    rw [ENNReal.mul_iInf_of_ne h1024 ENNReal.ofReal_ne_top]
    refine le_iInf fun hl => ?_
    refine le_trans (iInf₂_le (l.map restore) ?_) (hList l)
    have hv : stagedListValue (l.map restore) = X := by
      rw [stagedListValue, List.map_map, show StagedTerm.value ∘ restore =
        StagedTerm.ordinaryValue from funext hValue]
      exact hl
    rw [← hv, stagedListValue_projection]
  exact (hInf.trans (mul_le_mul' le_rfl hX)).trans_eq
    (ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1024)).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
