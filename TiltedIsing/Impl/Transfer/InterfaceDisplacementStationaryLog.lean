-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceSortingLowerGraphs
public import TiltedIsing.Impl.Transfer.InterfaceDisplacementTails
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitLogarithmic
import Mathlib.Tactic

/-! # Physical stationarity and logarithmic growth of both displacements -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped ENNReal

/-- Recentring subtracts the same reference height from all three lower
fields, so both height differences translate as stationary fields. -/
theorem interfacePhysicalDisplacements_shift_of_graphs (h : InterfacePhysicalHistory)
    (hg : InterfacePhysicalLowerGraphs h) (v z : ℤ × ℤ) :
    interfacePhysicalDisplacementOne (interfacePhysicalHistoryShift v h) z =
      interfacePhysicalDisplacementOne h (z + v) ∧
    interfacePhysicalDisplacementTwo (interfacePhysicalHistoryShift v h) z =
      interfacePhysicalDisplacementTwo h (z + v) := by
  let k := TiltedIsing.columnHeight h.reference v
  have hshift (σ : Cube → Bool) (hs : IsGraphConfiguration σ) :
      TiltedIsing.columnHeight (interfaceHistoryRerootField k
        (interfaceHistoryTranslateField v σ)) z = TiltedIsing.columnHeight σ (z + v) - k := by
    rw [← charge_column_eq_columnHeight]
    have he : (fun i : ℤ => interfaceHistoryRerootField k
          (interfaceHistoryTranslateField v σ) (z.1, z.2, i)) =
        fun i : ℤ => decide (i < TiltedIsing.columnHeight σ (z + v) - k) := by
      funext i
      change σ ((z + v).1, (z + v).2, i + k) = _
      rw [hs (z + v)]
      simp only [lt_sub_iff_add_lt]
    change charge (fun i : ℤ => interfaceHistoryRerootField k
      (interfaceHistoryTranslateField v σ) (z.1, z.2, i)) = _
    rw [he, charge_graphColumn]
  have H : ∀ j : Fin 3, interfacePhysicalHistoryHeight j (interfacePhysicalHistoryShift v h) z =
      interfacePhysicalHistoryHeight j h (z + v) - k := by
    intro j
    fin_cases j
    · exact hshift _ hg.1
    · exact hshift _ hg.2.1
    · exact hshift _ hg.2.2
  unfold interfacePhysicalDisplacementOne interfacePhysicalDisplacementTwo
  rw [H 0, H 1, H 2, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  exact ⟨rfl, rfl⟩

/-- The origin tail and physical stationarity give the logarithmic
corrections of §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] for the two decoded differences. -/
theorem interfacePhysicalDisplacements_logarithmic_of_stationary
    (μ : ProbabilityMeasure InterfacePhysicalHistory) (β C c : ℝ)
    (hβ : 1 ≤ β) (hC : 0 < C) (hc : 0 < c)
    (hstat : ∀ v, MeasurePreserving (interfacePhysicalHistoryShift v) (μ : Measure _) μ)
    (hGraphs : ∀ᵐ h ∂(μ : Measure _), InterfacePhysicalLowerGraphs h)
    (hTail : ∀ r : ℕ, 1 ≤ r → (μ : Measure _) (interfacePhysicalDisplacementEvent r) ≤
      ENNReal.ofReal (interfacePhysicalDisplacementTailBound β C c r)) :
    HasLogarithmicPhysicalDisplacement (μ : Measure _)
        (fun h z => (interfacePhysicalDisplacementOne h z : ℝ)) ∧
      HasLogarithmicPhysicalDisplacement (μ : Measure _)
        (fun h z => (interfacePhysicalDisplacementTwo h z : ℝ)) := by
  have hpoint (j : Fin 3) (z : ℤ × ℤ) : Measurable (fun h : InterfacePhysicalHistory =>
      interfacePhysicalHistoryHeight j h z) :=
    (measurable_pi_apply z).comp (measurable_interfacePhysicalHistoryHeight j)
  have hgrowth (D : InterfacePhysicalHistory → (ℤ × ℤ → ℤ)) (hD : Measurable D)
      (hcov : ∀ v, ∀ᵐ h ∂(μ : Measure _), D (interfacePhysicalHistoryShift v h) 0 = D h v)
      (hmag : ∀ h, (D h 0).natAbs ≤ interfacePhysicalDisplacementMagnitude h 0) :
      HasLogarithmicPhysicalDisplacement (μ : Measure _) (fun h z => (D h z : ℝ)) := by
    have htail (z : ℤ × ℤ) (r : ℝ) (hr : 0 ≤ r) :
        ((μ : Measure _) {h | r ≤ |(D h z : ℝ)|}).toReal ≤
          (max 1 (2 * C)) * Real.exp (-c * r) := by
      let E (v : ℤ × ℤ) : Set InterfacePhysicalHistory := {h | r ≤ |(D h v : ℝ)|}
      have hm : MeasurableSet (E 0) := by
        have hcast : Measurable (fun k : ℤ => (k : ℝ)) := measurable_of_countable _
        have hx : Measurable (fun h => |(D h 0 : ℝ)|) :=
          (hcast.comp ((measurable_pi_apply 0).comp hD)).abs
        exact hx (measurableSet_Ici (a := r))
      have hs : (μ : Measure _) (E z) = (μ : Measure _) (E 0) := by
        rw [← (hstat z).measure_preimage hm.nullMeasurableSet]
        apply measure_congr
        filter_upwards [hcov z] with h hh
        change (r ≤ |(D h z : ℝ)|) = (r ≤ |(D (interfacePhysicalHistoryShift z h) 0 : ℝ)|)
        rw [hh]
      change ((μ : Measure _) (E z)).toReal ≤ _
      rw [hs]
      rcases hr.eq_or_lt with rfl | hr'
      · simpa [E] using (le_max_left (1 : ℝ) (2 * C))
      · let m := ⌈r⌉₊
        have hm : 1 ≤ m := Nat.ceil_pos.mpr hr'
        have hsub : E 0 ⊆ interfacePhysicalDisplacementEvent m := by
          intro h hh
          change r ≤ |(D h 0 : ℝ)| at hh
          have he : ((D h 0).natAbs : ℝ) = |(D h 0 : ℝ)| := by
            calc
              _ = (((D h 0).natAbs : ℤ) : ℝ) := by simp
              _ = ((|D h 0| : ℤ) : ℝ) :=
                congrArg (fun k : ℤ => (k : ℝ)) (Int.natCast_natAbs (D h 0))
              _ = _ := Int.cast_abs
          rw [← he] at hh
          exact (Nat.ceil_le.mpr hh).trans (hmag h)
        have hle : (μ : Measure _) (E 0) ≤ ENNReal.ofReal
            (interfacePhysicalDisplacementTailBound β C c m) :=
          (measure_mono hsub).trans (hTail m hm)
        have hbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        rw [ENNReal.toReal_ofReal (by unfold interfacePhysicalDisplacementTailBound; positivity)] at hbound
        apply hbound.trans
        have hrm : r ≤ m := Nat.le_ceil _
        have hpow : 1 ≤ β ^ (2 / 5 : ℝ) :=
          Real.one_le_rpow hβ (by norm_num)
        have hfirst : Real.exp (-c * β ^ (2 / 5 : ℝ) * m) ≤ Real.exp (-c * r) := by
          apply Real.exp_le_exp.mpr
          rw [mul_assoc]
          apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hc.le)
          exact hrm.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hpow)
        have hsecond : Real.exp (-c * max (interfaceHistoryBudget β) (m : ℝ)) ≤
            Real.exp (-c * r) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
            (hrm.trans (le_max_right _ _)) (neg_nonpos.mpr hc.le))
        unfold interfacePhysicalDisplacementTailBound
        calc
          _ ≤ C * Real.exp (-c * r) + C * Real.exp (-c * r) :=
            add_le_add (mul_le_mul_of_nonneg_left hfirst hC.le)
              (mul_le_mul_of_nonneg_left hsecond hC.le)
          _ = (2 * C) * Real.exp (-c * r) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
    let K := 3 / c + 1
    have hK : 3 / c < K := lt_add_one _
    have hlog := hmsosIntegerField_logarithmic_of_tail (μ : Measure _) D hD
      (max 1 (2 * C)) c K (by positivity) hc hK htail
    filter_upwards [hlog] with h hh
    obtain ⟨B, hB⟩ := hh
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hK0 : 0 ≤ K := (div_pos (by norm_num) hc).le.trans hK.le
    refine ⟨(B : ℝ) / Real.log 2 + K, add_nonneg (by positivity) hK0, fun z => (hB z).trans ?_⟩
    have hz : 0 ≤ physicalBaseRadius z := by unfold physicalBaseRadius; positivity
    have hl : Real.log 2 ≤ Real.log (2 + physicalBaseRadius z) :=
      Real.log_le_log (by norm_num) (le_add_of_nonneg_right hz)
    have hb : (B : ℝ) ≤ (B : ℝ) / Real.log 2 * Real.log (2 + physicalBaseRadius z) := by
      calc
        _ = (B : ℝ) / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ hlog2.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
    calc
      _ ≤ (B : ℝ) / Real.log 2 * Real.log (2 + physicalBaseRadius z) +
          K * Real.log (2 + physicalBaseRadius z) :=
        add_le_add hb le_rfl
      _ = _ := (add_mul _ _ _).symm
  constructor
  · refine hgrowth interfacePhysicalDisplacementOne ?_ ?_ ?_
    · exact Measurable.of_eval fun z => (hpoint 1 z).sub (hpoint 2 z)
    · intro v
      filter_upwards [hGraphs] with h hh
      simpa using (interfacePhysicalDisplacements_shift_of_graphs h hh v 0).1
    · intro h
      exact Nat.le_add_right _ _
  · refine hgrowth interfacePhysicalDisplacementTwo ?_ ?_ ?_
    · exact Measurable.of_eval fun z => (hpoint 0 z).sub (hpoint 1 z)
    · intro v
      filter_upwards [hGraphs] with h hh
      simpa using (interfacePhysicalDisplacements_shift_of_graphs h hh v 0).2
    · intro h
      exact Nat.le_add_left _ _

end TiltedIsing.Impl.Transfer
end
