-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Tactic

/-! # Fourier reconstruction of a symbol supported inside a chart

This supplies the torus Fourier reconstruction in the proof of Lemma 5.18 [`lem:infrared-covariance`].
It uses the genuine Fourier coefficients, including their summability,
rather than assigning a value to a lattice sum by definition.
-/

public section
open MeasureTheory Set
open scoped FourierTransform
namespace TiltedIsing.Impl.RG

/-- The central representative of a unit-circle coordinate. -/
@[expose] noncomputable def infraredCentralRep (x : UnitAddCircle) : ℝ :=
  (AddCircle.equivIoc 1 (-(1 / 2 : ℝ)) x).1

/-- The lift to the unit torus of a function supported inside the central cube. -/
@[expose] noncomputable def infraredCentralTorusLift {d : Type*}
    (f : (d → ℝ) → ℂ) (x : UnitAddTorus d) : ℂ :=
  f (fun i => infraredCentralRep (x i))

/-- Inside the central half-open interval, the representative is unchanged. -/
theorem infraredCentralRep_coe {x : ℝ} (hx : -(1 / 2 : ℝ) < x) (hx' : x ≤ 1 / 2) :
    infraredCentralRep (x : UnitAddCircle) = x := by
  exact AddCircle.equivIoc_coe_of_mem (by constructor <;> linarith)

private theorem infraredCentralRep_left :
    infraredCentralRep ((-(1 / 2 : ℝ)) : UnitAddCircle) = 1 / 2 := by
  have h := AddCircle.coe_add_period (1 : ℝ) (-(1 / 2 : ℝ))
  norm_num at h
  rw [← h]
  exact infraredCentralRep_coe (by norm_num) le_rfl

/-- On the closed cube the lift agrees with the original function,
provided the function vanishes on the boundary. -/
theorem infraredCentralTorusLift_coe {d : Type*} [Fintype d]
    (f : (d → ℝ) → ℂ)
    (hz : ∀ x, (∃ i, 1 / 2 ≤ |x i|) → f x = 0)
    (x : d → ℝ) (hx : ∀ i, x i ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    infraredCentralTorusLift f (fun i => (x i : UnitAddCircle)) = f x := by
  classical
  by_cases hi : ∀ i, -(1 / 2 : ℝ) < x i
  · unfold infraredCentralTorusLift
    congr 1
    funext i
    exact infraredCentralRep_coe (hi i) (hx i).2
  · push Not at hi
    obtain ⟨i, hi⟩ := hi
    have heq : x i = -(1 / 2 : ℝ) := le_antisymm hi (hx i).1
    rw [hz x ⟨i, by rw [heq]; norm_num⟩]
    apply hz
    refine ⟨i, ?_⟩
    change 1 / 2 ≤ |infraredCentralRep (x i : UnitAddCircle)|
    rw [heq]
    simp only [AddCircle.coe_neg]
    rw [infraredCentralRep_left]
    norm_num

/-- The central-cube lift is continuous across all identified faces. -/
theorem infraredCentralTorusLift_continuous {d : Type*} [Fintype d]
    {f : (d → ℝ) → ℂ} (hf : Continuous f)
    (hz : ∀ x, (∃ i, 1 / 2 ≤ |x i|) → f x = 0) :
    Continuous (infraredCentralTorusLift f) := by
  let Q : (d → Icc (-(1 / 2 : ℝ)) (1 / 2)) → UnitAddTorus d :=
    fun x i => ((x i).1 : UnitAddCircle)
  have hQc : Continuous Q := by
    apply continuous_pi
    intro i
    exact (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.comp (continuous_apply i))
  have hQs : Function.Surjective Q := by
    intro x
    let y := fun i => AddCircle.equivIoc 1 (-(1 / 2 : ℝ)) (x i)
    refine ⟨fun i => ⟨(y i).1, (y i).2.1.le, by have := (y i).2.2; linarith⟩, ?_⟩
    funext i
    exact (AddCircle.equivIoc 1 (-(1 / 2 : ℝ))).symm_apply_apply (x i)
  have hQ := Topology.IsQuotientMap.of_surjective_continuous hQs hQc
  rw [hQ.continuous_iff]
  have heq : infraredCentralTorusLift f ∘ Q = fun x => f (fun i => (x i).1) := by
    funext x
    exact infraredCentralTorusLift_coe f hz _ (fun i => (x i).2)
  rw [heq]
  apply hf.comp
  apply continuous_pi
  intro i
  exact continuous_subtype_val.comp (continuous_apply i)

/-- The coefficients of the central lift are the ordinary full-space
Fourier integrals, because the symbol vanishes outside the chart. -/
theorem infraredCentralTorusLift_fourierCoeff {d : Type*} [Fintype d]
    (f : (d → ℝ) → ℂ)
    (hz : ∀ x, (∃ i, 1 / 2 ≤ |x i|) → f x = 0) (n : d → ℤ) :
    UnitAddTorus.mFourierCoeff (infraredCentralTorusLift f) n =
      ∫ x : d → ℝ, UnitAddTorus.mFourier (-n) (fun i => (x i : UnitAddCircle)) • f x := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ (fun _ => -(1 / 2 : ℝ))]
  rw [← integral_indicator (MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc))]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : ∀ i, x i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)
  · rw [indicator_of_mem (show x ∈ {x : d → ℝ | ∀ i, x i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)} from hx), infraredCentralTorusLift_coe f hz]
    intro i
    exact ⟨(hx i).1.le, by have := (hx i).2; linarith⟩
  · rw [indicator_of_notMem (show x ∉ {x : d → ℝ | ∀ i, x i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1)} from hx)]
    have hzero : f x = 0 := by
      apply hz
      push Not at hx
      obtain ⟨i, hi⟩ := hx
      refine ⟨i, ?_⟩
      have hh : x i ≤ -(1 / 2 : ℝ) ∨ 1 / 2 < x i := by
        simp only [mem_Ioc, not_and_or, not_lt, not_le] at hi
        rcases hi with hi | hi
        · exact Or.inl hi
        · exact Or.inr (by linarith)
      rcases hh with hh | hh
      · exact (neg_le_abs _).trans' (by linarith)
      · exact (le_abs_self _).trans' hh.le
    rw [hzero, smul_zero]

/-- Absolutely summable chart Fourier coefficients reconstruct the value
at zero. This is the analytic step behind the infrared zero-sum clause. -/
theorem infraredCentralTorusLift_tsum {d : Type*} [Fintype d]
    {f : (d → ℝ) → ℂ} (hf : Continuous f)
    (hz : ∀ x, (∃ i, 1 / 2 ≤ |x i|) → f x = 0)
    (hs : Summable (UnitAddTorus.mFourierCoeff (infraredCentralTorusLift f))) :
    ∑' n, UnitAddTorus.mFourierCoeff (infraredCentralTorusLift f) n = f 0 := by
  let F : C(UnitAddTorus d, ℂ) := ⟨_, infraredCentralTorusLift_continuous hf hz⟩
  have h := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := F) hs 0
  have hzrep : infraredCentralRep (0 : UnitAddCircle) = 0 := by
    exact infraredCentralRep_coe (by norm_num) (by norm_num)
  have heq : (fun _ : d => (0 : ℝ)) = (0 : d → ℝ) := rfl
  simpa [UnitAddTorus.mFourier, infraredCentralTorusLift, F, hzrep, heq] using h.tsum_eq

end TiltedIsing.Impl.RG
