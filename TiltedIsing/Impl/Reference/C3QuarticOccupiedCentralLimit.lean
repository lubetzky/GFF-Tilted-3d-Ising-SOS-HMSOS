-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedCoherentLift
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Dominated limits in the pinned C.3 tree coordinates -/

public section

open MeasureTheory Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- Fixed depth central squares exhaust an oriented pinned tree chart.
A product of inverse cubic weights of the selected displacements gives
a single integrable majorant on the entire chart. -/
theorem packet7C3CentralTree_integrable_and_integral_tendsto_of_domination
    {n : ℕ} (root : Fin (n+1)) (rank : Fin (n+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (d : {i : Fin (n+1) // i ≠ root} → ℝ × ℝ)
    (fwd : {i : Fin (n+1) // i ≠ root} → Bool) (s : ℝ) (hs : 0 < s) :
    let I := {i : Fin (n+1) // i ≠ root}
    let D (y : I → ℝ × ℝ) (i : I) :=
      let ext (j : Fin (n+1)) := if hj : j ≠ root then y ⟨j, hj⟩ else 0
      if fwd i then y i + (d i - ext (p i)) else ext (p i) + (d i - y i)
    let Q (L : ℝ) := D ⁻¹' Set.univ.pi (fun _ : I =>
      Metric.closedBall (0 : ℝ × ℝ) (s*L/2))
    let ν := Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
    ∀ (F : ℝ → (I → ℝ × ℝ) → ℂ) (F₀ : (I → ℝ × ℝ) → ℂ) (B : ℝ),
      0 ≤ B → (∀ᶠ L in atTop, AEStronglyMeasurable (F L) (ν.restrict (Q L))) →
      (∀ᶠ L in atTop, ∀ y ∈ Q L, ‖F L y‖ ≤ B * ∏ i, ((1 + ‖D y i‖)^3)⁻¹) →
      (∀ y, Tendsto (fun L => F L y) atTop (𝓝 (F₀ y))) →
      Integrable F₀ ν ∧
      Tendsto (fun L => ∫ y in Q L, F L y ∂ν) atTop (𝓝 (∫ y, F₀ y ∂ν)) := by
  classical
  intro I D Q ν F F₀ B hB hF hBound hLim
  let weight (x : ℝ × ℝ) := ((1 + ‖x‖)^3 : ℝ)⁻¹
  let majorant (y : I → ℝ × ℝ) := B * ∏ i, weight (D y i)
  let hNeg : (volume : Measure (ℝ × ℝ)).IsNegInvariant :=
    ⟨((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))).map_eq⟩
  have hD : MeasurePreserving D ν ν :=
    referencePlanar_measurePreserving_orientedTreeCoordinates
      (volume : Measure (ℝ × ℝ)) root 0 rank hr p hp d fwd
  have hWeight : Integrable weight := by
    have hi := integrable_one_add_norm (μ := (volume : Measure (ℝ × ℝ))) (r := 3)
      (by norm_num : (Module.finrank ℝ (ℝ × ℝ) : ℝ) < 3)
    refine hi.congr (Eventually.of_forall fun x => ?_)
    change (1 + ‖x‖) ^ (-(3 : ℝ)) = ((1 + ‖x‖)^3)⁻¹
    rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]
  have hMajorant : Integrable majorant ν :=
    (hD.integrable_comp_of_integrable (Integrable.fintype_prod
      (μ := fun _ : I => (volume : Measure (ℝ × ℝ))) (fun _ => hWeight))).const_mul B
  have hQ (L : ℝ) : MeasurableSet (Q L) :=
    (MeasurableSet.univ_pi fun _ => measurableSet_closedBall).preimage hD.measurable
  have hEq (L : ℝ) : (∫ y in Q L, F L y ∂ν) = ∫ y, (Q L).indicator (F L) y ∂ν :=
    (integral_indicator (hQ L)).symm
  have hMeas : ∀ᶠ L in atTop,
      AEStronglyMeasurable ((Q L).indicator (F L)) ν :=
    hF.mono fun L h => (aestronglyMeasurable_indicator_iff (hQ L)).mpr h
  have hDom : ∀ᶠ L in atTop, ∀ y, ‖(Q L).indicator (F L) y‖ ≤ majorant y := by
    filter_upwards [hBound] with L hL y
    by_cases hy : y ∈ Q L
    · rw [Set.indicator_of_mem hy]
      exact hL y hy
    · rw [Set.indicator_of_notMem hy, norm_zero]
      exact mul_nonneg hB (Finset.prod_nonneg fun _ _ => by dsimp only [weight]; positivity)
  have hInd (y : I → ℝ × ℝ) :
      Tendsto (fun L => (Q L).indicator (F L) y) atTop (𝓝 (F₀ y)) := by
    refine (hLim y).congr' ?_
    have hLarge (i : I) : ∀ᶠ L : ℝ in atTop, ‖D y i‖ ≤ s*L/2 := by
      filter_upwards [eventually_ge_atTop (2*‖D y i‖/s)] with L hL
      have h := (div_le_iff₀ hs).mp hL
      linarith
    filter_upwards [eventually_all.mpr hLarge] with L hL
    refine (Set.indicator_of_mem ?_ _).symm
    exact fun i _ => by simpa only [Metric.mem_closedBall, dist_zero_right] using hL i
  refine ⟨hMajorant.mono' ?_ (Eventually.of_forall fun y => ?_), ?_⟩
  · obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp hMeas
    apply aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun l : ℕ => (Q (L₀ + l)).indicator (F (L₀ + l)))
    · exact fun l => hL₀ _ (le_add_of_nonneg_right (Nat.cast_nonneg l))
    · exact Eventually.of_forall fun y => (hInd y).comp
        (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  · exact le_of_tendsto (hInd y).norm (hDom.mono fun _ h => h y)
  · simp only [hEq]
    exact tendsto_integral_filter_of_dominated_convergence majorant hMeas
      (hDom.mono fun _ h => Eventually.of_forall h) hMajorant (Eventually.of_forall hInd)

/-- The integral convergence of the dominated signed rows. -/
theorem packet7C3CentralTree_integral_tendsto_of_domination
    {n : ℕ} (root : Fin (n+1)) (rank : Fin (n+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (d : {i : Fin (n+1) // i ≠ root} → ℝ × ℝ)
    (fwd : {i : Fin (n+1) // i ≠ root} → Bool) (s : ℝ) (hs : 0 < s) :
    let I := {i : Fin (n+1) // i ≠ root}
    let D (y : I → ℝ × ℝ) (i : I) :=
      let ext (j : Fin (n+1)) := if hj : j ≠ root then y ⟨j, hj⟩ else 0
      if fwd i then y i + (d i - ext (p i)) else ext (p i) + (d i - y i)
    let Q (L : ℝ) := D ⁻¹' Set.univ.pi (fun _ : I =>
      Metric.closedBall (0 : ℝ × ℝ) (s*L/2))
    let ν := Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))
    ∀ (F : ℝ → (I → ℝ × ℝ) → ℂ) (F₀ : (I → ℝ × ℝ) → ℂ) (B : ℝ),
      0 ≤ B → (∀ᶠ L in atTop, AEStronglyMeasurable (F L) (ν.restrict (Q L))) →
      (∀ᶠ L in atTop, ∀ y ∈ Q L, ‖F L y‖ ≤ B * ∏ i, ((1 + ‖D y i‖)^3)⁻¹) →
      (∀ y, Tendsto (fun L => F L y) atTop (𝓝 (F₀ y))) →
      Tendsto (fun L => ∫ y in Q L, F L y ∂ν) atTop (𝓝 (∫ y, F₀ y ∂ν)) := by
  intro I D Q ν F F₀ B hB hF hBound hLim
  exact (packet7C3CentralTree_integrable_and_integral_tendsto_of_domination
    root rank hr p hp d fwd s hs F F₀ B hB hF hBound hLim).2

end TiltedIsing.Impl.Reference
