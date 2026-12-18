-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardAnchoredTupleLimit
import all TiltedIsing.Impl.RG.DensityWardSingletonOrderSum
import TiltedIsing.Impl.RG.O4ReferenceLaterShellCoefficientSeries
import all TiltedIsing.Impl.RG.O4ReferenceLaterShellSeriesCutoffs
import all TiltedIsing.Impl.RG.DensityTransferTerminalMasked

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference.Packet7R1

/-- Sum the moving and plane terminal tuples on the support of one common
variation majorant. Both sums read the signed Fourier series, and the moving
sum converges to the plane sum in total variation. -/
theorem wardAnchoredTupleSum_tendsto_of_commonVariation_withRead
    {I X : Type*} (l : Filter X) [l.NeBot] [l.IsCountablyGenerated]
    (U : X → I → VectorMeasure (Pos 0 2) ℂ) (V : I → VectorMeasure (Pos 0 2) ℂ)
    (B : I → ℝ≥0∞) (hB : (∑' a, B a) ≠ ⊤)
    (hDom : ∀ᶠ x in l, ∀ a, (U x a).variation univ ≤ B a)
    (hLim : ∀ a, Tendsto (fun x => (U x a).etvDist (V a)) l (𝓝 0)) :
    ∃ μ : X → VectorMeasure (Pos 0 2) ℂ, ∃ ν : VectorMeasure (Pos 0 2) ℂ,
      ν.variation univ ≤ ∑' a, B a ∧
      (∀ v, HasSum (fun a => p8IndexedFourierChildReadout (V a) v)
        (p8IndexedFourierChildReadout ν v)) ∧
      (∀ x, (μ x).variation univ ≤ ∑' a, B a) ∧
      (∀ x, (∀ a, (U x a).variation univ ≤ B a) → ∀ v, HasSum (fun a => p8IndexedFourierChildReadout (U x a) v)
        (p8IndexedFourierChildReadout (μ x) v)) ∧
      Tendsto (fun x => (μ x).etvDist ν) l (𝓝 0) := by
  classical
  let S := Function.support B
  haveI : Countable S := (Summable.countable_support_ennreal hB).to_subtype
  obtain ⟨e, he⟩ := exists_injective_nat S
  have hV a : (V a).variation univ ≤ B a :=
    o4Variation_univ_le_of_tendsto l (fun x => U x a) (V a) (B a)
      (hLim a) (hDom.mono fun _ h => h a)
  let rows (Y : I → VectorMeasure (Pos 0 2) ℂ) :=
    Function.extend e (fun a : S => Y a.val) 0
  let budget := Function.extend e (fun a : S => B a.val) 0
  have hBudget : (∑' n, budget n) = ∑' a, B a := by
    have hSupport : Function.support budget ⊆ range e :=
      Function.support_subset_iff'.2 (fun n hn => Function.extend_apply' _ _ _ hn)
    rw [← he.tsum_eq hSupport]
    simpa only [Function.comp_apply, budget, he.extend_apply] using
      (tsum_subtype_eq_of_support_subset (show Function.support B ⊆ S from le_rfl))
  have hRow (Y : I → VectorMeasure (Pos 0 2) ℂ)
      (hY : ∀ a, (Y a).variation univ ≤ B a) (n : ℕ) :
      (rows Y n).variation univ ≤ budget n := by
    by_cases hn : n ∈ range e
    · obtain ⟨a, rfl⟩ := hn
      simpa only [rows, budget, he.extend_apply] using hY a
    · simp only [rows, budget, Function.extend_apply' _ _ _ hn, VectorMeasure.variation_zero,
        Measure.coe_zero, Pi.zero_apply, le_rfl]
  have hFinite (Y : I → VectorMeasure (Pos 0 2) ℂ)
      (hY : ∀ a, (Y a).variation univ ≤ B a) :
      (∑' n, (rows Y n).variation univ) ≠ ⊤ :=
    ne_top_of_le_ne_top (hBudget ▸ hB) (ENNReal.tsum_le_tsum (hRow Y hY))
  let sum (Y : I → VectorMeasure (Pos 0 2) ℂ) (hY : ∀ a, (Y a).variation univ ≤ B a) :=
    referenceUV_sumCoefficients (rows Y) (hFinite Y hY)
  have hRead (Y : I → VectorMeasure (Pos 0 2) ℂ)
      (hY : ∀ a, (Y a).variation univ ≤ B a) :
      (sum Y hY).variation univ ≤ ∑' a, B a ∧
      ∀ v, HasSum (fun a => p8IndexedFourierChildReadout (Y a) v)
        (p8IndexedFourierChildReadout (sum Y hY) v) := by
    refine ⟨?_, fun v => ?_⟩
    · calc
        _ ≤ (Measure.sum fun n => (rows Y n).variation) univ :=
          referenceUV_sumCoefficients_variation_le _ _ _
        _ = ∑' n, (rows Y n).variation univ := Measure.sum_apply _ MeasurableSet.univ
        _ ≤ ∑' a, B a := hBudget ▸ ENNReal.tsum_le_tsum (hRow Y hY)
    · have hNat := indexedFourier_hasSum_coefficientSum (rows Y) (hFinite Y hY) v
      have hSub := ((he.hasSum_iff (fun n hn => by
        simp [rows, Function.extend_apply' _ _ _ hn, p8IndexedFourierChildReadout])).mpr hNat).congr_fun
        (fun a => by rw [Function.comp_apply, show rows Y (e a) = Y a.val from he.extend_apply _ _ _])
      apply ((Subtype.val_injective (p := fun a => a ∈ S)).hasSum_iff (fun a ha => by
        have ha' : B a = 0 := by
          by_contra hn
          exact ha ⟨⟨a, hn⟩, rfl⟩
        have hZero : Y a = 0 := by
          ext E : 1
          have h := (VectorMeasure.enorm_measure_le_variation (Y a) E).trans
            ((measure_mono (subset_univ E)).trans (hY a))
          simpa only [ha', nonpos_iff_eq_zero, enorm_eq_zero, zero_apply] using h
        simp [hZero, p8IndexedFourierChildReadout])).mp
      exact hSub
  let F x := if (∀ a, (U x a).variation univ ≤ B a) then U x else V
  have hF x : ∀ a, (F x a).variation univ ≤ B a := by
    by_cases h : ∀ a, (U x a).variation univ ≤ B a
    · simpa only [F, ite_eq_left h] using h
    · simpa only [F, ite_eq_right h] using hV
  have hAgree : ∀ᶠ x in l, F x = U x := hDom.mono fun _ h => ite_eq_left h
  refine ⟨fun x => sum (F x) (hF x), sum V hV, (hRead V hV).1, (hRead V hV).2,
    fun x => (hRead (F x) (hF x)).1,
    fun x hx => by simpa only [show F x = U x from ite_eq_left hx] using
      (hRead (F x) (hF x)).2, ?_⟩
  apply o4SumCoefficients_tendsto_of_dominated l (fun x => rows (F x)) (rows V)
    (fun x => hFinite (F x) (hF x)) (hFinite V hV) (fun n => budget n + budget n)
  · rw [ENNReal.tsum_add, hBudget]
    exact ENNReal.add_ne_top.mpr ⟨hB, hB⟩
  · exact Eventually.of_forall fun x n => by
      have h := VectorMeasure.etvDist_triangle (rows (F x) n) 0 (rows V n)
      rw [VectorMeasure.etvDist_zero_right, VectorMeasure.etvDist_zero_left] at h
      exact h.trans (add_le_add (hRow (F x) (hF x) n) (hRow V hV n))
  · intro n
    by_cases hn : n ∈ range e
    · obtain ⟨a, rfl⟩ := hn
      apply (hLim a.val).congr'
      filter_upwards [hAgree] with x hx
      simp only [rows, he.extend_apply, hx]
    · simpa only [rows, Function.extend_apply' _ _ _ hn, VectorMeasure.etvDist_self] using
        (tendsto_const_nhds : Tendsto (fun _ : X => (0 : ℝ≥0∞)) l (𝓝 0))

/-- Sum the moving and plane terminal tuples on the support of one common
variation majorant. Both sums read the signed Fourier series, and the moving
sum converges to the plane sum in total variation. -/
theorem wardAnchoredTupleSum_tendsto_of_commonVariation
    {I X : Type*} (l : Filter X) [l.NeBot] [l.IsCountablyGenerated]
    (U : X → I → VectorMeasure (Pos 0 2) ℂ) (V : I → VectorMeasure (Pos 0 2) ℂ)
    (B : I → ℝ≥0∞) (hB : (∑' a, B a) ≠ ⊤)
    (hDom : ∀ᶠ x in l, ∀ a, (U x a).variation univ ≤ B a)
    (hLim : ∀ a, Tendsto (fun x => (U x a).etvDist (V a)) l (𝓝 0)) :
    ∃ μ : X → VectorMeasure (Pos 0 2) ℂ, ∃ ν : VectorMeasure (Pos 0 2) ℂ,
      ν.variation univ ≤ ∑' a, B a ∧
      (∀ v, HasSum (fun a => p8IndexedFourierChildReadout (V a) v)
        (p8IndexedFourierChildReadout ν v)) ∧
      (∀ x, (μ x).variation univ ≤ ∑' a, B a) ∧
      (∀ᶠ x in l, ∀ v, HasSum (fun a => p8IndexedFourierChildReadout (U x a) v)
        (p8IndexedFourierChildReadout (μ x) v)) ∧
      Tendsto (fun x => (μ x).etvDist ν) l (𝓝 0) := by
  obtain ⟨μ, ν, hν, hPlane, hμ, hRead, hLim⟩ :=
    wardAnchoredTupleSum_tendsto_of_commonVariation_withRead l U V B hB hDom hLim
  exact ⟨μ, ν, hν, hPlane, hμ, hDom.mono hRead, hLim⟩

/-- A product of incoming word budgets suffices for a fixed ordinary
graph order. Its finite-volume measure reads the graph on the same
opposite-transfer samples used to expand the signed tuple sum. -/
theorem wardAnchoredGraphOrder_tendsto_of_slotMajorants_withRead
    {k : ℕ} {I : Fin k → Type} {X N : Type*} (l : Filter X) [l.NeBot] [l.IsCountablyGenerated]
    (U : X → (∀ i, I i) → VectorMeasure (Pos 0 2) ℂ)
    (V : (∀ i, I i) → VectorMeasure (Pos 0 2) ℂ)
    (E : ∀ i, I i → ℝ≥0∞) (hE : ∀ i, (∑' a, E i a) ≠ ⊤)
    (cost : ℝ≥0∞) (hCost : cost ≠ ⊤)
    (hDom : ∀ᶠ x in l, ∀ a, (U x a).variation univ ≤ cost * ∏ i, E i (a i))
    (hLim : ∀ a, Tendsto (fun x => (U x a).etvDist (V a)) l (𝓝 0))
    (mode : X → N → Pos 0 2) (graph : X → N → ℂ) :
    ∃ μ : X → VectorMeasure (Pos 0 2) ℂ, ∃ ν : VectorMeasure (Pos 0 2) ℂ,
      ν.variation univ ≤ cost * ∏ i, ∑' a, E i a ∧
      (∀ v, HasSum (fun a => p8IndexedFourierChildReadout (V a) v)
        (p8IndexedFourierChildReadout ν v)) ∧
      (∀ x, (μ x).variation univ ≤ cost * ∏ i, ∑' a, E i a) ∧
      (∀ x, (∀ a, (U x a).variation univ ≤ cost * ∏ i, E i (a i)) →
        ∀ n, HasSum (fun a => p8IndexedFourierChildReadout (U x a) (mode x n)) (graph x n) →
        p8IndexedFourierChildReadout (μ x) (mode x n) = graph x n) ∧
      Tendsto (fun x => (μ x).etvDist ν) l (𝓝 0) := by
  let B (a : ∀ i, I i) := cost * ∏ i, E i (a i)
  have hSum : (∑' a, B a) = cost * ∏ i, ∑' a, E i a := by
    simp only [B, ENNReal.tsum_mul_left, tsum_terminalInputProduct]
  have hB : (∑' a, B a) ≠ ⊤ := by
    rw [hSum]
    exact ENNReal.mul_ne_top hCost (ENNReal.prod_ne_top fun i _ => hE i)
  obtain ⟨μ, ν, hν, hPlane, hμ, hMoving, hLimit⟩ :=
    wardAnchoredTupleSum_tendsto_of_commonVariation_withRead l U V B hB hDom hLim
  refine ⟨μ, ν, hSum ▸ hν, hPlane, fun x => hSum ▸ hμ x, ?_, hLimit⟩
  exact fun x hx n hn => (hMoving x hx (mode x n)).unique hn

/-- A product of incoming word budgets suffices for a fixed ordinary
graph order. Its finite-volume measure reads the graph on the same
opposite-transfer samples used to expand the signed tuple sum. -/
theorem wardAnchoredGraphOrder_tendsto_of_slotMajorants
    {k : ℕ} {I : Fin k → Type} {X N : Type*} (l : Filter X) [l.NeBot] [l.IsCountablyGenerated]
    (U : X → (∀ i, I i) → VectorMeasure (Pos 0 2) ℂ)
    (V : (∀ i, I i) → VectorMeasure (Pos 0 2) ℂ)
    (E : ∀ i, I i → ℝ≥0∞) (hE : ∀ i, (∑' a, E i a) ≠ ⊤)
    (cost : ℝ≥0∞) (hCost : cost ≠ ⊤)
    (hDom : ∀ᶠ x in l, ∀ a, (U x a).variation univ ≤ cost * ∏ i, E i (a i))
    (hLim : ∀ a, Tendsto (fun x => (U x a).etvDist (V a)) l (𝓝 0))
    (mode : X → N → Pos 0 2) (graph : X → N → ℂ)
    (hRead : ∀ᶠ x in l, ∀ n, HasSum (fun a => p8IndexedFourierChildReadout (U x a) (mode x n))
      (graph x n)) :
    ∃ μ : X → VectorMeasure (Pos 0 2) ℂ, ∃ ν : VectorMeasure (Pos 0 2) ℂ,
      ν.variation univ ≤ cost * ∏ i, ∑' a, E i a ∧
      (∀ v, HasSum (fun a => p8IndexedFourierChildReadout (V a) v)
        (p8IndexedFourierChildReadout ν v)) ∧
      (∀ x, (μ x).variation univ ≤ cost * ∏ i, ∑' a, E i a) ∧
      (∀ᶠ x in l, ∀ n, p8IndexedFourierChildReadout (μ x) (mode x n) = graph x n) ∧
      Tendsto (fun x => (μ x).etvDist ν) l (𝓝 0) := by
  obtain ⟨μ, ν, hν, hPlane, hμ, hMoving, hLim⟩ :=
    wardAnchoredGraphOrder_tendsto_of_slotMajorants_withRead l U V E hE cost hCost hDom hLim mode graph
  refine ⟨μ, ν, hν, hPlane, hμ, ?_, hLim⟩
  filter_upwards [hDom, hRead] with x hx hr
  exact fun n => hMoving x hx n (hr n)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
