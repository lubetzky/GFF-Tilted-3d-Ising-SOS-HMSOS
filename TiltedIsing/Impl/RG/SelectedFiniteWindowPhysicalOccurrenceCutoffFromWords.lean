-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
public import TiltedIsing.Impl.RG.SelectedTorusReceivingGroupedMass
import TiltedIsing.Impl.RG.RouteBReferenceOccurrenceUVLimit
import all TiltedIsing.Impl.RG.SelectedWindowEnvelope
import all TiltedIsing.Impl.Reference.NativeUVInputC3DisplacementLimit

/-! # Physical occurrence cutoff from the prepared word comparison -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The actual finite-window occurrences converge to the torus rows at
the cutoff-free incoming ratio. The same summable price controls
all the finite rows on the cutoff tail and all their limits. -/
theorem selectedP267PhysicalOccurrenceCutoff_of_preparedWordVariation
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
      (κ A δ : ℝ), 0 ≤ κ → κ ≤ κ₀ → 0 < A → 0 < δ →
      32 * Real.sqrt (384 / Real.pi^2) ≤ A →
    ∀ (U : Window → SelectedPlaneWords) (V : ℝ → SelectedPlaneWords)
      (Z : ℝ → ℂ) (M : PlaneInputIndex → ℝ≥0∞),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := packet7InitialRadius D/2*L
      let w (L : ℝ) (hL : 0 < L) (N : ℕ) : Window := ⟨D,L,hL,N⟩
      let active (q : PlaneInputIndex) := Even q.1 ∧ 0 < q.1 ∧ q.2.1 ≤ 2
      let limit (L : ℝ) (o : SelectedP180ScalarOccurrence) : VM 0 2 :=
        if hL : 0 < L then
          letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
          let d := o.2.1
          nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D (Z L) j L)
            (selectedPlaneOccurrenceFamily d) d.pick o.2.2 0
            (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
            (fun k a => selectedPlaneDirections (d.legs k a)) d.sourceSlots (.inr 1)
            (fun k => selectedPlaneVertexInput d (V L) o.1 k) (selectedPlaneOccurrenceFactor d)
        else 0
      (∀ q, M q < ⊤) → (∑' q, envelopeActivity A δ j M q) < ⊤ →
      ENNReal.ofReal B * (∑' q, envelopeActivity A δ j M q) < 1 →
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        letI : Fact (0 < R*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
          (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
        ‖Z L‖ < 1/2 ∧ Tendsto (fun N => zAt (w L hL N) g j) atTop (𝓝 (Z L)) ∧
        (∀ᶠ N : ℕ in atTop, ‖zAt (w L hL N) g j‖ ≤ 1/2 ∧
          ∀ q, active q → torusReceivingWordMass (T L) κ j (U (w L hL N)) q ≤ M q) ∧
        ∀ q, active q → Tendsto (fun N => VectorMeasure.etvDist
          (U (w L hL N) q.1 q.2.1 q.2.2.1 q.2.2.2) (V L q.1 q.2.1 q.2.2.1 q.2.2.2)) atTop (𝓝 0)) →
      ∃ e : SelectedP180ScalarOccurrence → ℝ≥0∞, (∑' o, e o) ≠ ⊤ ∧
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          (∀ o, (limit L o).variation univ ≤ e o) ∧
          (∀ᶠ N : ℕ in atTop, ∀ o,
            (selectedP180FiniteWindowOccurrenceTerm (w L hL N) g j (U (w L hL N)) o).variation univ ≤ e o) ∧
          ∀ o, Tendsto (fun N => VectorMeasure.etvDist
            (selectedP180FiniteWindowOccurrenceTerm (w L hL N) g j (U (w L hL N)) o) (limit L o))
            atTop (𝓝 0) := by
  classical
  obtain ⟨B,κ₀,hB,hκ₀,H⟩ := selectedP180FiniteWindowOccurrence_variation_le_of_wordPrice P
  refine ⟨B,κ₀,hB,hκ₀,?_⟩
  intro i g j κ A δ hκ hκcap hA hδ hA' U V Z M D R T w active limit hM hAct hSmall hWords
  let price (o : SelectedP180ScalarOccurrence) := occurrenceEnvelope B j M o.1 o.2.1
  have hPrice : (∑' o, price o) ≠ ⊤ :=
    (occurrenceEnvelope_tsum_lt_top B A δ j M hB.le hA hδ hA'
      (fun q => (hM q).ne) hAct hSmall).ne
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hSize : ∀ᶠ L : ℝ in atTop, 1 ≤ R*L := by
    filter_upwards [eventually_ge_atTop (1/R)] with L h
    exact ((div_le_iff₀ hR).mp h).trans_eq (mul_comm _ _)
  refine ⟨price,hPrice,?_⟩
  filter_upwards [hWords,hSize] with L hL hSizeL
  intro hPos
  letI : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hPos⟩
  letI : Fact (0 < R*T L) := ⟨mul_pos hR Fact.out⟩
  obtain ⟨hz,hzLim,hWin,hDiff⟩ := hL hPos
  let good (N : ℕ) := ‖zAt (w L hPos N) g j‖ ≤ 1/2 ∧
    ∀ q, active q → torusReceivingWordMass (T L) κ j (U (w L hPos N)) q ≤ M q
  let U' N := if good N then U (w L hPos N) else V L
  have hv (o : SelectedP180ScalarOccurrence) (k : Fin (o.2.1.r+1)) :
      active (inputTuple o.1 o.2.1.r ⟨o.2.1,rfl⟩ k) := by
    refine ⟨o.2.1.fields_even k,o.2.1.fields_positive k,?_⟩
    change o.2.1.sources k ≤ 2
    simpa using Fintype.card_le_of_injective _ (o.2.1.sourceSlots_ordered k).injective
  have hFinite (o : SelectedP180ScalarOccurrence) (N : ℕ) (hN : good N) (k : Fin (o.2.1.r+1)) :
      IsFiniteMeasure (selectedPlaneVertexInput o.2.1 (U (w L hPos N)) o.1 k).variation := by
    letI : Nonempty (Fin (o.2.1.fields k) ⊕ Fin (o.2.1.sources k)) :=
      ⟨.inl ⟨0,o.2.1.fields_positive k⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R*T L) κ hκ (R • x)).trans_lt
      ((hN.2 _ (hv o k)).trans_lt (hM _))
  have hWordLim (o : SelectedP180ScalarOccurrence) (k : Fin (o.2.1.r+1)) :
      Tendsto (fun N => VectorMeasure.etvDist (selectedPlaneVertexInput o.2.1 (U (w L hPos N)) o.1 k)
        (selectedPlaneVertexInput o.2.1 (V L) o.1 k)) atTop (𝓝 0) := hDiff _ (hv o k)
  have hLim (o : SelectedP180ScalarOccurrence) :
      Tendsto (fun N => VectorMeasure.etvDist
        (selectedP180FiniteWindowOccurrenceTerm (w L hPos N) g j (U (w L hPos N)) o) (limit L o))
        atTop (𝓝 0) := by
    letI hV (k : Fin (o.2.1.r+1)) :
        IsFiniteMeasure (selectedPlaneVertexInput o.2.1 (V L) o.1 k).variation := by
      obtain ⟨N,hN,hf⟩ := (hWin.and ((hWordLim o k).eventually_lt_const ENNReal.zero_lt_top)).exists
      letI := hFinite o N hN k
      apply finiteVariation_of_etvDist_lt_top _ (selectedPlaneVertexInput o.2.1 (U (w L hPos N)) o.1 k)
      rwa [VectorMeasure.etvDist_comm]
    letI hU (N : ℕ) (k : Fin (o.2.1.r+1)) :
        IsFiniteMeasure (selectedPlaneVertexInput o.2.1 (U' N) o.1 k).variation := by
      by_cases hN : good N
      · simpa only [U',ite_eq_left hN] using hFinite o N hN k
      · simpa only [U',ite_eq_right hN] using hV k
    have hGood : ∀ᶠ N : ℕ in atTop, good N := hWin
    have h := routeB_finiteWindowOccurrence_variation_tendsto_of_words_and_ratio D g L hPos j o U' (V L)
      (Z L) hz hzLim (fun k => (hWordLim o k).congr' (hGood.mono fun N hN => by
        simp only [U',ite_eq_left hN]))
    simp only [limit,dite_eq_left hPos] at h ⊢
    exact h.congr' (hGood.mono fun N hN => by simp only [U',ite_eq_left hN,w])
  have hDom : ∀ᶠ N : ℕ in atTop, ∀ o,
      (selectedP180FiniteWindowOccurrenceTerm (w L hPos N) g j (U (w L hPos N)) o).variation univ ≤ price o := by
    filter_upwards [hWin] with N hN o
    let d := o.2.1
    let p (k : Fin (d.r+1)) := inputTuple o.1 d.r ⟨d,rfl⟩ k
    letI _ (k : Fin (d.r+1)) := hFinite o N hN k
    have h := H i g j L hPos N hSizeL hN.1 κ hκ hκcap d o.2.2 (U (w L hPos N)) o.1
      (fun k => M (p k)) (fun k => hM (p k)) (fun k => hN.2 (p k) (hv o k))
    refine h.trans_eq ?_
    dsimp only [price,occurrenceEnvelope,d,p,R]
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity : 0 ≤ B / ((2 : ℝ)^j)⁻¹)]
  refine ⟨fun o => ?_,hDom,hLim⟩
  exact variation_le_of_eventually_le_and_etvDist _ _ _ (hDom.mono fun _ h => h o) (hLim o)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
