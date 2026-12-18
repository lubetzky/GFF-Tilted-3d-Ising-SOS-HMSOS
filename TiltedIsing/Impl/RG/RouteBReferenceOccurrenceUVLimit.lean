-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFixedPeriodVariation
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import all TiltedIsing.Impl.RG.SelectedMovingRatioOccurrenceMass
import Mathlib.Tactic

/-! # UV removal for a scalar occurrence at the actual window ratio -/

public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters
open TiltedIsing.Impl.Grassmann

private theorem connectedHistory_tendsto_of_ratio
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (z : ℕ → ℂ) (z₀ : ℂ) (hz : ‖z₀‖ < 1 / 2) (hratio : Tendsto z atTop (𝓝 z₀))
    {r q : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+0))
    (S : Finset (ForestPair (Fin (r+1))))
    (hTree : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length)
    (χ ψ : Fin q → Bool) (db dw : Fin q → List (Fin 2))
    (anchor : Fin 0 ⊕ Fin 2) (factor : ℂ)
    (U : ℕ → ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
    [∀ N k, IsFiniteMeasure (U N k).variation]
    (V : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
    [∀ k, IsFiniteMeasure (V k).variation]
    (hUV : ∀ k, Tendsto (fun N => VectorMeasure.etvDist (U N k) (V k)) atTop (𝓝 0)) :
    let Y := ∀ k : Fin (r+1), (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ
    let X := Fin S.toList.length → ℝ × ℝ
    ∀ (bl wh : Y × X → Fin q → ℝ × ℝ)
      (ret : Y × X → (Fin 0 ⊕ Fin 2) → ℝ × ℝ),
    Measurable (fun p => (bl p, wh p)) → Measurable ret →
    let T := packet7InitialRadius D / 2 * L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let row (u : ℂ) (W : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :=
      nativePositionConnectedHistoryRow (selectedTorusGeometryAtRatio D u j L)
        A S H χ ψ db dw anchor bl wh ret (referenceUV_coefficientProduct W) factor
    Tendsto (fun N => VectorMeasure.etvDist (row (z N) (U N)) (row z₀ V))
      atTop (𝓝 0) := by
  classical
  intro Y X bl wh ret hbw hret T row
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  let m : Measure X := Measure.pi fun _ =>
    (volume : Measure (ℝ × ℝ)).restrict (closedBall 0 (T/2))
  letI (i : Fin S.toList.length) :
      IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict (closedBall 0 (T/2))) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  letI : IsFiniteMeasure m := by dsimp [m]; infer_instance
  let pin (p : Y × X) := referenceUV_wrapReanchor T anchor (ret p)
  let sign (p : Y × X) := referenceUV_liftSign (referenceUV_wrapImages T anchor (ret p))
  have hsign : Measurable sign :=
    (measurable_of_countable (referenceUV_liftSign (f := 0) (q := 2))).comp
      ((referenceUV_wrapImages_measurable T anchor).comp hret)
  have hpin : Measurable pin := (referenceUV_wrapReanchor_measurable T anchor).comp hret
  have hUnit (p : Y × X) : ‖sign p‖ = 1 := by
    as_aux_lemma =>
      rcases referenceUV_wrapSign_one_or_neg_one (referenceUV_wrapImages T anchor (ret p))
        with h | h
      · change sign p = 1 at h
        rw [h, norm_one]
      · change sign p = -1 at h
        rw [h, norm_neg, norm_one]
  let covariance (u : ℂ) (p : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) :=
    torusCovarianceAtRatio D u j L χ ψ p.1 p.2 db dw
  let positions (p : Y × X) := (bl p, wh p)
  let C (u : ℂ) := covariance u ∘ positions
  let value (M : Matrix (Fin q) (Fin q) ℂ) :=
    factor * nativePositionHistoryDensity A M S H
  have hC (u : ℂ) : Measurable (C u) := by
    have hm : Measurable (covariance u) :=
      measurable_torusCovarianceAtRatio D u j hL χ ψ db dw
    have hp : Measurable positions := hbw
    have hc := hm.comp hp
    exact hc
  have hf : Continuous value := by
    have hd := continuous_nativePositionHistoryDensity A S hTree H
    exact continuous_const.mul hd
  have hCont (p : Y × X) :
      ContinuousOn (fun u => C u p) (ball (0 : ℂ) (1 / 2)) :=
    continuousOn_torusCovarianceAtRatio_ratio D j L χ ψ (bl p) (wh p) db dw
  have hCompact (ρ : ℝ) (hρ : ρ < 1 / 2) :
      ∃ K : Set (Matrix (Fin q) (Fin q) ℂ), IsCompact K ∧
        ∀ u ∈ closedBall (0 : ℂ) ρ, ∀ p, C u p ∈ K := by
    obtain ⟨K,hK,hRange⟩ := torusCovarianceAtRatio_compact_range D j L ρ hρ χ ψ db dw
    exact ⟨K, hK, fun u hu p => hRange u hu (bl p) (wh p)⟩
  let result (u : ℂ) (W : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :=
    pinnedHistoryPushforward (referenceUV_coefficientProduct W) m (fun p => sign p * value (C u p)) pin
  have hRow (u : ℂ) (W : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :
      row u W = result u W := by
    as_aux_lemma =>
      unfold row result nativePositionConnectedHistoryRow
      rfl
  have hResult := @routeB_pinnedHistoryPushforward_etvDist_tendsto_of_cutoff_and_ratio (r+1)
    (fun k => (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) _ X
    ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) (Matrix (Fin q) (Fin q) ℂ) _ _ _ _ _ _
    U inferInstance V inferInstance hUV m inferInstance
    z z₀ hz hratio C hC hCont hCompact value hf sign hsign hUnit pin hpin
  refine hResult.congr (fun N => ?_)
  change VectorMeasure.etvDist (result (z N) (U N)) (result z₀ V) =
    VectorMeasure.etvDist (row (z N) (U N)) (row z₀ V)
  exact congrArg₂ VectorMeasure.etvDist (hRow (z N) (U N)).symm (hRow z₀ V).symm

private theorem placedHistory_tendsto_of_ratio
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (z : ℕ → ℂ) (z₀ : ℂ) (hz : ‖z₀‖ < 1 / 2) (hratio : Tendsto z atTop (𝓝 z₀))
    {r q : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+0))
    (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ k, Fin (f k))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (χ ψ : Fin q → Bool)
    (dirs : ∀ k, Fin (f k) → List (Fin 2)) (sourceSlots : Fin 2 → Σ k, Fin (src k))
    (anchor : Fin 0 ⊕ Fin 2) (factor : ℂ)
    (U : ℕ → ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
    [∀ N k, IsFiniteMeasure (U N k).variation]
    (V : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
    [∀ k, IsFiniteMeasure (V k).variation]
    (hUV : ∀ k, Tendsto (fun N => VectorMeasure.etvDist (U N k) (V k)) atTop (𝓝 0)) :
    let T := packet7InitialRadius D / 2 * L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let row (u : ℂ) (W : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ) :=
      nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D u j L)
        A pick H root χ ψ dirs sourceSlots anchor W factor
    Tendsto (fun N => VectorMeasure.etvDist (row (z N) (U N)) (row z₀ V))
      atTop (𝓝 0) := by
  classical
  intro T row
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  let Y := ∀ k : Fin (r+1), (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ
  let X := Fin H.1.val.toList.length → ℝ × ℝ
  let placed (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
  let pos (p : Y × X) (l : Σ k, Fin (f k)) := placed p l.1 (.inl l.2)
  let b (k : Fin q) := pick (.inl k)
  let w (k : Fin q) := pick (.inr (.inl k))
  let bl (p : Y × X) (k : Fin q) := pos p (b k)
  let wh (p : Y × X) (k : Fin q) := pos p (w k)
  let db (k : Fin q) := dirs (b k).1 (b k).2
  let dw (k : Fin q) := dirs (w k).1 (w k).2
  let ret (p : Y × X) (a : Fin 0 ⊕ Fin 2) :=
    Sum.elim (fun k => pos p (pick (.inr (.inr k))))
      (fun k => placed p (sourceSlots k).1 (.inr (sourceSlots k).2)) a
  have hp : Measurable placed := nativePositionHistoryPlacement_measurable A pick H root
  have hret : Measurable ret := by
    apply Measurable.of_eval
    intro a
    cases a with
    | inl a => exact Fin.elim0 a
    | inr a =>
      exact (measurable_pi_apply (.inr (sourceSlots a).2)).comp
        ((measurable_pi_apply (sourceSlots a).1).comp hp)
  have hpos (l : Σ k, Fin (f k)) : Measurable (fun p => pos p l) := by
    change Measurable (fun p : Y × X => placed p l.1 (.inl l.2))
    exact (measurable_pi_apply (.inl l.2 : Fin (f l.1) ⊕ Fin (src l.1))).comp
      ((measurable_pi_apply l.1).comp hp)
  have hbw : Measurable (fun p => (bl p,wh p)) :=
    (Measurable.of_eval fun k => hpos (b k)).prodMk (Measurable.of_eval fun k => hpos (w k))
  exact connectedHistory_tendsto_of_ratio D hL j z z₀ hz hratio A
    H.1.val H.1.property H.2.val χ ψ db dw anchor factor U V hUV bl wh ret hbw hret

/-- At a fixed physical period, the ordered scalar occurrence converges
in variation when its incident prepared words converge in variation
and the window selects a converging incoming ratio inside the guarded
disc. The limit uses that ratio on the same torus and at the same anchor. -/
theorem routeB_finiteWindowOccurrence_variation_tendsto_of_words_and_ratio
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L) (j : ℕ)
    (o : SelectedP180ScalarOccurrence) (U : ℕ → SelectedPlaneWords) (V : SelectedPlaneWords)
    [∀ N k, IsFiniteMeasure (selectedPlaneVertexInput o.2.1 (U N) o.1 k).variation]
    [∀ k, IsFiniteMeasure (selectedPlaneVertexInput o.2.1 V o.1 k).variation]
    (z : ℂ) (hz : ‖z‖ < 1 / 2)
    (hratio : Tendsto (fun N => zAt ⟨D,L,hL,N⟩ g j) atTop (𝓝 z))
    (hUV : ∀ k, Tendsto (fun N => VectorMeasure.etvDist
      (selectedPlaneVertexInput o.2.1 (U N) o.1 k)
      (selectedPlaneVertexInput o.2.1 V o.1 k)) atTop (𝓝 0)) :
    let T := packet7InitialRadius D / 2 * L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let d := o.2.1
    let limit := nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D z j L)
      (selectedPlaneOccurrenceFamily d) d.pick o.2.2 0
      (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
      (fun k a => selectedPlaneDirections (d.legs k a)) d.sourceSlots (.inr 1)
      (fun k => selectedPlaneVertexInput d V o.1 k) (selectedPlaneOccurrenceFactor d)
    Tendsto (fun N => VectorMeasure.etvDist
      (selectedP180FiniteWindowOccurrenceTerm ⟨D,L,hL,N⟩ g j (U N) o) limit) atTop (𝓝 0) := by
  intro T d target
  exact placedHistory_tendsto_of_ratio D hL j (fun N => zAt ⟨D,L,hL,N⟩ g j)
    z hz hratio (selectedPlaneOccurrenceFamily d) d.pick o.2.2 0
    (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
    (fun k a => selectedPlaneDirections (d.legs k a)) d.sourceSlots (.inr 1)
    (selectedPlaneOccurrenceFactor d) (fun N k => selectedPlaneVertexInput d (U N) o.1 k)
    (fun k => selectedPlaneVertexInput d V o.1 k) hUV

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
