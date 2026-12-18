-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryHistoryVariation
import TiltedIsing.Impl.RG.SelectedFiniteWindowAtRatioTelescope
public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceMass

/-! # The outer-period limit of the signed occurrence at a moving ratio -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Packet7R1 FiniteWindow.TwoRun

/-- A signed scalar occurrence with an ordered source list converges at a moving incoming ratio.
The vertex telescope uses one ratio and one period for both tuples.
The frozen tuple then converges with the moving covariance to the plane row. -/
theorem packet9_selectedMarkedHistory_variation_tendsto_of_incoming_and_ratio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (j : ℕ)
    (z : ℝ → ℂ) (z₀ : ℂ) (hz₀ : ‖z₀‖ < 1/4) (hz : Tendsto z atTop (𝓝 z₀))
    {r q m : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+0))
    (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ i, Fin (f i))
    (hb : A.blackVertex = fun i => (pick (.inl i)).1)
    (hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (hDirs : ∀ i a, (dirs i a).length ≤ 2)
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin m)
    (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin (src i)))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ)
    (hEven : ∀ i, Even (f i))
    (V : ℝ → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ L i, IsFiniteMeasure (V L i).variation]
    (M : ℝ≥0∞) (hM : M ≠ ⊤) (ε : ℝ → ℝ≥0∞)
    (hε : Tendsto ε atTop (𝓝 0)) :
    let D := packet7C3SelectedChart P i
    let ν := nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j z₀)
      A pick H root χ ψ dirs keepSource (.inr anchor) U factor
    let μ (L : ℝ) := if hL : 0 < L then
      haveI : Fact (0 < packet7InitialRadius D / 2 * L) :=
        ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D (z L) j L)
        A pick H root χ ψ dirs keepSource (.inr anchor) U factor
      else 0
    let τ (L : ℝ) := if hL : 0 < L then
      haveI : Fact (0 < packet7InitialRadius D / 2 * L) :=
        ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
      nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D (z L) j L)
        A pick H root χ ψ dirs keepSource (.inr anchor) (V L) factor
      else 0
    (∀ i, (∫⁻ y, referencePlanar_steinerWeight 0 (((2 : ℝ)^j)⁻¹ • y)
      ∂(U i).variation) < ⊤) →
    (∀ᶠ L in atTop, ∀ hL : 0 < L,
      let R : ℝ := ((2 : ℝ)^j)⁻¹
      let T := packet7InitialRadius D / 2 * L
      letI : Fact (0 < R * T) := ⟨mul_pos (by positivity)
        (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
      ∀ i, let w y := referenceUV_torusSteinerWeight (R*T) 0 (R • y)
      (∫⁻ y, w y ∂(U i).variation) ≤ M ∧
      (∫⁻ y, w y ∂(V L i).variation) ≤ M ∧
      (∫⁻ y, w y ∂(V L i - U i).variation) ≤ ε L) →
    Tendsto (fun L : ℝ => (τ L - ν).variation Set.univ) atTop (𝓝 0) := by
  classical
  intro D ν μ τ hWin hIncoming
  letI : Nonempty (Fin 0 ⊕ Fin m) := ⟨.inr anchor⟩
  obtain ⟨κ, hκ, hFixed⟩ := selectedPositionPlacedHistory_weightedVariation_tendsto_of_movingRatio P
  obtain ⟨B, κ', _, hκ', hPrice⟩ := selectedPositionTorusMarkedHistory_variation_le_atRatio P
  let R : ℝ := ((2 : ℝ)^j)⁻¹
  have hR : 0 < R := by dsimp only [R]; positivity
  let T (L : ℝ) := packet7InitialRadius D / 2 * L
  have hT {L : ℝ} (hL : 0 < L) : 0 < T L :=
    mul_pos (packet7InitialRadius_half_pos D) hL
  let I := Set.Ioi (0 : ℝ)
  let l := Filter.comap (Subtype.val : I → ℝ) atTop
  have hMap : Filter.map (Subtype.val : I → ℝ) l = atTop := by
    dsimp only [l, I]
    rw [subtype_coe_map_comap]
    exact inf_eq_left.mpr (le_principal_iff.mpr (eventually_gt_atTop (0 : ℝ)))
  have hWeighted := hFixed i j z z₀ hz₀ hz A pick hb hw H root χ ψ dirs hDirs keepSource
    (.inr anchor) hSlots U factor 0 le_rfl hκ.le hWin
  have hFixedLimit : Tendsto (fun L => VectorMeasure.etvDist (μ L) ν) atTop (𝓝 0) := by
    rw [← hMap, tendsto_map'_iff]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hWeighted
      (fun _ => zero_le) (fun L => ?_)
    letI : Fact (0 < T L.val) := ⟨hT L.property⟩
    letI : Fact (0 < R*T L.val) := ⟨mul_pos hR Fact.out⟩
    change VectorMeasure.etvDist (μ L.val) ν ≤ _
    have hPos : 0 < L.val := L.property
    have hμ : μ L.val = nativePositionPlacedHistoryRow
        (selectedTorusGeometryAtRatio D (z L.val) j L.val)
        A pick H root χ ψ dirs keepSource (.inr anchor) U factor := by
      exact dif_pos hPos
    rw [hμ, VectorMeasure.etvDist, ← lintegral_one]
    exact lintegral_mono fun x : (Fin 0 ⊕ Fin m) → ℝ × ℝ =>
      referenceUV_torusSteinerWeight_one_le (R*T L.val) 0 le_rfl (R • x)
  let kCon := (∑ h : Fin q, (dirs (pick (.inl h)).1 (pick (.inl h)).2).length) +
    ∑ h : Fin q, (dirs (pick (.inr (.inl h))).1 (pick (.inr (.inl h))).2).length
  let C := ‖factor‖ₑ * (ENNReal.ofReal (B/R)^r *
    ENNReal.ofReal (((384/Real.pi^2)*R)^(q-r)) * ENNReal.ofReal ((2*R)^kCon))
  have hC : (((r+1 : ℕ) : ℝ≥0∞) * M^r * C) ≠ ⊤ := by
    dsimp only [C]
    finiteness
  have hGuard : ∀ᶠ L in atTop, ‖z L‖ ≤ (1/2 : ℝ) :=
    (hz.norm.eventually (gt_mem_nhds (hz₀.trans (by norm_num)))).mono fun _ h => h.le
  have hSide : ∀ᶠ L in atTop, 1 ≤ R*L :=
    ((tendsto_const_mul_atTop_of_pos hR).2 tendsto_id).eventually_ge_atTop 1
  have hFiniteError : ∀ᶠ L in atTop, ε L < ⊤ :=
    hε.eventually (gt_mem_nhds ENNReal.zero_lt_top)
  have hDiffBound : ∀ᶠ L in atTop,
      VectorMeasure.etvDist (τ L) (μ L) ≤ ε L * (((r+1 : ℕ) : ℝ≥0∞) * M^r * C) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hGuard, hSide, hIncoming, hFiniteError] with
      L hL hG hS hIn hFin
    letI : Fact (0 < T L) := ⟨hT hL⟩
    letI : Fact (0 < R*T L) := ⟨mul_pos hR Fact.out⟩
    let Y (k : Fin (r+1)) := (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ
    let Δ (k l : Fin (r+1)) : VectorMeasure (Y l) ℂ :=
      if l = k then V L l - U l else if l < k then V L l else U l
    let mass (k : Fin (r+1)) (W : VectorMeasure (Y k) ℂ) :=
      ∫⁻ x, referenceUV_torusSteinerWeight (R*T L) 0 (R • x) ∂W.variation
    let row (W : ∀ k, VectorMeasure (Y k) ℂ) :=
      nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D (z L) j L)
        A pick H root χ ψ dirs keepSource (.inr anchor) W factor
    have hAt (k : Fin (r+1)) : mass k (Δ k k) ≤ ε L := by
      simpa only [Δ, if_pos rfl] using (hIn hL k).2.2
    have hOther (k l : Fin (r+1)) (hne : l ≠ k) : mass l (Δ k l) ≤ M := by
      simp only [Δ, if_neg hne]
      split
      · exact (hIn hL l).2.1
      · exact (hIn hL l).1
    have hEach (k l : Fin (r+1)) : mass l (Δ k l) < ⊤ := by
      by_cases h : l = k
      · subst l
        exact (hAt k).trans_lt hFin
      · exact (hOther k l h).trans_lt hM.lt_top
    haveI (k l : Fin (r+1)) : IsFiniteMeasure (Δ k l).variation := by
      have hOne (x : Y l) : 1 ≤ referenceUV_torusSteinerWeight (R*T L) 0 (R • x) :=
        referenceUV_torusSteinerWeight_one_le (R*T L) 0 le_rfl (R • x)
      have hMono : (∫⁻ _ : Y l, 1 ∂(Δ k l).variation) ≤ mass l (Δ k l) :=
        lintegral_mono hOne
      rw [lintegral_one] at hMono
      exact ⟨hMono.trans_lt (hEach k l)⟩
    have hProd (k : Fin (r+1)) : (∏ l, mass l (Δ k l)) ≤ ε L * M^r := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      apply mul_le_mul' (hAt k)
      have hCard : (Finset.univ.erase k).card = r := by simp
      calc
        _ ≤ ∏ _l ∈ Finset.univ.erase k, M :=
          Finset.prod_le_prod' fun l hl => hOther k l (Finset.ne_of_mem_erase hl)
        _ = M^r := by rw [Finset.prod_const, hCard]
    have hRow (k : Fin (r+1)) : (row (Δ k)).variation Set.univ ≤ ε L * M^r * C :=
      (hPrice i (z L) j hG hL hS 0 le_rfl hκ'.le A pick hb hw H root χ ψ dirs hDirs hEven
        keepSource (.inr anchor) (Δ k) factor (hEach k)).trans (mul_le_mul' (hProd k) le_rfl)
    simp only [VectorMeasure.etvDist, τ, μ, dite_eq_left hL]
    change (row (V L) - row U).variation Set.univ ≤ _
    rw [selectedTorusPlacedHistoryAtRatio_sub_eq_sum D (z L) j L A pick H root χ ψ dirs
      keepSource (.inr anchor) (V L) U factor]
    calc
      _ ≤ ∑ k, (row (Δ k)).variation Set.univ := by
        simpa only [Measure.finsetSum_apply] using
          (VectorMeasure.variation_finsetSum_le Finset.univ (fun k => row (Δ k))) Set.univ
      _ ≤ ∑ _k : Fin (r+1), ε L * M^r * C := Finset.sum_le_sum fun k _ => hRow k
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ac_rfl
  have hChange : Tendsto (fun L => VectorMeasure.etvDist (τ L) (μ L)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.mul_const hε (Or.inr hC))
      (.of_forall fun _ => zero_le) hDiffBound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hChange.add hFixedLimit)
    (.of_forall fun _ => zero_le) ?_
  exact .of_forall fun L => VectorMeasure.etvDist_triangle (μ := τ L) (ν := μ L) (ξ := ν)

end TiltedIsing.Impl.RG.Weak51
