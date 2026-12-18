-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowUncontractedPrice
public import TiltedIsing.Impl.Reference.PositionPlaneSizeStep
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryHistoryVariation
import TiltedIsing.Impl.RG.SelectedFiniteWindowPlanePriceLimit
import all TiltedIsing.Impl.RG.SelectedFiniteWindowNativeRetainedPrice

/-! # A strong spatial price on the plane pretrim cuts -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The signed retained cut on the plane inherits its wordwise torus
price as the evaluation period tends to infinity. -/
theorem finiteWindowGroupedOrdinaryCut_planeLabelMass_le_of_wordPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (κ a : ℝ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        0 ≤ κ → κ ≤ κ₀ → ‖z‖ < 1/4 → 0 < a →
        ∀ (U : SelectedPlaneWords) (M : PlaneInputIndex → ℝ≥0∞),
          (∀ q, M q < ⊤) →
          (∀ (r : ℕ) (p : FiniteWindowGroupedCutIndex r) k,
            (∫⁻ x, referencePlanar_steinerWeight κ (R • x)
              ∂(U (p.1 k).1.val 0 (p.1 k).2 Fin.elim0).variation) ≤
                M (finiteWindowAllocatedInputIndex Fin.elim0 Fin.elim0 k (p.1 k))) →
          ∀ p : Σ r, FiniteWindowGroupedCutIndex r,
            let K := finiteWindowGroupedCut p.2.1 p.2.2
            let dirs := K.directions (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
            let plane := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p.2
            nativePositionPlaneLabelMass κ a R dirs plane ≤
              finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 p.2.1 p.2.2 := by
  obtain ⟨B,Γ,κ₁,hB,hΓ,hκ₁,H⟩ := finiteWindowGroupedCut_mass_le_of_retainedPrice P
  obtain ⟨κ₂,hκ₂,hLim⟩ := selectedPositionRetainedSubset_weightedVariation_tendsto_of_movingRatio P
  refine ⟨B,Γ,min κ₁ κ₂,hB,hΓ,lt_min hκ₁ hκ₂,?_⟩
  intro i z κ a j D R hκ hκ₀ hz ha U M hM hWord p K₀ dirs₀ plane₀
  let I := Σ r, FiniteWindowGroupedCutIndex r
  let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
  let dirs (p : I) := (K p).directions fun k => selectedPlaneDirections ∘ (p.2.1 k).2
  let plane (p : I) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p.2
  let price (p : I) := finiteWindowGroupedRetainedPrice j a B Γ M
    (Fin.elim0 : Fin 0 → Fin 3) Fin.elim0 p.2.1 p.2.2
  let S := {L : ℝ // 0 < L}
  let l : Filter S := comap Subtype.val atTop
  letI : l.NeBot := comap_val_atTop_neBot
  let T (L : S) : Ioi (0 : ℝ) :=
    ⟨packet7InitialRadius D/2*L.val, mul_pos (packet7InitialRadius_half_pos D) L.property⟩
  let tor (L : S) :=
    letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
    finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio D z j L.val) U p.2
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hScale : Tendsto (fun L : S => (T L).val) l atTop :=
    (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).2 tendsto_comap
  let w k := U (p.2.1 k).1.val 0 (p.2.1 k).2 Fin.elim0
  let q k := finiteWindowAllocatedInputIndex (Fin.elim0 : Fin 0 → Fin 3) Fin.elim0 k (p.2.1 k)
  let (k : Fin (p.1+1)) : Nonempty (Slots (p.2.1 k).1.val 0) :=
    ⟨.inl ⟨0,(p.2.1 k).1.property.2⟩⟩
  have hW (k) : (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(w k).variation) < ⊤ :=
    (hWord p.1 p.2 k).trans_lt (hM (q k))
  letI (k : Fin (p.1+1)) : IsFiniteMeasure (w k).variation := ⟨by
    rw [← lintegral_one]
    exact (lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ hκ (R • y)).trans_lt (hW k)⟩
  have hVar := hLim i j (fun _ => z) z hz tendsto_const_nhds (K p) 0
    (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
    (fun k k' => selectedPlaneDirections_length_le_two ((p.2.1 k).2 k'))
    (Fin.elim0 : Fin 0 → Σ _ : Fin (p.1+1), Fin 0)
    (fun k => inferInstance) w (fun _ => 1) ((p.1+1 : ℂ)⁻¹)
    κ hκ (hκ₀.trans (min_le_right ..)) hW
  let spatial (L : S) : Pos (K p).degree 0 → ℝ≥0∞ :=
    letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
    referenceUV_torusSteinerWeight (R*(T L).val) κ
  have hTor : Tendsto (fun L : S => ∫⁻ y, spatial L (R • y) ∂(tor L-plane p).variation)
      l (𝓝 0) := hVar
  let : Nonempty (Slots (K p).degree 0) := ⟨.inl ⟨0,(K p).degree_pos⟩⟩
  have hUnweighted : Tendsto (fun L : S => (plane p-tor L).variation univ) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTor
      (fun _ => zero_le) fun L => ?_
    letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
    rw [show plane p-tor L = -(tor L-plane p) by abel,
      VectorMeasure.variation_neg, ← lintegral_one]
    exact lintegral_mono fun y => referenceUV_torusSteinerWeight_one_le (R*(T L).val) κ hκ (R • y)
  let e := ENNReal.ofReal (a^(K p).degree * (Real.sqrt R)^(K p).degree *
    R^(ordinaryJetOrder (dirs p)+0) / R^2)
  have he : e ≠ 0 := (ENNReal.ofReal_pos.mpr (by
    positivity : 0 < a^(K p).degree * (Real.sqrt R)^(K p).degree *
      R^(ordinaryJetOrder (dirs p)+0) / R^2)).ne'
  have he' : e ≠ ⊤ := ENNReal.ofReal_ne_top
  have hBound : ∀ᶠ L in l, (∫⁻ y, spatial L (R • y) ∂(tor L).variation) ≤ e⁻¹*price p := by
    have hs := ((tendsto_const_mul_atTop_of_pos hR).2
      (tendsto_comap : Tendsto (Subtype.val : S → ℝ) l atTop)).eventually_ge_atTop 1
    filter_upwards [hs] with L hL
    letI : Fact (0 < (T L).val) := ⟨(T L).property⟩
    letI : Fact (0 < R*(T L).val) := ⟨mul_pos hR (T L).property⟩
    let alloc : Fin 0 → Fin (p.1+1) := Fin.elim0
    have hBoundWord k : torusReceivingWordMass (T L).val κ j U (q k) ≤ M (q k) := by
      refine le_trans ?_ (hWord p.1 p.2 k)
      let idx (m : ℕ) (c : Fin m → Fin 3) : PlaneInputIndex :=
        ⟨(p.2.1 k).1.val,m,(p.2.1 k).2,c⟩
      have hIdx {m : ℕ} (hm : m = 0) (c : Fin m → Fin 3) : idx m c = idx 0 Fin.elim0 := by
        subst m
        rw [Subsingleton.elim c Fin.elim0]
      have hq : q k = idx 0 Fin.elim0 := hIdx Fintype.card_eq_zero _
      rw [hq]
      change (∫⁻ y, referenceUV_torusSteinerWeight (R*(T L).val) κ (R • y) ∂(w k).variation) ≤ _
      exact lintegral_mono fun y => referencePlanar_torusSteinerWeight_le_planar (R*(T L).val) κ hκ (R • y)
    have h := H i z κ a j L.val L.property hκ (hκ₀.trans (min_le_left ..))
      (hz.le.trans (by norm_num)) hL ha.le U M Fin.elim0 alloc p.2.1 p.2.2 (fun _ => hM _) hBoundWord
    have hEq := allocatedCut_zero_eq_ordinaryCut p.2 (selectedTorusGeometryAtRatio D z j L.val) U alloc
    dsimp only at hEq h
    rw [hEq] at h
    have hp : e*(∫⁻ y, spatial L (R • y) ∂(tor L).variation) ≤ price p := h.2
    calc
      _ = e⁻¹*(e*(∫⁻ y, spatial L (R • y) ∂(tor L).variation)) :=
        (ENNReal.inv_mul_cancel_left he he').symm
      _ ≤ _ := mul_le_mul' le_rfl hp
  have hLimit := finiteWindowPlaneSteiner_mass_le_of_periodVariation T hScale R κ hR hκ tor (plane p)
    hUnweighted (e⁻¹*price p) hBound
  change e*(∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(plane p).variation) ≤ price p
  exact (mul_le_mul' le_rfl hLimit).trans_eq (ENNReal.mul_inv_cancel_left he he')

/-- The complete plane pretrim inherits the ordinary cut price at the
same Steiner exponent as the incoming plane words. The limiting
argument evaluates the same signed cut at increasing periods. -/
theorem finiteWindowGroupedOrdinaryCut_planeMass_le_of_wordPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (κ a A : ℝ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      0 ≤ κ → κ ≤ κ₀ → ‖z‖ < 1/4 → 0 < a → 0 < A →
      a+A/4 ≤ A → Γ ≤ (A/4)^2 → a+4*Real.sqrt Γ ≤ A →
      ∀ (U : SelectedPlaneWords) (M : PlaneInputIndex → ℝ≥0∞),
        (∀ q, M q < ⊤) →
        (∀ (r : ℕ) (p : FiniteWindowGroupedCutIndex r) k,
          (∫⁻ x, referencePlanar_steinerWeight κ (R • x)
            ∂(U (p.1 k).1.val 0 (p.1 k).2 Fin.elim0).variation) ≤
              M (finiteWindowAllocatedInputIndex Fin.elim0 Fin.elim0 k (p.1 k))) →
        let t := ENNReal.ofReal (2*(B/Γ))
        let x := ∑' q, envelopeActivity A 1 j M q
        let I := Σ r, FiniteWindowGroupedCutIndex r
        let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
        let dirs (p : I) := (K p).directions fun k => selectedPlaneDirections ∘ (p.2.1 k).2
        let plane (p : I) :=
          finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j z) U p.2
        t*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ →
        nativeJetPlaneFamilyMass (fun p : I => (K p).degree) κ a R R dirs plane ≤ 2*x+C*t*(2*x)^2 := by
  obtain ⟨B,Γ,κ₀,hB,hΓ,hκ₀,H⟩ := finiteWindowGroupedOrdinaryCut_planeLabelMass_le_of_wordPrice P
  obtain ⟨C,hC,hSum⟩ := finiteWindowGroupedOrdinaryCutPrice_series_le_of_quarterReserve
  refine ⟨B,Γ,κ₀,hB,hΓ,hκ₀,C,hC,?_⟩
  intro i z κ a A j D R hκ hκ₀' hz ha hA haA hGram hConn U M hM hWord t x I K dirs plane hSmall
  unfold nativeJetPlaneFamilyMass
  exact (ENNReal.tsum_le_tsum (H i z κ a j hκ hκ₀' hz ha U M hM hWord)).trans
    (hSum j a A B Γ ha.le hA hB.le hΓ haA hGram hConn M hSmall)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
