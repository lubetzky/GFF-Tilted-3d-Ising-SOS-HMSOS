-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNextShellPrepared
public import TiltedIsing.Impl.RG.RouteBReferenceHistoryIntegrability

/-! # Quantitative Route B plane successor through a fixed source order -/

public section

open MeasureTheory
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- In a positive even field sector, finite total activity controls
the weighted variation of each incoming word. -/
theorem boundedSourceInputMass_of_activity
    (M j : ℕ) (κ A δ : ℝ) (U : SelectedPlaneWords)
    (hκ : 0 ≤ κ) (hA : 0 < A) (hδ : 0 < δ)
    (hE : (∑' p, boundedSourceInputActivity M κ A δ j U p) < ⊤)
    (f m : ℕ) (he : Even f) (hf : 2 ≤ f) (hm : m ≤ M)
    (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3) :
    IsFiniteMeasure (U f m β col).variation ∧
      (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x)
        ∂(U f m β col).variation) < ⊤ := by
  let R := ((2 : ℝ)^j)⁻¹
  have hR : 0 < R := by unfold R; positivity
  let C := (A*Real.sqrt R)^f * R^(ordinaryJetOrder (selectedPlaneDirections ∘ β)+m) /
    R^2 * δ^m / m.factorial
  have hC : 0 < C := by unfold C; positivity
  have hSingle := (ENNReal.le_tsum (⟨f,m,β,col⟩ : PlaneInputIndex)).trans_lt hE
  change boundedSourceInputActivity M κ A δ j U ⟨f,m,β,col⟩ < ⊤ at hSingle
  rw [boundedSourceInputActivity, ite_eq_left ⟨he, by omega, hm⟩] at hSingle
  change ENNReal.ofReal C *
    (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U f m β col).variation) < ⊤ at hSingle
  have hMoment : (∫⁻ x, referencePlanar_steinerWeight κ (R • x)
      ∂(U f m β col).variation) < ⊤ := by
    by_contra! h
    simp [top_le_iff.mp h, ENNReal.ofReal_ne_zero_iff.mpr hC] at hSingle
  let : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0, by omega⟩⟩
  have hle : (U f m β col).variation Set.univ ≤
      ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U f m β col).variation := by
    simpa only [lintegral_one] using
      lintegral_mono (fun x => referencePlanar_steinerWeight_one_le κ hκ (R • x))
  exact ⟨⟨hle.trans_lt hMoment⟩,hMoment⟩

/-- The signed setwise successor at every source length through the
same cutoff inherits the receiving degree sum, including the ordinary
kinetic correction. The current activity is taken at the field price
that pays both the retained legs and the receiving divisor. -/
theorem packet9RouteBReferencePricedSuccessor_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B cap : ℝ, 0 < B ∧ 0 < cap ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j M : ℕ)
        (κ A δ t a : ℝ) (U : SelectedPlaneWords),
        let D := packet7C3SelectedChart P i
        let E := ∑' p, boundedSourceInputActivity M κ (t*A) δ j U p
        0 ≤ κ → κ ≤ cap → 0 < A → 0 < δ → 1 ≤ t → 0 ≤ a →
        32 * Real.sqrt (384 / Real.pi^2) ≤ A →
        4 * (Fintype.card SelectedPlaneLeg : ℝ) * a ≤ t →
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/2 →
        E < ⊤ → ENNReal.ofReal B * E < 1 →
        ∃ V : SelectedPlaneWords,
          (∀ f m (hf : 0 < f), Even f → m ≤ M → ∀ β col,
            IsFiniteMeasure (V f m β col).variation ∧
            ∀ X, HasSum (fun d : SelectedPlaneShape (m := m) β =>
              selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0,hf⟩) X) (V f m β col X)) ∧
          ∀ m, m ≤ M →
            (∑' f : ℕ, ∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3),
              boundedSourceInputActivity M κ a 1 (j+1) (prepared D g (j+1) V) ⟨f,m,z⟩) ≤
            ENNReal.ofReal (8 * (3 : ℝ)^m * m.factorial / δ^m) *
              E * (∑' r : ℕ, (ENNReal.ofReal B * E)^r) +
              if m = 0 then ENNReal.ofReal (8 * a^2 * ‖nativeStepRatio D g (j+1)‖) else 0 := by
  classical
  obtain ⟨B,cap,hB,hCap,hHistory⟩ := packet9RouteBReferenceHistory_integrable_of_preparedMass P
  refine ⟨B,cap,hB,hCap,?_⟩
  intro i g j M κ A δ t a U D E hκ hκcap hA hδ ht ha hReserve hPrice hz hz' hE hSmall
  let R := ((2 : ℝ)^j)⁻¹
  have hR : 0 < R := by unfold R; positivity
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hInput := boundedSourceInputMass_of_activity M j κ (t*A) δ U hκ
    (mul_pos ht' hA) hδ hE
  have hShapes (f m : ℕ) (hm : m ≤ M) (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3) :
      (∑' d : SelectedPlaneShape (m := m) β, shapeMajorant B κ j U col d) < ⊤ := by
    have hBound := boundedSourceShapeMass_mul_price_le M B κ A δ t j U hB.le hA hδ ht
      hReserve β col hm
    dsimp only at hBound
    have hRight : ENNReal.ofReal ((m.factorial : ℝ) / δ^m) * E *
        (∑' r : ℕ, (ENNReal.ofReal B * E)^r) < ⊤ :=
      ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE)
        (tsum_geometric_lt_top.mpr hSmall)
    by_contra! h
    have hPay : 0 < (t * Real.sqrt R)^f *
        R^(ordinaryJetOrder (selectedPlaneDirections ∘ β) + m) / R^2 / m.factorial := by positivity
    rw [top_le_iff.mp h, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hPay)] at hBound
    exact (lt_irrefl (⊤ : ℝ≥0∞)) (hBound.trans_lt hRight)
  have hWord (f m : ℕ) (hf : 0 < f) (he : Even f) (hm : m ≤ M)
      (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3) :=
    packet9RouteBReferenceSuccessor_of_summableShapes D g j U β col (.inl ⟨0,hf⟩)
      hκ (fun d => (hHistory i (g : ℂ) j M κ U hκ hκcap hz hInput β col
        (.inl ⟨0,hf⟩) hm d).2) (hShapes f m hm β col)
  let V : SelectedPlaneWords := fun f m β col =>
    if h : 0 < f ∧ Even f ∧ m ≤ M then (hWord f m h.1 h.2.1 h.2.2 β col).choose else 0
  refine ⟨V,?_,?_⟩
  · intro f m hf he hm β col
    rw [show V f m β col = (hWord f m hf he hm β col).choose from dite_eq_left ⟨hf,he,hm⟩]
    exact ⟨(hWord f m hf he hm β col).choose_spec.1,
      (hWord f m hf he hm β col).choose_spec.2.2⟩
  · intro m hm
    refine packet9RouteBReference_nextShellPreparedDegreeSum_le D g M m j B κ A δ t a U V
      hm hB.le hκ hA hδ ht ha hReserve hPrice hz' ?_
    intro f β col
    by_cases h : 0 < f ∧ Even f ∧ m ≤ M
    · rw [show V f m β col = (hWord f m h.1 h.2.1 h.2.2 β col).choose from dite_eq_left h]
      exact (hWord f m h.1 h.2.1 h.2.2 β col).choose_spec.2.1
    · rw [show V f m β col = 0 from dite_eq_right h]
      simp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
