-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCap
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedRecurrenceChecklist
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticCancellation
import TiltedIsing.Impl.RG.ReferenceUVTorusHigherSourceAnalytic

/-! # Signed auxiliary cut limits on the positive-depth staged rows -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The signed auxiliary cuts converge on the fixed-window plane table
once the staged wordwise comparison and common envelope are available. -/
theorem selected_auxiliaryKineticCuts_tendsto_of_stagedAuxiliaryState
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g L : ℝ)
      (hL : 0 < L) (M j : ℕ) (κ ρ ρplus : ℝ), 0 < κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      let w : Window := ⟨D,L,hL,M⟩
      let z := zAt w g j
      let R := ((2 : ℝ)^j)⁻¹
      ‖z‖ < 1/4 →
      ∀ (t : ℝ≥0∞) (a : ℝ → ∀ y : SectorWord 0, VM y.1 0) (v : ∀ y : SectorWord 0, VM y.1 0),
      StagedOrdinaryAuxiliaryState w g κ ρ ρplus j t a v →
      (∀ q : SelectedScalarInputWord, (∫⁻ x, referencePlanar_steinerWeight κ (R • x)
        ∂(v ⟨q.1.val,q.2,Fin.elim0⟩).variation) < ⊤) →
      let read (B : ℝ) (p : Σ r, FiniteWindowGroupedCutIndex r) :=
        if hB : 0 < B then finiteWindowGroupedKineticTerm ⟨D,B,hB,M⟩ z j
          (finiteWindowOrdinaryAsPlaneWords (a B)) p else 0
      ∀ p, Tendsto (fun B => read B p) atTop (𝓝 (finiteWindowGroupedKineticPlaneRead D z j
        (finiteWindowOrdinaryAsPlaneWords v) p)) := by
  classical
  obtain ⟨κ₀,hκ₀,hCut⟩ := selected_auxiliaryKineticCuts_tendsto_canonicalPlaneContact_of_movingWords P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g L hL M j κ ρ ρplus hκ hκ₀' D w z R hz t a v hState hV read
  obtain ⟨_,_,_,E,hE,_,hBounds,hDiff⟩ := hState
  let index (q : SelectedScalarInputWord) : PlaneInputIndex := ⟨q.1.val,0,q.2,Fin.elim0⟩
  let good (B : ℝ) := ∃ hB : 0 < B, ∀ p,
    WordMassAt w κ j B hB (a B) p ≤ E p ∧ WordMassAt w κ j B hB v p ≤ E p
  have hGood : ∀ᶠ B : ℝ in atTop, good B := by
    filter_upwards [eventually_comap.mp hBounds, eventually_gt_atTop (0 : ℝ)] with B hB hpos
    exact ⟨hpos,hB ⟨B,hpos⟩ rfl⟩
  let U (B : ℝ) := finiteWindowOrdinaryAsPlaneWords (if good B then a B else 0)
  let V := finiteWindowOrdinaryAsPlaneWords v
  have hFin (B : ℝ) (q : SelectedScalarInputWord) : IsFiniteMeasure (U B q.1.val 0 q.2 Fin.elim0).variation := by
    by_cases hB : good B
    · obtain ⟨hpos,hPrice⟩ := (show good B from hB)
      let T := packet7InitialRadius D / 2 * B
      let : Nonempty (Fin q.1.val ⊕ Fin 0) := ⟨.inl ⟨0,q.1.property.2⟩⟩
      let : Fact (0 < R*T) := ⟨mul_pos (by unfold R; positivity)
        (mul_pos (packet7InitialRadius_half_pos D) hpos)⟩
      refine ⟨?_⟩
      simp only [U, ite_eq_left hB, finiteWindowOrdinaryAsPlaneWords]
      rw [← lintegral_one]
      refine (lintegral_mono (fun x => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ.le (R • x))).trans_lt ?_
      exact (hPrice (index q)).1.trans_lt (hE (index q))
    · simp only [U, ite_eq_right hB, finiteWindowOrdinaryAsPlaneWords, Pi.zero_apply, VectorMeasure.variation_zero]
      infer_instance
  have hUGood : ∀ᶠ B : {B : ℝ // 0 < B} in comap Subtype.val atTop, good B.val :=
    hGood.comap Subtype.val
  have H := hCut i g L hL M j κ hκ hκ₀' hz U V (E ∘ index) (fun q => hE (index q)) hFin hV
  intro p
  refine (H ?_ ?_ p).congr' ?_
  · filter_upwards [hBounds,hUGood] with B hB hG q
    simpa only [U, V, ite_eq_left hG, Function.comp_apply, WordMassAt,
      torusReceivingWordMass, index, w, D] using hB (index q)
  · intro q
    refine (hDiff (index q)).congr' ?_
    filter_upwards [hUGood] with B hB
    simp only [U, V, ite_eq_left hB, WordMassAt, torusReceivingWordMass,
      finiteWindowOrdinaryAsPlaneWords, index, Pi.sub_apply]
    rfl
  · filter_upwards [hGood] with B hB
    have hpos : 0 < B := hB.choose
    simp only [read, U, ite_eq_left hB, dite_eq_left hpos]
    rfl

/-- The staged fixed-window comparisons supply the signed-cut slot of the
 checklist on the same auxiliary tables. -/
theorem p267StoppedSignedCutLimits_of_stagedAuxiliaryState
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (κ ρ ρplus d : ℝ), 0 < κ → κ ≤ κ₀ →
    ∀ (V : Window → ℝ → ℕ → ℝ → ∀ y : SectorWord 0, VM y.1 0),
      (∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
          ∀ j, 0 < j → j < jointStop w →
            ‖zAt w g j‖ < 1/4 ∧
            ∃ (t : ℝ≥0∞) (v : ∀ y : SectorWord 0, VM y.1 0),
              StagedOrdinaryAuxiliaryState w g κ ρ ρplus j t (V w g j) v ∧
              (∀ q : SelectedScalarInputWord, (∫⁻ x,
                referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x)
                  ∂(v ⟨q.1.val,q.2,Fin.elim0⟩).variation) < ⊤)) →
      P267StoppedSignedCutLimits P d V := by
  obtain ⟨κ₀,hκ₀,hLimit⟩ := selected_auxiliaryKineticCuts_tendsto_of_stagedAuxiliaryState P
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ ρ ρplus d hκ hκ₀' V hState i g hg
  filter_upwards [hState i g hg] with L hL
  intro hpos
  filter_upwards [hL hpos] with M hM
  intro w j hj hstop read
  obtain ⟨hz,t,v,hAux,hV⟩ := hM j hj hstop
  exact ⟨_, hLimit i g L hpos M j κ ρ ρplus hκ hκ₀' hz t (V w g j) v hAux hV⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
