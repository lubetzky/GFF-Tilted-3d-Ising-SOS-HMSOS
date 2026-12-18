-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedAuxiliaryCutLimits
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput

/-! # Wordwise variation and signed cuts on the stopped auxiliary tables -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The wordwise variation limit at the evaluation period, with the
physical window and its incoming ratio held fixed. -/
theorem StagedOrdinaryAuxiliaryState.wordMass_tendsto
    {w : Window} {g κ ρ ρplus : ℝ} {j : ℕ} {t : ℝ≥0∞}
    {a : ℝ → ∀ q : SectorWord 0, VM q.1 0} {v : ∀ q : SectorWord 0, VM q.1 0}
    (h : StagedOrdinaryAuxiliaryState w g κ ρ ρplus j t a v)
    (p : PlaneInputIndex) :
    Tendsto (fun B : {B : ℝ // 0 < B} => WordMassAt w κ j B.val B.property (a B.val-v) p)
      (comap Subtype.val atTop) (𝓝 0) := by
  obtain ⟨_,_,_,_,_,_,_,hDiff⟩ := h
  exact hDiff p

/-- The stopped auxiliary states supply the signed cuts when their plane
tables carry the stopped ordinary mass bound. -/
theorem p267StoppedSignedCutLimits_of_stagedState_and_planeBudget
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (κ ρ ρplus d A : ℝ), 0 < κ → κ ≤ κ₀ → 0 < ρ →
    ∀ (V : Window → ℝ → ℕ → ℝ → ∀ y : SectorWord 0, VM y.1 0),
      (∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
          ∃ (t : ℝ≥0∞) (v : ℕ → ∀ y : SectorWord 0, VM y.1 0),
            StagedOrdinaryPlaneBudget w g κ ρ A v ∧
            ∀ j, 0 < j → j < jointStop w →
              ‖zAt w g j‖ < 1/4 ∧ StagedOrdinaryAuxiliaryState w g κ ρ ρplus j t (V w g j) (v j)) →
      P267StoppedSignedCutLimits P d V := by
  obtain ⟨κ₀,hκ₀,H⟩ := p267StoppedSignedCutLimits_of_stagedAuxiliaryState P
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ ρ ρplus d A hκ hκ₀' hρ V hTables
  apply H κ ρ ρplus d hκ hκ₀' V
  intro i g hg
  filter_upwards [hTables i g hg] with L hL
  intro hpos
  filter_upwards [hL hpos] with M hM
  intro w j hj hstop
  obtain ⟨t,v,hBudget,hAux⟩ := hM
  obtain ⟨hz,hState⟩ := hAux j hj hstop
  have hMass := (hBudget j hstop).2
  obtain ⟨hFinite,_⟩ := ordinaryPlaneWordMass_activity_le κ ρ hρ j (v j)
    (ENNReal.ofReal (A*|g|)) ENNReal.ofReal_lt_top hMass
  refine ⟨hz,t,v j,hState,fun q => ?_⟩
  exact hFinite ⟨q.1.val,0,q.2,Fin.elim0⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
