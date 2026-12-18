-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedRecurrenceClosure

/-! # Proof obligations for the selected shared recurrence -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

section

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
  (P : VacuumPacketOneMember W support s b)

/-- The signed restored contact budgets at both evaluation periods. -/
@[expose] noncomputable def P267StoppedRunningContacts (κ ρ C d : ℝ)
    (V : Window → ℝ → ℕ → ℝ → ∀ y : SectorWord 0, VM y.1 0) : Prop :=
  ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
    ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
      ∀ j, 0 < j → j < jointStop w →
        let t := ENNReal.ofReal (C*|g|)
        (∀ k, 0 < k → k < j →
          P267RunningContactsBoundAt w g κ ρ w.L w.pos k (V w g k w.L) t) ∧
        ∀ᶠ S : ℝ in atTop, ∃ hS : 0 < S, ∀ k, 0 < k → k < j →
          P267RunningContactsBoundAt w g κ ρ S hS k (V w g k S) t

/-- The propagated physical and auxiliary rows and their common auxiliary price. -/
@[expose] noncomputable def P267StoppedRowsAndEnvelope (κ ρ C d : ℝ)
    (V : Window → ℝ → ℕ → ℝ → ∀ y : SectorWord 0, VM y.1 0) : Prop :=
  ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
    ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
      ∀ j, 0 < j → j < jointStop w →
        let t := ENNReal.ofReal (C*|g|)
        (∀ k, 0 < k → k < j →
          P267RunningContactsBoundAt w g κ ρ w.L w.pos k (V w g k w.L) t) →
        (∀ᶠ S : ℝ in atTop, ∃ hS : 0 < S, ∀ k, 0 < k → k < j →
          P267RunningContactsBoundAt w g κ ρ S hS k (V w g k S) t) →
        RowsAt w g κ ρ j w.L w.pos t t (V w g j w.L) ∧
        ∃ e : PlaneInputIndex → ℝ≥0∞, (∀ p, e p < ⊤) ∧
          (∑' p, envelopeActivity ρ 1 j e p) ≤ t ∧
          ∀ᶠ S : ℝ in atTop, ∃ hS : 0 < S,
            RowsAt w g κ ρ j S hS t t (V w g j S) ∧
            ∀ p, WordMassAt w κ j S hS (V w g j S) p ≤ e p

/-- The signed auxiliary retained-cut limits on the propagated rows. -/
@[expose] noncomputable def P267StoppedSignedCutLimits (d : ℝ)
    (V : Window → ℝ → ℕ → ℝ → ∀ y : SectorWord 0, VM y.1 0) : Prop :=
  ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
    ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
      let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
      ∀ j, 0 < j → j < jointStop w →
        let read (S : ℝ) (p : Σ r, FiniteWindowGroupedCutIndex r) :=
          if hS : 0 < S then
            finiteWindowGroupedKineticTerm ⟨w.D,S,hS,w.M⟩ (zAt w g j) j
              (finiteWindowOrdinaryAsPlaneWords (V w g j S)) p
          else 0
        ∃ v : (Σ r, FiniteWindowGroupedCutIndex r) → ℂ, ∀ p, Tendsto (fun S => read S p) atTop (𝓝 (v p))

/-- The fixed-period cutoff limit of each window ratio. -/
@[expose] noncomputable def P267RatioCutoffPassage (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ) : Prop :=
  ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d → ∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      Tendsto (fun M : ℕ => zAt ⟨packet7C3SelectedChart P i,L,hL,M⟩ g j) atTop (𝓝 (Z i g j L))

/-- The real-period limit of each cutoff-free ratio on the selected chart. -/
@[expose] noncomputable def P267RatioPeriodPassage (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ) : Prop :=
  ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d → ∀ j,
      Tendsto (Z i g j) atTop (𝓝 (nativeStepRatio (packet7C3SelectedChart P i) (g : ℂ) j))

/-- The tested signed occurrence limits on the same cutoff-free ratios. -/
@[expose] noncomputable def P267SelectedOccurrencePassage (d cap : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ) : Prop :=
  ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      P267OccurrenceRows (packet7C3SelectedChart P i) g cap (Z i g)

end

/-- Assemble the selected-member recurrence from the six named estimates.
The underlying assembly provides the seed order, auxiliary price and vacuum. -/
theorem p267SharedRecurrence_on_leaf_of_checklist
    {F : Family} {hF : Admissible F}
    (P₈ : Packet10SectorLawStoppedProducerInputsForP8On F hF) :
    ∃ κ₀ > 0, ∃ ρmin > 0, ∀ κ ρ C : ℝ, 0 < κ → κ ≤ κ₀ → ρmin ≤ ρ → 0 ≤ C →
    ∃ d₀ > 0, ∀ (d cap : ℝ), 0 < d → d ≤ d₀ → 0 < cap →
    ∀ (V : Window → ℝ → ℕ → ℝ → ∀ y : SectorWord 0, VM y.1 0)
    (Z : (P₈.weights.weights × DressedSourceParameter P₈.hRun.selection.s.val
      P₈.hRun.selection.b) → ℝ → ℕ → ℝ → ℂ),
    let P := P₈.hRun.selection.P
    ∀
    (hRunningContactBound : P267StoppedRunningContacts P κ ρ C d V)
    (hJointStopRows : P267StoppedRowsAndEnvelope P κ ρ C d V)
    (hSignedAuxiliaryContactLimit : P267StoppedSignedCutLimits P d V)
    (hRatioCutoff : P267RatioCutoffPassage P d Z)
    (hRatioPeriod : P267RatioPeriodPassage P d Z)
    (hSignedOccurrences : P267SelectedOccurrencePassage P d cap Z),
      P267SharedRecurrence P := by
  obtain ⟨κ₀, hκ₀, ρmin, hρmin, hAssemble⟩ :=
    p267SharedRecurrence_on_leaf_of_rowsAt_and_limits P₈
  refine ⟨κ₀, hκ₀, ρmin, hρmin, ?_⟩
  intro κ ρ C hκ hκ₀' hρ hC
  obtain ⟨d₀, hd₀, hDisc⟩ := hAssemble κ ρ C hκ hκ₀' hρ hC
  refine ⟨d₀, hd₀, ?_⟩
  intro d cap hd hd₀' hcap V Z P hContacts hRows hLimits hCutoff hPeriod hOccurrences
  exact hDisc d cap hd hd₀' hcap V Z hContacts hRows hLimits hCutoff hPeriod hOccurrences

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
