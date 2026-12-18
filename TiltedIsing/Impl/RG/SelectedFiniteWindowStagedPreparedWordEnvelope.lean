-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedStoppedProducer
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneWordEnvelope
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneSizeStep

/-! # A physical-period and cutoff independent price on the actual plane tables -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The actual signed grouped tables through the joint stop are
determined by the compensated seed and the window's ratios. Spatial
and degree reserves can therefore be changed on the same tables. -/
theorem StagedOrdinaryGroupedPlaneBudget.plane_eq_of_compensatedSeed
    {w : Window} {g κ₁ κ₂ ρ₁ ρ₂ A₁ A₂ K₁ K₂ : ℝ}
    {v₁ v₂ : ℕ → ∀ p : SectorWord 0, VM p.1 0}
    (hSeed₁ : FiniteWindowCompensatedPlaneSeedFibres w g (v₁ 0))
    (hSeed₂ : FiniteWindowCompensatedPlaneSeedFibres w g (v₂ 0))
    (h₁ : StagedOrdinaryGroupedPlaneBudget w g κ₁ ρ₁ A₁ K₁ v₁)
    (h₂ : StagedOrdinaryGroupedPlaneBudget w g κ₂ ρ₂ A₂ K₂ v₂) :
    ∀ j < jointStop w, v₁ j = v₂ j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hStep₁⟩ := h₁
  obtain ⟨_,_,_,_,_,_,_,_,_,hStep₂⟩ := h₂
  intro j
  induction j with
  | zero =>
    intro _
    funext q
    ext E hE
    exact (hSeed₁ q E hE).unique (hSeed₂ q E hE)
  | succ j ih =>
    intro hj
    have he := ih ((Nat.lt_succ_self _).trans hj)
    have hStep := (hStep₂ j hj).2.2.1
    rw [← he] at hStep
    exact StagedOrdinaryGroupedPlaneStep.unique (hStep₁ j hj).2.2.1 hStep

/-- Choose the spatial exponent before the field-degree weight for the
compensated ordinary envelope. -/
theorem selectedStagedStoppedPreparedWordEnvelope_of_flatBeta_withFixedSpatialExponent
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (Cflat rFlat : ℝ) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j) :
    ∃ κ' > 0, ∀ ρ : ℝ, 0 < ρ →
    ∃ ρ' A K d : ℝ, 0 < A ∧ 0 ≤ K ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), 0 < |g| → |g| < d →
        ∃ E : ℕ → PlaneInputIndex → ℝ≥0∞, (∀ j p, E j p < ⊤) ∧
          (∀ j, (∑' p, envelopeActivity ρ 1 j (E j) p) ≤ 2*ENNReal.ofReal (A*|g|)) ∧
          ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
            let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
            ∃ v : ℕ → ∀ p : SectorWord 0, VM p.1 0,
              FiniteWindowCompensatedPlaneSeedFibres w g (v 0) ∧
              StagedOrdinaryGroupedPlaneBudget w g κ' ρ' A K v ∧
              ∀ j < jointStop w, ∀ p, ordinaryPlaneWordMass κ' j (v j) p ≤ E j p := by
  classical
  obtain ⟨κ',hκ',H⟩ := selectedStagedStoppedProducer_of_flatBeta P D₀ Cflat rFlat hCflat hrFlat hFlat
  refine ⟨κ',hκ',?_⟩
  intro ρ hρ
  obtain ⟨κ,ρ',ρplus,A,K,C,d,hκ,hκcap,hκlt,hρ',hDegree,hReserve,hA,hK,hC,hd,H⟩ :=
    H 1 (2*(Fintype.card SelectedPlaneLeg : ℝ)*ρ) one_pos
  refine ⟨ρ',A,K,d,hA,hK,hd,?_⟩
  intro i g hg hg'
  let cap := ENNReal.ofReal (A*|g|)
  choose E hFinite hAct hBound using fun j : ℕ =>
    ordinaryPlaneWordMass_commonEnvelope_of_degreeReserve ρ hρ j cap ENNReal.ofReal_lt_top
  refine ⟨E,hFinite,hAct,?_⟩
  filter_upwards [H i g hg hg'] with L hL
  intro hpos
  filter_upwards [hL hpos] with N hN
  intro w
  obtain ⟨v,u,hSeed,hP,hAux⟩ := hN
  exact ⟨v,hSeed,hP,fun j hj => hBound j κ' ρ' (v j) hDegree ((hP.1 j hj).2)⟩

/-- One cutoff-independent and period-independent word price is
available on the actual grouped plane tables. The summed activity at
the working degree pays the kinetic cut series uniformly in depth. -/
theorem selectedStagedStoppedPreparedWordEnvelope_of_flatBeta
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (ρ Cflat rFlat : ℝ) (hρ : 0 < ρ) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j) :
    ∃ κ' ρ' A K d : ℝ, 0 < κ' ∧ 0 < A ∧ 0 ≤ K ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), 0 < |g| → |g| < d →
        ∃ E : ℕ → PlaneInputIndex → ℝ≥0∞, (∀ j p, E j p < ⊤) ∧
          (∀ j, (∑' p, envelopeActivity ρ 1 j (E j) p) ≤ 2*ENNReal.ofReal (A*|g|)) ∧
          ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
            let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
            ∃ v : ℕ → ∀ p : SectorWord 0, VM p.1 0,
              FiniteWindowCompensatedPlaneSeedFibres w g (v 0) ∧
              StagedOrdinaryGroupedPlaneBudget w g κ' ρ' A K v ∧
              ∀ j < jointStop w, ∀ p, ordinaryPlaneWordMass κ' j (v j) p ≤ E j p := by
  obtain ⟨κ',hκ',H⟩ := selectedStagedStoppedPreparedWordEnvelope_of_flatBeta_withFixedSpatialExponent
    P D₀ Cflat rFlat hCflat hrFlat hFlat
  obtain ⟨ρ',A,K,d,hA,hK,hd,h⟩ := H ρ hρ
  exact ⟨κ',ρ',A,K,d,hκ',hA,hK,hd,h⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
