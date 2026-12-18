-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryPreparedPrefix
public import TiltedIsing.Impl.RG.SelectedTorusReceivingGroupedMass

/-! # Ordinary receiving rows at a varying period of one finite-window run -/

public section

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- Ordinary prepared rows at period `S`. The window fixes the seed lift and all
ratios. The period sets the mass, the receiving mask and the transfer word. -/
@[expose] noncomputable def RowsAt
    (w : Window) (g κ ρ : ℝ) (j : ℕ) (S : ℝ) (hS : 0 < S)
    (B A : ℝ≥0∞) (v : ∀ y : SectorWord 0, VM y.1 0) : Prop := by
  classical
  exact
    let c := packet7InitialRadius w.D
    let T := c/2*S
    let R := ((2 : ℝ)^j)⁻¹
    let d (y : SectorWord 0) := selectedPlaneDirections ∘ y.2.1
    let mass := nativeJetFamilyMassAt (fun y : SectorWord 0 => y.1) T κ ρ R R d
    let irr (y : SectorWord 0) := 3 ≤ y.1/2 + ordinaryJetOrder (d y)
    let Q := nativeReceivingLowModeProjection c S j
    let X := gmt20NativeShellInput (packet7C3Parameters w.D) c S (zAt w g j)
      (ordinary w g j S)
    let b := basis (irDim c S)
    mass v ≤ B+A ∧
    mass (fun y => if irr y then v y else 0) ≤ B ∧
    mass (fun y => if irr y then 0 else v y) ≤ A ∧
    (∀ y, ¬ irr y → v y = VectorMeasure.dirac 0 (v y Set.univ)) ∧
    ∀ u, HasSum (fun p : SelectedScalarInputWord => b.coord u (Q (finiteWindowTransferWord
      ⟨w.D,S,hS,w.M⟩ (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
      Fin.elim0 (v ⟨p.1.val,p.2,Fin.elim0⟩)))) (b.coord u (Q X))

/-- At the physical period, the two row predicates agree wherever the
zero-amplitude pilot and the ordinary history agree. -/
theorem rowsAt_physical_iff_of_pilot
    (w : Window) (g κ ρ : ℝ) (j : ℕ) (B A : ℝ≥0∞)
    (v : ∀ y : SectorWord 0, VM y.1 0)
    (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (h : logNormalized (packet9PilotAmplitudeHistory w g J 0 j) = ordinary w g j w.L) :
    RowsAt w g κ ρ j w.L w.pos B A v ↔
      FiniteWindowOrdinaryPreparedRows w g J κ ρ j B A v := by
  unfold RowsAt FiniteWindowOrdinaryPreparedRows
  dsimp only
  rw [h]

/-- The weighted variation of an ordinary word at the receiving period.
The ordinary table is extended by zero in the positive source degrees. -/
@[expose] noncomputable def WordMassAt (w : Window) (κ : ℝ) (j : ℕ)
    (S : ℝ) (hS : 0 < S) (v : ∀ y : SectorWord 0, VM y.1 0) :
    PlaneInputIndex → ℝ≥0∞ :=
  let T := packet7InitialRadius w.D/2*S
  letI : Fact (0 < ((2 : ℝ)^j)⁻¹*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
    (mul_pos (packet7InitialRadius_half_pos w.D) hS)⟩
  torusReceivingWordMass T κ j (finiteWindowOrdinaryAsPlaneWords v)

/-- The joint-stop ordinary activity bound on the selected member. At each
physical window the auxiliary word envelope is chosen before the period
tends to infinity. Both row bounds use the same constant. -/
@[expose] noncomputable def FiniteWindowJointStopOrdinaryRows
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) : Prop :=
  ∃ κ₀ > 0, ∀ κ ∈ Ioc 0 κ₀, ∀ ρmin > 0,
    ∃ ρ ≥ ρmin, ∃ C > 0, ∃ d > 0,
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
        ∀ j, 0 < j → j < jointStop w →
          let t := ENNReal.ofReal (C*|g|)
          (∃ v, RowsAt w g κ ρ j L hL t t v) ∧
          ∃ E : PlaneInputIndex → ℝ≥0∞, (∀ p, E p < ⊤) ∧
            (∑' p, envelopeActivity ρ 1 j E p) ≤ t ∧
            ∀ᶠ B : ℝ in atTop, ∃ hB : 0 < B, ∃ v,
              RowsAt w g κ ρ j B hB t t v ∧ ∀ p, WordMassAt w κ j B hB v p ≤ E p

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
