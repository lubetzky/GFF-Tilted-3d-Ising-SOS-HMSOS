-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleChoice
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleBounds

/-! # Bounds for the chosen reference coefficients -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical ENNReal
noncomputable section

/-- The thin envelope associated with the same chosen reference as the coefficient. -/
def interfaceRgChosenThinEnvelope {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (β t : ℝ) (T : RGTorusShape)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (P : RGTorusPattern T) : ℝ≥0∞ :=
  if h : InterfaceRgPatternRepresented T hL P then
    interfaceRgTorusThinEnvelope U hn (Classical.choose h) β t T hL P
  else 0

/-- The fat envelope associated with the same chosen reference as the coefficient. -/
def interfaceRgChosenFatEnvelope {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (β t : ℝ) (T : RGTorusShape)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (P : RGTorusPattern T) : ℝ≥0∞ :=
  if h : InterfaceRgPatternRepresented T hL P then
    interfaceRgTorusFatEnvelope U hn (Classical.choose h) β t T hL P
  else 0

/-- The selected coefficient is dominated by its selected absolute envelopes. -/
theorem interfaceRgChosenCoefficient_le_envelopes {C₀ : ℕ}
    (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (β t : ℝ) (T : RGTorusShape)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (P : RGTorusPattern T) :
    ENNReal.ofReal |interfaceRgChosenCoefficient U hn β t T hL P| ≤
      interfaceRgChosenThinEnvelope U hn β t T hL P +
        interfaceRgChosenFatEnvelope U hn β t T hL P := by
  unfold interfaceRgChosenCoefficient interfaceRgChosenThinEnvelope interfaceRgChosenFatEnvelope
  split_ifs with h
  · exact interfaceRgTorusCoefficient_le_envelopes U hn (Classical.choose h) β t T hL P
  · simp

/-- The selected envelopes inherit the uniform numerical bounds, independently of
reference agreement. -/
theorem interfaceRgChosenEnvelopes_bound {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ Cb β₀ : ℝ, 0 < Cb ∧ ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+}
      (hn : 3 ≤ (n : ℕ)) (T : RGTorusShape)
      (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (P : RGTorusPattern T),
      interfaceRgChosenThinEnvelope U hn β β T hL P ≤
        ENNReal.ofReal (Real.exp (-(β ^ (2 / 5 : ℝ) / 16) * (rgTorusPatternSize P : ℝ))) ∧
      interfaceRgChosenFatEnvelope U hn β β T hL P ≤
        ENNReal.ofReal (Real.exp ((5 * (U.normC * Real.exp (-U.normc * β)) +
          interfacePositiveBudgetRate Cb (β - U.normC * Real.exp (-U.normc * β))) *
          (rgTorusPatternSize P : ℝ))) := by
  obtain ⟨t₁, h₁⟩ := interfaceRgTorusThinEnvelope_bound U
  obtain ⟨Cb, t₂, hCb, h₂⟩ := interfaceRgTorusFatEnvelope_bound U
  refine ⟨Cb, max t₁ t₂, hCb, fun β hβ n Θ₁ Θ₂ hn T hL P => ?_⟩
  unfold interfaceRgChosenThinEnvelope interfaceRgChosenFatEnvelope
  split_ifs with h
  · exact ⟨h₁ β (le_trans (le_max_left _ _) hβ) hn (Classical.choose h) T hL P,
      h₂ β (le_trans (le_max_right _ _) hβ) hn (Classical.choose h) T hL P⟩
  · exact ⟨bot_le, bot_le⟩

/-- At sufficiently large temperature the selected envelopes are finite and their
real values dominate the coefficient and obey the numerical bounds. -/
theorem interfaceRgChosenRealEnvelopes_bound {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ Cb β₀ : ℝ, 0 < Cb ∧ ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+}
      (hn : 3 ≤ (n : ℕ)) (T : RGTorusShape)
      (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (P : RGTorusPattern T),
      let a := interfaceRgChosenThinEnvelope U hn β β T hL P
      let b := interfaceRgChosenFatEnvelope U hn β β T hL P
      |interfaceRgChosenCoefficient U hn β β T hL P| ≤ a.toReal + b.toReal ∧
      a.toReal ≤ Real.exp (-(β ^ (2 / 5 : ℝ) / 16) * (rgTorusPatternSize P : ℝ)) ∧
      b.toReal ≤ Real.exp ((5 * (U.normC * Real.exp (-U.normc * β)) +
        interfacePositiveBudgetRate Cb (β - U.normC * Real.exp (-U.normc * β))) *
        (rgTorusPatternSize P : ℝ)) := by
  obtain ⟨Cb, β₀, hCb, h⟩ := interfaceRgChosenEnvelopes_bound U
  refine ⟨Cb, β₀, hCb, fun β hβ n Θ₁ Θ₂ hn T hL P => ?_⟩
  obtain ⟨ha, hb⟩ := h β hβ hn T hL P
  have haf : interfaceRgChosenThinEnvelope U hn β β T hL P ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha
  have hbf : interfaceRgChosenFatEnvelope U hn β β T hL P ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  have hc := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨haf, hbf⟩)
    (interfaceRgChosenCoefficient_le_envelopes U hn β β T hL P)
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_add haf hbf] at hc
  refine ⟨hc, ?_, ?_⟩
  · simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top ha
  · simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hb

/-- The selected fat envelope retains the six-class support containment. -/
theorem interfaceRgChosenFatEnvelope_support {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)),
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
      2 < flatTorusSystole n Θ₁ Θ₂ → ∀ t : ℝ, ∀ (T : RGTorusShape)
      (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (P : RGTorusPattern T),
      interfaceRgChosenFatEnvelope U hn β t T hL P ≠ 0 →
      periodicTilePattern n Θ₁ Θ₂ (hmsosRgPattern T n Θ₁ Θ₂ hL P.1) ∈
        interfaceSixClassFamily U β n Θ₁ Θ₂ := by
  obtain ⟨β₀, h⟩ := interfaceRgTorusFatEnvelope_support U
  refine ⟨β₀, fun β hβ n Θ₁ Θ₂ hn hs hs2 t T hL P hne => ?_⟩
  unfold interfaceRgChosenFatEnvelope at hne
  split_ifs at hne with hp
  · exact h β hβ hn (Classical.choose hp) hs hs2 t T hL P hne
  · exact (hne rfl).elim

end
end TiltedIsing.Impl.RG
