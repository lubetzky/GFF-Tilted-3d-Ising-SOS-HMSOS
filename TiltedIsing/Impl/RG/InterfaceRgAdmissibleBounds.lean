-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleCoefficient
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasEnvelopeBounds

/-! # Numerical bounds for the corrected interface torus envelopes -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical ENNReal
noncomputable section

/-- The thin bound transfers from reference faces to torus patterns. -/
theorem interfaceRgTorusThinEnvelope_bound {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (T : RGTorusShape)
      (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (P : RGTorusPattern T),
      interfaceRgTorusThinEnvelope U hn M β β T hL P ≤
        ENNReal.ofReal (Real.exp (-(β ^ (2 / 5 : ℝ) / 16) * (rgTorusPatternSize P : ℝ))) := by
  obtain ⟨β₀, h⟩ := interfaceGasThinEnvelope_source_bound U
  refine ⟨β₀, fun β hβ n Θ₁ Θ₂ hn M T hL P => ?_⟩
  unfold interfaceRgTorusThinEnvelope
  split_ifs with hp
  · have hb := h β hβ hn M (interfaceRgPatternFaces M (hmsosRgPattern T n Θ₁ Θ₂ hL P.1))
    rw [interfaceRgPatternFaces_card M _ hp, hmsosRgPattern_card] at hb
    exact hb
  · exact bot_le

/-- The fat bound transfers from reference faces to torus patterns. -/
theorem interfaceRgTorusFatEnvelope_bound {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ Cb t₀ : ℝ, 0 < Cb ∧ ∀ β : ℝ, t₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (T : RGTorusShape)
      (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (P : RGTorusPattern T),
      interfaceRgTorusFatEnvelope U hn M β β T hL P ≤
        ENNReal.ofReal (Real.exp ((5 * (U.normC * Real.exp (-U.normc * β)) +
          interfacePositiveBudgetRate Cb (β - U.normC * Real.exp (-U.normc * β))) *
          (rgTorusPatternSize P : ℝ))) := by
  obtain ⟨Cb, t₀, hCb, h⟩ := interfaceGasFatEnvelope_source_bound U
  refine ⟨Cb, t₀, hCb, fun β hβ n Θ₁ Θ₂ hn M T hL P => ?_⟩
  unfold interfaceRgTorusFatEnvelope
  split_ifs with hp
  · have hb := h β hβ hn M (interfaceRgPatternFaces M (hmsosRgPattern T n Θ₁ Θ₂ hL P.1))
    rw [interfaceRgPatternFaces_card M _ hp, hmsosRgPattern_card] at hb
    exact hb
  · exact bot_le

/-- Finite real envelopes retain coefficient domination and both numerical bounds. -/
theorem interfaceRgTorusRealEnvelopes_bound {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ Cb β₀ : ℝ, 0 < Cb ∧ ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+}
      (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
      (T : RGTorusShape) (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
      (P : RGTorusPattern T),
      let a := interfaceRgTorusThinEnvelope U hn M β β T hL P
      let b := interfaceRgTorusFatEnvelope U hn M β β T hL P
      |interfaceRgTorusCoefficient U hn M β β T hL P| ≤ a.toReal + b.toReal ∧
      a.toReal ≤ Real.exp (-(β ^ (2 / 5 : ℝ) / 16) * (rgTorusPatternSize P : ℝ)) ∧
      b.toReal ≤ Real.exp ((5 * (U.normC * Real.exp (-U.normc * β)) +
        interfacePositiveBudgetRate Cb (β - U.normC * Real.exp (-U.normc * β))) *
        (rgTorusPatternSize P : ℝ)) := by
  obtain ⟨t₁, h₁⟩ := interfaceRgTorusThinEnvelope_bound U
  obtain ⟨Cb, t₂, hCb, h₂⟩ := interfaceRgTorusFatEnvelope_bound U
  refine ⟨Cb, max t₁ t₂, hCb, fun β hβ n Θ₁ Θ₂ hn M T hL P => ?_⟩
  have ha := h₁ β (le_trans (le_max_left _ _) hβ) hn M T hL P
  have hb := h₂ β (le_trans (le_max_right _ _) hβ) hn M T hL P
  have haf : interfaceRgTorusThinEnvelope U hn M β β T hL P ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha
  have hbf : interfaceRgTorusFatEnvelope U hn M β β T hL P ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  have hc := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨haf, hbf⟩)
    (interfaceRgTorusCoefficient_le_envelopes U hn M β β T hL P)
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_add haf hbf] at hc
  refine ⟨hc, ?_, ?_⟩
  · simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top ha
  · simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hb

/-- Nonzero sector-restricted fat envelopes lie in the interface six-class family. -/
theorem interfaceRgTorusFatEnvelope_support {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
      (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
      historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
      2 < flatTorusSystole n Θ₁ Θ₂ → ∀ t : ℝ, ∀ (T : RGTorusShape)
      (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) (P : RGTorusPattern T),
      interfaceRgTorusFatEnvelope U hn M β t T hL P ≠ 0 →
      periodicTilePattern n Θ₁ Θ₂ (hmsosRgPattern T n Θ₁ Θ₂ hL P.1) ∈
        interfaceSixClassFamily U β n Θ₁ Θ₂ := by
  obtain ⟨β₀, h⟩ := interfaceGasFatEnvelope_support U
  refine ⟨β₀, fun β hβ n Θ₁ Θ₂ hn M hs hs2 t T hL P hne => ?_⟩
  unfold interfaceRgTorusFatEnvelope at hne
  split_ifs at hne with hp
  · have hmem := h β hβ hn M hs hs2 t _ hne
    rwa [faceSetTiles_interfaceRgPatternFaces M _ hp] at hmem
  · exact (hne rfl).elim

end
end TiltedIsing.Impl.RG
