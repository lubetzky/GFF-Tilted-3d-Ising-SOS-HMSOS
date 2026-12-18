-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstChosenCoefficient
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusWitness

/-! # Exact envelope fields of the lift-first torus reader -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal Topology
noncomputable section

/-- The torus reader and its envelopes use the same containing matching. -/
def interfaceRgTorusExtendableEnvelopeLiftFirst {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ)) (thin : Bool) (t β : ℝ)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (T : RGTorusShape) (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
    (P : RGTorusPattern T) : ℝ≥0∞ :=
  let Q := hmsosRgPattern T n a b hΛ P.val
  if h : ∃ M : HoneycombTorusMatching (diagonalLattice n a b), Q ⊆ canonicalMatchingTiles M then
    auxiliaryLiftFirstMatchingEnvelope U hn h.choose thin t β L hL R hR Q h.choose_spec
  else 0

-- Statement (Definition 4.3 [`def:rg-admissible`]; the proof of Proposition 4.15 [`prop:interface-perturbed-positive-completion`]).
-- Every torus readout has nonnegative exact envelopes with the stated
-- rates, and their sum bounds the modulus of the signed readout.
theorem interfaceRgTorusExtendableEnvelopeLiftFirst_real_bounds {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
        (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
        (T : RGTorusShape) (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
        (P : RGTorusPattern T),
        let q₁ := (interfaceRgTorusExtendableEnvelopeLiftFirst U hn true β β L hL R hR T hΛ P).toReal
        let q₂ := (interfaceRgTorusExtendableEnvelopeLiftFirst U hn false β β L hL R hR T hΛ P).toReal
        0 ≤ q₁ ∧ 0 ≤ q₂ ∧
        |interfaceRgTorusExtendableCoefficientLiftFirst U hn β β L hL R hR T hΛ P| ≤ q₁ + q₂ ∧
        q₁ ≤ Real.exp (-(β ^ (2 / 5 : ℝ) / 16) * (P.val.card : ℝ)) ∧
        q₂ ≤ Real.exp (η β * (P.val.card : ℝ)) := by
  obtain ⟨η, hη, hb⟩ := auxiliaryLiftFirstMatchingEnvelope_rates U
  refine ⟨η, hη, ?_⟩
  filter_upwards [hb] with β hb
  intro n a b hn L hL R hR T hΛ P
  dsimp only
  unfold interfaceRgTorusExtendableCoefficientLiftFirst interfaceRgTorusExtendableEnvelopeLiftFirst
  dsimp only
  let Q := hmsosRgPattern T n a b hΛ P.val
  by_cases h : ∃ M : HoneycombTorusMatching (diagonalLattice n a b), hmsosRgPattern T n a b hΛ P.val ⊆ canonicalMatchingTiles M
  · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]
    let q (thin : Bool) := auxiliaryLiftFirstMatchingEnvelope U hn h.choose thin β β L hL R hR Q h.choose_spec
    obtain ⟨h₁, h₂⟩ := hb hn h.choose L hL R hR Q h.choose_spec
    have ht₁ : q true ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₁
    have ht₂ : q false ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₂
    have hc : Q.card = P.val.card := hmsosRgPattern_card T n a b hΛ P.val
    refine ⟨ENNReal.toReal_nonneg, ENNReal.toReal_nonneg, ?_, ?_, ?_⟩
    · have hdom := auxiliaryLiftFirstMatchingEnvelope_dominates U hn h.choose β β L hL R hR Q h.choose_spec
      have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ht₁, ht₂⟩) hdom
      simpa only [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_add ht₁ ht₂] using hr
    · rw [← hc]
      simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁
    · rw [← hc]
      simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h₂
  · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h]
    simp only [ENNReal.toReal_zero, abs_zero, zero_add, le_refl, true_and]
    exact ⟨(Real.exp_pos _).le, (Real.exp_pos _).le⟩

-- Statement (§4 [`sec:model-grassmann`]).
-- Every nonzero fat readout is supported by an actual periodic witness.
theorem interfaceRgTorusExtendableFatEnvelopeLiftFirst_mem_interfaceSixClassFamily {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∀ᶠ β : ℝ in atTop, ∀ {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
      (hL : 2 ≤ ⌈β ^ (1 / 10 : ℝ)⌉₊) (hR : 2 ≤ historyRadius β)
      (T : RGTorusShape) (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
      (P : RGTorusPattern T) (t : ℝ),
      interfaceRgTorusExtendableEnvelopeLiftFirst U hn false t β _ hL _ hR T hΛ P ≠ 0 →
      periodicTilePattern n a b (hmsosRgPattern T n a b hΛ P.val) ∈
        interfaceSixClassFamily U β n a b := by
  filter_upwards [auxiliaryLiftFirstMatchingFatEnvelope_mem_interfaceSixClassFamily U] with β hw
  intro n a b hn hL hR T hΛ P t hf
  let Q := hmsosRgPattern T n a b hΛ P.val
  unfold interfaceRgTorusExtendableEnvelopeLiftFirst at hf
  dsimp only at hf
  by_cases h : ∃ M : HoneycombTorusMatching (diagonalLattice n a b), Q ⊆ canonicalMatchingTiles M
  · rw [dite_eq_left h] at hf
    exact hw hn h.choose hL hR Q h.choose_spec t hf
  · exact (hf (dite_eq_right h)).elim

end
end TiltedIsing.Impl.RG
