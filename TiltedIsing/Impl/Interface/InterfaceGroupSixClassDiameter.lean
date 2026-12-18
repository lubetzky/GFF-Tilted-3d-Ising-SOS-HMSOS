-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceInputWitnessFamily
public import TiltedIsing.Impl.Sos.ConditionalLocalityWitnessDiameter
public import TiltedIsing.Impl.Sos.ConditionalLocalityWitnessBudget

/-! # Area--diameter bound and the reference event for members of `𝒲_n^U`

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] ("In either event, the union `U` of group patterns and incident mark footprints contains some `x ∈ A` and has diameter at least `r/2`" and "If `Q < β^{-1/10}m`, the three-class estimate following `eq:sos-two-copy-budget` with `k = C₁M` gives `ℬ_x^U(cRr)`") and Proposition 3.10 [`prop:periodic-witness`] (the net and boundary-layer estimate).
This is the exact analogue of the `sosLocality_witnessDiameter` and
`sosLocality_referenceEvent_of_witnessDiameter` for the family `interfaceSixClassFamily U` (fixed constant
`interfaceWitnessConstantOf U`, any fixed constant works since only `K · (d_β + L/B) · R² → 0` is used).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Filter Topology TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Every member of `𝒲_n^U` has size linear in `R` times its covered diameter (the proof of Proposition 3.10 [`prop:periodic-witness`] with
the fixed constant of `𝒲_n^U`); the period threshold follows `β`; noncontractible members are included. -/
theorem interfaceSixClassFamily_witnessDiameter {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
      ∀ W ∈ interfaceSixClassFamily U β n Θ₁ Θ₂,
      historyRadius β * periodicCoveredDiameter n Θ₁ Θ₂
        (TorusPatterns.lozengePatternSupport W) ≤ 256000 * W.card := by
  have hR : Tendsto historyRadius atTop atTop := witnessPowerScale_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hR.eventually (eventually_ge_atTop 2),
    (sosLocality_remainder_radius_sq_tendsto (interfaceWitnessConstantOf U)).eventually
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))] with β hβ hR hδR
  refine ⟨⌈3 * historyRadius β⌉₊, ?_⟩
  intro n Θ₁ Θ₂ hn W hW
  obtain ⟨hB, root, p, hp⟩ := hW
  have hcard : 0 < W.card := by
    have hh := interfaceHistoryBudget_pos hβ
    have hc : (0 : ℝ) < W.card := hh.trans_le hB
    exact_mod_cast hc
  have hsys : historyRadius β ≤ flatTorusSystole n Θ₁ Θ₂ := by
    have hceil : 3 * historyRadius β ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn)
    linarith [flatTorusSystole_ge_third n Θ₁ Θ₂]
  have hδ : 0 ≤ interfaceWitnessConstantOf U *
      (historyThinThreshold β + historyLength β / interfaceHistoryBudget β) := by
    apply mul_nonneg (interfaceWitnessConstantOf_nonneg U)
    exact add_nonneg (Real.rpow_nonneg hβ.le _) (by
      unfold historyLength interfaceHistoryBudget historyBudget; positivity)
  have hratio : historyLength β / interfaceHistoryBudget β ≤ historyLength β / historyBudget β :=
    div_le_div_of_nonneg_left (by unfold historyLength; positivity) (historyBudget_pos hβ)
      (historyBudget_le_interfaceHistoryBudget β)
  have hδR' : interfaceWitnessConstantOf U *
      (historyThinThreshold β + historyLength β / interfaceHistoryBudget β) *
        historyRadius β ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right hratio (historyThinThreshold β))
      (interfaceWitnessConstantOf_nonneg U)) (sq_nonneg _)).trans hδR.le
  have hh := (show PeriodicSixUnionPresentation n Θ₁ Θ₂ (historyRadius β)
    (interfaceWitnessConstantOf U *
      (historyThinThreshold β + historyLength β / interfaceHistoryBudget β))
    (interfaceWitnessConstantOf U * historyRadius β ^ 2 / historyLength β)
    (⟨W.card, hcard⟩ : ℕ+) root from p).covered_diameter_bound hR hsys hδ hδR'
  simpa only [hp, PNat.mk_coe] using hh

/-- A member of `𝒲_n^U` through `x`, contained in `M`, whose covered diameter is at least `r/2`, forces the
literal reference event at size `⌈R r / 512000⌉` (the scale `cRr` of the source). -/
theorem interfaceSixClassFamily_referenceEvent {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
      ∀ (W : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
        (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
        (M : Set (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) (r : ℝ),
        W ∈ interfaceSixClassFamily U β n Θ₁ Θ₂ → (∃ e ∈ W, x ∈ e) → (W : Set _) ⊆ M →
        r / 2 ≤ periodicCoveredDiameter n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport W) →
        ∃ W' ∈ interfaceSixClassFamily U β n Θ₁ Θ₂, (∃ e ∈ W', x ∈ e) ∧
          ⌈historyRadius β * r / 512000⌉₊ ≤ W'.card ∧ (W' : Set _) ⊆ M := by
  filter_upwards [interfaceSixClassFamily_witnessDiameter U] with β hβ
  obtain ⟨N, hN⟩ := hβ
  refine ⟨N, ?_⟩
  intro n Θ₁ Θ₂ hn W x M r hW hx hM hr
  refine ⟨W, hW, hx, Nat.ceil_le.mpr ?_, hM⟩
  have hh := hN n Θ₁ Θ₂ hn W hW
  have hR : 0 ≤ historyRadius β := by unfold historyRadius; positivity
  have hm := mul_le_mul_of_nonneg_left hr hR
  linarith

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `interfaceSixClassFamily_witnessDiameter`, `interfaceSixClassFamily_referenceEvent`

Source: §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] ("`m ≥ cR diam U ≥ cRr`, so `ℬ_x^U(cRr)` holds") and `prop:periodic-witness`
(the proof of Proposition 3.10 [`prop:periodic-witness`], net and boundary-layer estimate). Lean: `∀ᶠ β, ∃ N, ∀ n Θ₁ Θ₂, N ≤ n → ∀ W ∈ 𝒲_n^U,
R_β · diam(support W) ≤ 256000 |W|`, resp. a member `W` through `x` inside `M` with `r/2 ≤ diam(support W)`
gives a member `W'` through `x` inside `M` with `⌈R_β r / 512000⌉ ≤ |W'|` (here `W' = W`), i.e. the event
`interfaceWitnessEvent (interfaceSixClassFamily U) β n Θ₁ Θ₂ x ⌈R_β r/512000⌉ M`. Quantifier order: `U`,
then `∀ᶠ β`, then `N` (threshold `3 R_β`), then the torus. Constant 256000 independent of `U` (only
`K (d_β + L/B) R² → 0` is used). Exact analogue of `sosLocality_witnessDiameter` for `𝒲_n^U`.
-/
