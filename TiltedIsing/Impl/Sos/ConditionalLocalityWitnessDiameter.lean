-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ReferenceWitnessEvent
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicDiameter
public import TiltedIsing.Impl.Lozenge.GeometryMixedEntropy

/-! # Diameter amplification for SOS reference witnesses
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. This is the actual net/boundary-layer diameter estimate
on the full quotient, with the rounded source scales checked internally.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge Filter Topology Asymptotics
open scoped Classical
noncomputable section

/-- The entire SOS remainder fraction times R² tends to zero. The two-copy witness alternative
(§6.2 [`sec:transfer-criteria`], after eq. (6.13) [`eq:sos-two-copy-budget`]) uses only that the remainder
fraction times `R` tends to zero; the `R²` statement proved here is stronger. -/
theorem sosLocality_remainder_radius_sq_tendsto (C : ℝ) :
    Tendsto (fun β : ℝ => C * (historyThinThreshold β + historyLength β / historyBudget β) *
      historyRadius β ^ 2) atTop (𝓝 0) := by
  have hd : Tendsto (fun β : ℝ => β ^ (-(1/10:ℝ)) * witnessRadius β ^ 2)
      atTop (𝓝 0) := by
    apply tendsto_zero_of_equivalent_rpow (a := -(8/100:ℝ)) _ (by norm_num)
    have hp : (fun β : ℝ => β ^ (-(1/10:ℝ))) ~[atTop]
        (fun β : ℝ => β ^ (-(1/10:ℝ))) := IsEquivalent.refl
    apply (hp.mul ((witnessPowerScale_equivalent (by norm_num : (0:ℝ)<1/100)).pow 2)).congr_right
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hβ
    simp only [Pi.mul_apply,Pi.pow_apply]
    rw [← Real.rpow_mul_natCast hβ.le,← Real.rpow_add hβ]
    norm_num
  have hh := (hd.add witnessScale_ratios.2.2.2.2.2).const_mul C
  simp only [add_zero,mul_zero] at hh
  convert hh using 1
  funext β
  simp only [historyThinThreshold,historyLength,historyBudget,historyRadius,
    witnessLength,witnessBudget,witnessRadius,witnessPowerScale,Real.sqrt_eq_rpow]
  ring

/-- Every SOS reference witness has size linear in R times its covered
diameter. The period threshold follows β; noncontractible witnesses are
included. All geometric scale premises are discharged internally. -/
theorem sosLocality_witnessDiameter :
    ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
      ∀ W ∈ sosMarkedInput_sixClassFamily_node β n Θ₁ Θ₂,
      historyRadius β * periodicCoveredDiameter n Θ₁ Θ₂
        (TorusPatterns.lozengePatternSupport W) ≤ 256000 * W.card := by
  have hR : Tendsto historyRadius atTop atTop := witnessPowerScale_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℝ),hR.eventually (eventually_ge_atTop 2),
    (sosLocality_remainder_radius_sq_tendsto sosMarkedWitnessConstant).eventually
      (eventually_lt_nhds (by norm_num : (0:ℝ)<1))] with β hβ hR hδR
  refine ⟨⌈3 * historyRadius β⌉₊,?_⟩
  intro n Θ₁ Θ₂ hn W hW
  obtain ⟨hB,root,p,hp,_⟩ := hW
  have hcard : 0 < W.card := by
    have hh := historyBudget_pos hβ
    have hc : (0:ℝ) < W.card := hh.trans_le hB
    exact_mod_cast hc
  have hsys : historyRadius β ≤ flatTorusSystole n Θ₁ Θ₂ := by
    have hceil : 3 * historyRadius β ≤ (n:ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hn)
    linarith [flatTorusSystole_ge_third n Θ₁ Θ₂]
  have hδ : 0 ≤ sosMarkedWitnessConstant *
      (historyThinThreshold β + historyLength β / historyBudget β) := by
    apply mul_nonneg sosMarkedWitnessConstant_properties.1.le
    exact add_nonneg (Real.rpow_nonneg hβ.le _) (by
      unfold historyLength historyBudget; positivity)
  have hh := (show PeriodicSixUnionPresentation n Θ₁ Θ₂ (historyRadius β)
    (sosMarkedWitnessConstant * (historyThinThreshold β + historyLength β / historyBudget β))
    (sosMarkedWitnessConstant * historyRadius β ^ 2 / historyLength β) (⟨W.card,hcard⟩ : ℕ+) root from p).covered_diameter_bound
      hR hsys hδ hδR.le
  simpa only [hp,PNat.mk_coe] using hh

/-- A witness through x with diameter at least r/2 forces the literal
reference-only event at size ceil(Rr/512000), the scale cRr of the source. -/
theorem sosLocality_referenceEvent_of_witnessDiameter :
    ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
      ∀ (W : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
        (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
        (M : Set (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
        (r : ℝ), W ∈ sosMarkedInput_sixClassFamily_node β n Θ₁ Θ₂ →
        (∃ e ∈ W, x ∈ e) → (W : Set _) ⊆ M →
        r / 2 ≤ periodicCoveredDiameter n Θ₁ Θ₂ (TorusPatterns.lozengePatternSupport W) →
      sosReferenceWitnessEvent β n Θ₁ Θ₂ x ⌈historyRadius β * r / 512000⌉₊ M := by
  filter_upwards [sosLocality_witnessDiameter] with β hβ
  obtain ⟨N,hN⟩ := hβ
  refine ⟨N,?_⟩
  intro n Θ₁ Θ₂ hn W x M r hW hx hM hr
  refine ⟨W,hW,hx,Nat.ceil_le.mpr ?_,hM⟩
  have hh := hN n Θ₁ Θ₂ hn W hW
  have hR : 0 ≤ historyRadius β := by unfold historyRadius; positivity
  have hm := mul_le_mul_of_nonneg_left hr hR
  linarith

end
end TiltedIsing.Impl.Sos
end
