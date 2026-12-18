-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.MixedEnvelopesFatClasses
public import TiltedIsing.Impl.Sos.SosMarkedInputFamilyProperties
public import TiltedIsing.Impl.Lozenge.GeometryMixedPeriodicEntropy
public import TiltedIsing.Impl.Lozenge.GeometryMixedFatGeometry

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance fatSupportTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- One absolute enlargement absorbs the harmless ceiling of the budget scale when the
mixed threshold itself is `√β` (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
def sosFatSixClassConstant : ℝ := 2 * sosWitnessTorusRadiusConstant + 1

theorem sosFatSixClassConstant_pos : 0 < sosFatSixClassConstant := by
  unfold sosFatSixClassConstant
  linarith [sosWitnessTorusConstantProperties.1]

/-- At positive enlarged fat coefficient, an actual complementary history contributes to its
nonnegative sum. No cardinality model or unsummed history is substituted for the coefficient. -/
theorem sosEnlargedFatCoefficient_exists_summand
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hc : sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≠ 0) :
    ∃ h : twoStepHistory n Θ₁ Θ₂ φ hφ,
      sosEnlargedSummandIncluded S h P ∧ ¬ sosEnlargedSummandIsThin β h P := by
  by_contra hn
  apply hc
  unfold sosEnlargedFatCoefficient
  apply ENNReal.tsum_eq_zero.mpr
  intro h
  rw [if_neg (fun hh => hn ⟨h, hh⟩)]

/-- Replace `√β` in the six-class error denominator by its ceiling, at an absolute cost.
This comparison keeps the exact source threshold in the history classification. -/
theorem sosFatSixClass_budgets {β : ℝ} (hβ : 1 ≤ β) :
    historyThinThreshold β + sosWitnessTorusRadiusConstant * historyLength β / Real.sqrt β ≤
      historyThinThreshold β + sosFatSixClassConstant * historyLength β / historyBudget β ∧
    sosWitnessTorusRadiusConstant * historyRadius β ^ 2 / historyLength β ≤
      sosFatSixClassConstant * historyRadius β ^ 2 / historyLength β := by
  have hβpos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hspos := Real.sqrt_pos.mpr hβpos
  have hs : 1 ≤ Real.sqrt β := (Real.le_sqrt (by norm_num) hβpos.le).mpr (by simpa using hβ)
  have hbpos := historyBudget_pos hβpos
  have hb : historyBudget β ≤ 2 * Real.sqrt β := by
    have hc := Nat.ceil_lt_add_one hspos.le
    change (⌈Real.sqrt β⌉₊ : ℝ) ≤ _
    linarith
  have hC := sosWitnessTorusConstantProperties.1
  have hCC : sosWitnessTorusRadiusConstant ≤ sosFatSixClassConstant := by
    unfold sosFatSixClassConstant
    linarith
  have hL : 0 ≤ historyLength β := by unfold historyLength; positivity
  constructor
  · apply add_le_add_right
    apply (div_le_div_iff₀ hspos hbpos).mpr
    have hm := mul_le_mul_of_nonneg_left hb (mul_nonneg hC.le hL)
    have hm' := mul_le_mul_of_nonneg_right
      (show 2 * sosWitnessTorusRadiusConstant ≤ sosFatSixClassConstant by
        unfold sosFatSixClassConstant; linarith) (mul_nonneg hL hspos.le)
    nlinarith
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC (sq_nonneg _)) hL

/-- Positive fat coefficient supplies its actual six-class representation and strict minimum
size, uniformly in the reference and including noncontractible patterns (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosEnlargedFatCoefficient_presentation
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (hβ : 1 ≤ β)
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hc : sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≠ 0)
    (hd : historyThinThreshold β < 1) (hsys : 2 < flatTorusSystole n Θ₁ Θ₂) :
    2 * Real.sqrt β < (P.card : ℝ) ∧
      historyBudget β ≤ (P.card : ℝ) ∧
      ((honeycombTorus n Θ₁ Θ₂).induce
        (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected ∧
      ∀ root ∈ periodicPatternSupport n Θ₁ Θ₂ P,
        ∃ p : PeriodicSixUnionPresentation n Θ₁ Θ₂ (historyRadius β)
          (historyThinThreshold β + sosFatSixClassConstant * historyLength β / historyBudget β)
          (sosFatSixClassConstant * historyRadius β ^ 2 / historyLength β) P.card root,
          p.tiles = periodicTilePattern n Θ₁ Θ₂ P := by
  obtain ⟨h, hi, ht⟩ := sosEnlargedFatCoefficient_exists_summand S P hc
  have hsize := (sosEnlargedFatSummand_low_and_size S h P hi ht hd).2
  have hs : Real.sqrt β ≤ (P.card : ℝ) :=
    (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num : (1 : ℝ) ≤ 2)).trans hsize.le
  have hceil : historyBudget β ≤ (P.card : ℝ) := by
    unfold historyBudget
    exact_mod_cast (show ⌈Real.sqrt β⌉₊ ≤ P.card from Nat.ceil_le.mpr hs)
  refine ⟨hsize, hceil, sosEnlargedSummand_pattern_connected S h P hi, ?_⟩
  intro root hroot
  obtain ⟨p, hp⟩ := sosEnlargedFatSummand_sixClasses S h P hi ht hsys root hroot
  exact ⟨p.mono (sosFatSixClass_budgets hβ).1 (sosFatSixClass_budgets hβ).2, hp⟩

/-- Distinct actual fat coefficient patterns rooted at a triangle, with reference surfaces
and internal histories existentially quantified rather than counted as additional labels
(the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
def sosRootedEnlargedFatPatterns (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ) :
    Set (Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :=
  {Q | root ∈ TorusPatterns.lozengePatternSupport Q ∧
    ∃ (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
      (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (P : Finset (PeriodicTile n Θ₁ Θ₂)),
      P.card = s ∧ periodicTilePattern n Θ₁ Θ₂ P = Q ∧
        sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≠ 0}

end
end TiltedIsing.Impl.Sos
end
