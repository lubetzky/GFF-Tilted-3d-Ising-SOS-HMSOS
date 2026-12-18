-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosMarkedInputSixClassNode
public import TiltedIsing.Impl.Sos.SosMarkedInputFixedFatClasses
public import TiltedIsing.Impl.Sos.SosMarkedInputFamilyNode

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.RG
open Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance fixedFatContainmentTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Every actual fat SOS coefficient pattern belongs to the fixed SOS six-class family
(§4 [`sec:model-grassmann`]). The contributing history supplies the presentation; it is not a hypothesis. -/
theorem sosMarkedInput_fixedFatContainment :
    ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
      (hφ : IsMonotoneSurface φ.1) (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
      (P : Finset (PeriodicTile n Θ₁ Θ₂)),
      sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≠ 0 →
        periodicTilePattern n Θ₁ Θ₂ P ∈ sosMarkedInput_sixClassFamily_node β n Θ₁ Θ₂ := by
  have hd : Tendsto historyThinThreshold atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)
  have hR : Tendsto historyRadius atTop atTop := witnessPowerScale_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hd.eventually (eventually_lt_nhds zero_lt_one),
    hR.eventually (eventually_gt_atTop (2 * sosWitnessTorusSystoleConstant))] with β hβ hd hR
  intro n Θ₁ Θ₂ φ hφ S P hc
  have hsys : 2 < flatTorusSystole n Θ₁ Θ₂ := by
    have hh := S.torusRadiusBound
    have hpos := sosWitnessTorusConstantProperties.2.1
    nlinarith
  obtain ⟨h, hi, ht⟩ := sosEnlargedFatCoefficient_exists_summand S P hc
  have hsizeReal := (sosEnlargedFatSummand_low_and_size S h P hi ht hd).2
  have hsize : historyBudget β ≤ (P.card : ℝ) := by
    unfold historyBudget
    exact_mod_cast (show ⌈Real.sqrt β⌉₊ ≤ P.card from Nat.ceil_le.mpr (by linarith))
  have hconn := sosEnlargedSummand_pattern_connected S h P hi
  obtain ⟨root⟩ := hconn.nonempty
  obtain ⟨p, hp, hlabels⟩ := sosEnlargedFatSummand_sixClasses_fixedLabels
    S h P hi ht hsys root.1 root.2
  let p' := p.mono (sosFatSixClass_budgets hβ).1 (sosFatSixClass_budgets hβ).2
  have hp' : p'.tiles = periodicTilePattern n Θ₁ Θ₂ P := hp
  have hlabels' : p'.orientations = (fun j => (sixTubeClassPair j).2) := hlabels
  let p := p'
  have hp : p.tiles = periodicTilePattern n Θ₁ Θ₂ P := hp'
  have hlabels : p.orientations = (fun j => (sixTubeClassPair j).2) := hlabels'
  have hC : 1 ≤ sosMarkedWitnessConstant ∧ sosFatSixClassConstant ≤ sosMarkedWitnessConstant := by
    have hmax := le_max_right sosWitnessTorusRadiusConstant (1 : ℝ)
    have hmax' := le_max_left sosWitnessTorusRadiusConstant (1 : ℝ)
    dsimp [sosMarkedWitnessConstant, sosFatSixClassConstant]
    constructor <;> linarith
  have hd0 : 0 ≤ historyThinThreshold β := Real.rpow_nonneg (by linarith) _
  have hLB : 0 ≤ historyLength β / historyBudget β := by
    unfold historyLength historyBudget
    positivity
  have hδ : historyThinThreshold β + sosFatSixClassConstant * historyLength β / historyBudget β ≤
      sosMarkedWitnessConstant * (historyThinThreshold β + historyLength β / historyBudget β) := by
    have h₁ := mul_le_mul_of_nonneg_right hC.1 hd0
    have h₂ := mul_le_mul_of_nonneg_right hC.2 hLB
    calc
      _ = historyThinThreshold β + sosFatSixClassConstant * (historyLength β / historyBudget β) := by ring
      _ ≤ sosMarkedWitnessConstant * historyThinThreshold β +
          sosMarkedWitnessConstant * (historyLength β / historyBudget β) := by linarith
      _ = _ := by ring
  have hκ : sosFatSixClassConstant * historyRadius β ^ 2 / historyLength β ≤
      sosMarkedWitnessConstant * historyRadius β ^ 2 / historyLength β :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC.2 (sq_nonneg _))
      (by unfold historyLength; positivity)
  have hcard : (periodicTilePattern n Θ₁ Θ₂ P).card = P.card := by
    rw [← hp]
    exact p.size_eq
  change historyBudget β ≤ (periodicTilePattern n Θ₁ Θ₂ P).card ∧ _
  refine ⟨by simpa only [hcard] using hsize, root.1, ?_⟩
  have hx : ∃ p : PeriodicSixUnionPresentation n Θ₁ Θ₂ (historyRadius β)
      (sosMarkedWitnessConstant * (historyThinThreshold β + historyLength β / historyBudget β))
      (sosMarkedWitnessConstant * historyRadius β ^ 2 / historyLength β) P.card root.1,
      p.tiles = periodicTilePattern n Θ₁ Θ₂ P ∧
      p.orientations = (fun j => (sixTubeClassPair j).2) := ⟨p.mono hδ hκ, hp, hlabels⟩
  rwa [hcard]

end
end TiltedIsing.Impl.Sos
end
