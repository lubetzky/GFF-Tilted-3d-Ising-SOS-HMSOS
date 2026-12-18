-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceReconstructionPairLaw
import TiltedIsing.Impl.Transfer.HmsosTheoremConditional
import Mathlib.Tactic

/-! # Moments of the reconstructed height pair -/

public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Lozenge

/--
Statement (Lemma 6.15 [`lem:physical-reconstruction`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
The pair is the actual reference and sorting height pushforward of the
physical history law. On its common lift the total correction is stationary,
ergodic and square integrable. The sorting height rerooted by its own origin
is integrable at every site.
-/
theorem interfaceReconstructionPairMoments_of_history
    (μ : ProbabilityMeasure InterfacePhysicalHistory) (θ₁ θ₂ : ℝ)
    (hstat : InterfacePhysicalHistoryStationaryErgodic μ)
    (hgraphs : ∀ᵐ h ∂(μ : Measure _), InterfacePhysicalLowerGraphs h)
    (hslopes : InterfacePhysicalHistoryMeanSlopes μ θ₁ θ₂)
    (hmag : Integrable (fun h => (interfacePhysicalDisplacementMagnitude h 0 : ℝ) ^ 2)
      (μ : Measure _)) :
    let Q := μ.map interfaceHistoryHeightPair
    HmsosStationaryErgodicDisplacement ((Q : Measure _).map hmsosTransferDisplacement) ∧
      Integrable (fun p => ((hmsosTransferDisplacement p 0 : ℤ) : ℝ) ^ 2) (Q : Measure _) ∧
      ∀ x : HexCoord, Integrable (fun f : HexCoord → ℤ => (f x : ℝ))
        ((Q : Measure _).map hmsosPhysicalRootedHeight) := by
  let Q := μ.map interfaceHistoryHeightPair
  have hQ : (Q : Measure _) = (μ : Measure _).map interfaceHistoryHeightPair :=
    ProbabilityMeasure.toMeasure_map _
  obtain ⟨hshift, herg⟩ := interfacePhysicalHeightPair_of_graphHistory μ hstat hgraphs
  rw [← hQ] at hshift herg
  refine ⟨hmsosPhysicalCoupling_stationaryErgodicDisplacement Q hshift herg, ?_, ?_⟩
  · let f := fun p : (HexCoord → ℤ) × (HexCoord → ℤ) =>
      ((hmsosTransferDisplacement p 0 : ℤ) : ℝ) ^ 2
    have hf : Measurable f := by
      exact ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp
        ((measurable_pi_apply 0).comp hmsosTransferDisplacement_measurable)).pow_const _
    change Integrable f (Q : Measure _)
    rw [hQ, integrable_map_measure hf.aestronglyMeasurable
      measurable_interfaceHistoryHeightPair.aemeasurable]
    refine hmag.mono' (hf.comp measurable_interfaceHistoryHeightPair).aestronglyMeasurable ?_
    filter_upwards with h
    have he : hmsosTransferDisplacement (interfaceHistoryHeightPair h) 0 =
        interfacePhysicalDisplacementOne h 0 + interfacePhysicalDisplacementTwo h 0 := by
      simp only [interfaceHistoryHeightPair, hmsosTransferDisplacement,
        interfacePhysicalDisplacementOne, interfacePhysicalDisplacementTwo]
      ring
    have habs : |(hmsosTransferDisplacement (interfaceHistoryHeightPair h) 0 : ℝ)| ≤
        (interfacePhysicalDisplacementMagnitude h 0 : ℝ) := by
      have hb := Int.natAbs_add_le (interfacePhysicalDisplacementOne h 0)
        (interfacePhysicalDisplacementTwo h 0)
      rw [← he] at hb
      have hc : |(hmsosTransferDisplacement (interfaceHistoryHeightPair h) 0 : ℝ)| =
          ((hmsosTransferDisplacement (interfaceHistoryHeightPair h) 0).natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        simp
      rw [hc]
      exact_mod_cast hb
    change ‖((hmsosTransferDisplacement (interfaceHistoryHeightPair h) 0 : ℤ) : ℝ) ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs _
  · have hgrad (i : Fin 2) : Integrable (fun p : (HexCoord → ℤ) × (HexCoord → ℤ) =>
        ((p.2 (physicalSlopeBaseStep i) - p.2 0 : ℤ) : ℝ)) (Q : Measure _) := by
      let g := fun a : HexCoord → ℤ => ((a (physicalSlopeBaseStep i) - a 0 : ℤ) : ℝ)
      have hg : Measurable g := (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp
        ((measurable_pi_apply _).sub (measurable_pi_apply _))
      have hp : ((Q : Measure ((HexCoord → ℤ) × (HexCoord → ℤ))).map Prod.snd) =
          (μ : Measure InterfacePhysicalHistory).map (interfacePhysicalHistoryHeight 0) := by
        rw [hQ, Measure.map_map measurable_snd measurable_interfaceHistoryHeightPair]
        rfl
      have hh := (hslopes 0 i).1
      rw [ProbabilityMeasure.toMeasure_map, ← hp] at hh
      exact (integrable_map_measure hg.aestronglyMeasurable measurable_snd.aemeasurable).mp hh
    intro x
    have hf : Measurable (fun a : HexCoord → ℤ => (a x : ℝ)) :=
      (measurable_of_countable (fun k : ℤ => (k : ℝ))).comp (measurable_pi_apply x)
    exact (integrable_map_measure hf.aestronglyMeasurable
      hmsosPhysicalRootedHeight_continuous.measurable.aemeasurable).mpr
      (hmsosPhysicalRootedHeight_integrable Q hshift hgrad x)

end TiltedIsing.Impl.Transfer
end
