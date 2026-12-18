-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMixedSampleMass
public import TiltedIsing.Impl.RG.RouteBReferenceMixedSampleExplicitFloor

/-! # Explicit ceiling for the sampled UV measure -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference

theorem routeBReferenceUVMeasure_mixedSample_weighted_le_of_explicit_floor
    (s η L : ℝ) (hs : 0 < s) (hη : 0 < η) (hL : 1 ≤ L) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (G : AdaptedInfraredCutoffData) (b : ℝ),
      s ≤ jetEnlargedSamplingRadius G 0 → s ≤ b → 2 * b < Real.pi →
      ‖(nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
        (packet7C3PositionScale_pos G)).symm.toContinuousLinearMap‖ ≤ L →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ min (jetCircularSampling_row_bound.choose_spec.choose * Real.sqrt s / 4) (η / Real.sqrt L) →
      ∀ (f m : ℕ) (hf : 2 ≤ f) (g : ℝ) (V : RouteBReferenceOrders)
        (χ : Fin m → Bool) (α : Fin f → Bool × Bool)
        (hfin : (∑' r : ℕ, (((g : ℂ) / (packet7C3Parameters G).discriminant)^r •
          V f m hf χ α r).variation Set.univ) ≠ ⊤)
        (_hp : ∀ r, ∀ᵐ u ∂(V f m hf χ α r).variation, u (.inl ⟨0, by omega⟩) = 0),
        let W := routeBReferenceUVMeasure G g V f m hf χ α hfin
        let u : ℂ := (g : ℂ) / (packet7C3Parameters G).discriminant
        let S (r : ℕ) : ℝ≥0∞ :=
          ENNReal.ofReal (‖u‖^r) *
            ∫⁻ x, referencePlanar_steinerWeight η x ∂(V f m hf χ α r).variation
        (∑' y : RGAnchoredPositionTuple (f+m-1),
          referencePlanar_steinerWeight κ (fun i => rgIntegerDisplacement (y.val i)) *
            ‖routeBReferenceMixedSample G f m hf b W y.val‖ₑ) ≤
          ENNReal.ofReal (B^(f+m-1+1)) * (ENNReal.ofReal (L ^ (2 : ℕ)) * (∑' r : ℕ, S r)) := by
  obtain ⟨_, hSample⟩ := routeBReferenceMixedSample_weighted_le_of_explicit_floor
  obtain ⟨B, hB, hSample⟩ := hSample s hs
  have hLpos : 0 < Real.sqrt L := Real.sqrt_pos.mpr (zero_lt_one.trans_le hL)
  refine ⟨B, hB, ?_⟩
  intro G b hField hSource hbπ hMapNorm κ hκ hκc f m hf g V χ α hfin hp W u S
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G) (packet7InitialRadius G / 2)
    (packet7C3PositionScale_pos G)).symm
  have hκe : Real.sqrt L * κ ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ hLpos).mp (hκc.trans (min_le_right _ _))
  have : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0, by omega⟩⟩
  obtain ⟨hW, hPin⟩ := routeBReferenceUVMeasure_finite_and_pinned G g V f m hf χ α hfin hp
  have hrow := hSample G b hField hSource hbπ κ hκ (hκc.trans (min_le_left _ _)) f m hf W hW hPin
  refine hrow.trans (mul_le_mul' le_rfl ?_)
  change (∫⁻ u, referencePlanar_steinerWeight κ (e ∘ u) ∂W.variation) ≤ _
  have hMap := referencePlanar_steinerWeight_positionMap_le (I := Fin f ⊕ Fin m)
    e κ η hκ L hL hMapNorm hκe
  refine (lintegral_mono (μ := W.variation) hMap).trans ?_
  rw [lintegral_const_mul _ (referencePlanar_steinerWeight_measurable η)]
  refine mul_le_mul' le_rfl ?_
  let μ (r : ℕ) := u ^ r • V f m hf χ α r
  have hVar : W.variation ≤ Measure.sum (fun r => (μ r).variation) :=
    referenceUV_sumCoefficients_variation_le μ hfin
  refine (lintegral_mono' hVar le_rfl).trans_eq ?_
  rw [lintegral_sum_measure]
  refine tsum_congr fun r => ?_
  simp only [μ, S, VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def,
    smul_eq_mul]
  rw [← norm_pow, ofReal_norm, enorm_eq_nnnorm]

end TiltedIsing.Impl.RG.Packet3
