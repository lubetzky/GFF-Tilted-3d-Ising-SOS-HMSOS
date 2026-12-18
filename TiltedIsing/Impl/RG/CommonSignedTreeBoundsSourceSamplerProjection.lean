-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceAlternation
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceSamplerGain
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceProjected
import Mathlib.Tactic

/-! # Alternating source localization for a valid chart sampler -/

@[expose] public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Apply the chart's sampler to each ordered sector and then project
onto the exterior-antisymmetric coefficients. -/
noncomputable def sourceBilinearSamplerRemainder [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (K : SourceBilinearKernel) : SourceBilinearKernel :=
  sourceBilinearAlternating (fun α => sourceBilinearSpatialRemainder D k (K α))

/-- An alternating spatial remainder represents the actual `(2,1)`
subtraction on every tested radius inside the sampler plateau and the reciprocal margin. The sum over field
orders and retained derivatives has the same scale gain. -/
theorem sourceBilinearSamplerRemainder_spec [S : JetSamplingKernel] (D : InfraredShellData)
    (hValid : ∀ j, S.Valid D (j + 1)) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ C : ℝ, 0 < C ∧
      ∀ j d : ℕ, 1 ≤ d → ∀ (loc : Loc) (K : SourceBilinearKernel),
      (∀ α m x (π : Equiv.Perm (Fin 2)),
        K (α ∘ π) (m ∘ π) (x ∘ π) = (Equiv.Perm.sign π : ℂ) * K α m x) →
      let s := infraredScale D j
      let t := infraredScale D (j + d)
      sourceBilinearMass κ s K < ⊤ →
      let R := sourceBilinearSamplerRemainder D (j + d) K
      (∀ (α : Fin 2 → Fin 4), (α 0).val % 2 ≠ (α 1).val % 2 →
        ∀ R₀ : ℝ, R₀ ≤ S.plateau D (j + d) → R₀ ≤ Real.pi →
        ∀ q : Fin 2 → ℝ × ℝ, (∀ i, momentumNorm (q i) ≤ R₀) →
        sourceBilinearSymbol α (R α) q =
          loc.remainder (n := 2) (m := 1) α (sourceBilinearSymbol α (K α)) q) ∧
      sourceBilinearMass κ t R ≤ ENNReal.ofReal (C / (2 : ℝ) ^ d) * sourceBilinearMass κ s K := by
  obtain ⟨κ₀, hκ₀, hb⟩ := sourceBilinear_spatialGain D hValid
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκc
  obtain ⟨C, hC, hB⟩ := hb κ hκ hκc
  refine ⟨C, hC, ?_⟩
  intro j d hd loc K hK s t hM R
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  let L (α : Fin 2 → Fin 4) :=
    sourceBilinearSpatialRemainder D (j + d) (K α)
  have hIn (α : Fin 2 → Fin 4) : sectorMass κ s (K α) < ⊤ := by
    rw [sourceBilinearMass_eq_sum κ s K] at hM
    exact (Finset.single_le_sum (f := fun β => sectorMass κ s (K β))
      (fun _ _ => bot_le) (Finset.mem_univ α)).trans_lt hM
  have hRow (α : Fin 2 → Fin 4) :
      sectorMass κ t (L α) ≤ ENNReal.ofReal (C / (2 : ℝ) ^ d) * sectorMass κ s (K α) := by
    let β : Fin 2 → Fin 4 := fun i => if i = 0 then 0 else 1
    have hβ : (β 0).val % 2 ≠ (β 1).val % 2 := by decide
    exact (hB j d hd loc β hβ (K α) (hIn α)).2
  have hL (α : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) :
      Summable (fun x => ‖L α m x‖) :=
    sector_summable ht hκ.le (L α)
      ((hRow α).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hIn α))) m
  refine ⟨?_, ?_⟩
  · intro α hα R₀ hPlateau hPi q hq
    apply sourceBilinearAlternating_remainder_of_summable loc K L hK hL α hα q
    intro π
    exact (hB j d hd loc (α ∘ π) (sourceColor_permute hα π) (K (α ∘ π))
      (hIn (α ∘ π))).1 R₀ hPlateau hPi (q ∘ π) (fun i => hq (π i))
  · have he : R = sourceBilinearAlternating L := rfl
    rw [he]
    apply (sourceBilinearAlternating_mass_le L κ t).trans
    rw [sourceBilinearMass_eq_sum κ t L, sourceBilinearMass_eq_sum κ s K, Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ => hRow α

end TiltedIsing.Impl.RG.Packet3
