-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BilinearSector
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT2UniformF54
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceProjected
import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
import Mathlib.Tactic

/-! # Common spatial radius for the packet's source-anchored norm -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The fixed indexed sampler gives one spatial cap before the chart
is chosen. The dyadic gap at the incoming shell supplies the
source-relative first moment used by the two-field remainder. -/
theorem physicalT3_uniformF54_mass_finite_succ :
    ∃ κ₀ > (0 : ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∀ (A : AdaptedInfraredCutoffData) (loc : Loc) (j : ℕ) (B : SourceBilinearKernel),
      sourceBilinearMass κ (infraredScale A.shell j) B < ⊤ →
      sourceBilinearMass κ (infraredScale A.shell (j+1)) (sourceBilinearF54Remainder A (j+1) B) < ⊤ := by
  letI workingF54Sampler : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨C,κ₀,hC,hκ₀,hR⟩ := sourceBilinear_spatialRemainder
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ hκ hκcap A loc j B hMass
  obtain ⟨M,hM,hMoment⟩ := sourceBilinear_moment_halfScale κ hκ
  let s := infraredScale A.shell j
  let t := infraredScale A.shell (j+1)
  have ht : t = s/2 := infraredScale_succ A.shell j
  have hs : 0 < s := div_pos A.shell.dStar.property (by positivity)
  have ht₀ : 0 < t := ht ▸ half_pos hs
  let α : Fin 2 → Fin 4 := ![0,1]
  have hα : (α 0).val % 2 ≠ (α 1).val % 2 := by decide
  let R (a : Fin 2 → Fin 4) := @sourceBilinearSpatialRemainder
    (jetF54SamplingKernel A) A.shell (j+1) (B a)
  refine (sourceBilinearAlternating_mass_le R κ _).trans_lt ?_
  rw [sourceBilinearMass_eq_sum]
  apply ENNReal.sum_lt_top.mpr
  intro a _
  have hB : sectorMass κ s (B a) < ⊤ := by
    rw [sourceBilinearMass_eq_sum] at hMass
    exact (Finset.single_le_sum (f := fun a => sectorMass κ s (B a))
       (fun _ _ => bot_le) (Finset.mem_univ a)).trans_lt hMass
  let N := ∑' z : (Fin 2 → JetMultiIndex) × (Fin 2 → Pt),
    ENNReal.ofReal (‖B a z.1 z.2‖ * t^(∑ i, (z.1 i).order) *
      jetPositionWeight κ t (sourceBilinearAnchor z.2).val *
        (1+t*∑ i, momentumNorm (rgIntegerDisplacement (z.2 i))))
  have hN : N ≤ ENNReal.ofReal M * sectorMass κ s (B a) := by
    unfold N sectorMass
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro z
    rw [← ENNReal.ofReal_mul hM.le]
    apply ENNReal.ofReal_le_ofReal
    have h := hMoment s hs z.2
    change jetPositionWeight κ (s/2) (sourceBilinearAnchor z.2).val *
      (1+(s/2)*∑ i, momentumNorm (rgIntegerDisplacement (z.2 i))) ≤ _ at h
    rw [← ht] at h
    have hts : t ≤ s := by rw [ht]; linarith
    have hW : 0 ≤ 1+t*∑ i, momentumNorm (rgIntegerDisplacement (z.2 i)) := by
      have h := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
        momentumNorm_nonneg (rgIntegerDisplacement (z.2 i))
      positivity
    calc
      _ = (‖B a z.1 z.2‖ * t^(∑ i, (z.1 i).order)) *
        (jetPositionWeight κ t (sourceBilinearAnchor z.2).val *
          (1+t*∑ i, momentumNorm (rgIntegerDisplacement (z.2 i)))) := by ring
      _ ≤ (‖B a z.1 z.2‖ * s^(∑ i, (z.1 i).order)) *
        (M*jetPositionWeight κ s (sourceBilinearAnchor z.2).val) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀.le hts _) (norm_nonneg _))
          h (mul_nonneg (Real.exp_pos _).le hW) (by positivity)
      _ = _ := by ring
  have hN₀ := hN.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB)
  have h := (hR A.shell (j+1) (coefficientRgReferenceSampler_valid A (j+1)) κ hκ.le hκcap t ht₀ le_rfl
    loc α hα (B a) hN₀).2
  rw [physicalT2_referenceSampler_bilinear] at h
  exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN₀)

end TiltedIsing.Impl.RG.Packet3
