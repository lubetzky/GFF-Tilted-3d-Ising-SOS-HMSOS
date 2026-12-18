-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4EndpointPropagation

import Mathlib.Tactic

/-! # A common coefficient for the different restrictions -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- Increasing the common coefficient preserves the endpoint and
covariance restrictions. The activities at the base point are
nonnegative, including when a direction vanishes. -/
theorem Item4Pencil.restrictedMass_mono_coefficient
    {D : KernelChart} {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D)
    (x v : Item4EndpointCoordinates D.p Q J) (δ κ b C C' : ℝ) (k : Fin (J + 1))
    (hδ : 0 ≤ δ) (hP : 0 ≤ P.activity) (hη : 0 ≤ P.relativeActivity k.val)
    (hCC' : C ≤ C') (h : P.RestrictedMass x v δ κ b C k) :
    P.RestrictedMass x v δ κ b C' k := by
  dsimp only [Item4Pencil.RestrictedMass] at h ⊢
  have hδx : 0 ≤ δ + P.activity * x.endpointNorm := add_nonneg hδ (mul_nonneg hP (norm_nonneg _))
  have hεx : 0 ≤ (1 + ‖x‖) * P.activity := mul_nonneg (add_nonneg zero_le_one (norm_nonneg _)) hP
  have hM₀ : 0 ≤ memory (3 / 4) k.val 0 := Real.rpow_nonneg (by norm_num) _
  have hM : 0 ≤ memory (3 / 4) J k.val := Real.rpow_nonneg (by norm_num) _
  have hμ : 0 ≤ P.activity * v.endpointNorm := mul_nonneg hP (norm_nonneg _)

  split_ifs at h ⊢ <;>
    exact ⟨h.1.trans (ENNReal.ofReal_le_ofReal (by gcongr)),
      h.2.1.trans (ENNReal.ofReal_le_ofReal (by gcongr)),
      h.2.2.1.trans (ENNReal.ofReal_le_ofReal (by gcongr)),
      h.2.2.2.1.trans (ENNReal.ofReal_le_ofReal (by gcongr)),
      fun tree => ⟨(h.2.2.2.2 tree).1.trans (ENNReal.ofReal_le_ofReal (by gcongr)),
        (h.2.2.2.2 tree).2.1.trans (ENNReal.ofReal_le_ofReal (by gcongr)),
        (h.2.2.2.2 tree).2.2.1.trans (ENNReal.ofReal_le_ofReal (by gcongr)),
        (h.2.2.2.2 tree).2.2.2.trans (ENNReal.ofReal_le_ofReal (by gcongr))⟩⟩

/-- Combine the two positive estimates at the larger coefficient. -/
theorem Item4Pencil.restrictedMass_of_positiveRestrictions_max
    {D : KernelChart} {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D)
    (x v : Item4EndpointCoordinates D.p Q J) (δ κ b Ce Cc : ℝ)
    (k : Fin (J + 1)) (hk : k.val ≠ 0) (hδ : 0 ≤ δ) (hP : 0 ≤ P.activity)
    (hη : 0 ≤ P.relativeActivity k.val)
    (hEnd : P.EndpointRestriction x v δ κ b Ce k) (hCov : P.CovarianceRestriction x v δ κ b Cc k) :
    P.RestrictedMass x v δ κ b (max Ce Cc) k := by
  have hδx : 0 ≤ δ + P.activity * x.endpointNorm := add_nonneg hδ (mul_nonneg hP (norm_nonneg _))
  have hεx : 0 ≤ (1 + ‖x‖) * P.activity := mul_nonneg (add_nonneg zero_le_one (norm_nonneg _)) hP
  have hM₀ : 0 ≤ memory (3 / 4) k.val 0 := Real.rpow_nonneg (by norm_num) _
  have hM : 0 ≤ memory (3 / 4) J k.val := Real.rpow_nonneg (by norm_num) _
  have he := le_max_left Ce Cc
  have hc := le_max_right Ce Cc
  dsimp only [Item4Pencil.EndpointRestriction] at hEnd
  dsimp only [Item4Pencil.CovarianceRestriction] at hCov
  unfold Item4Pencil.RestrictedMass
  simp only [ite_eq_right hk]
  exact ⟨hEnd.1.trans (ENNReal.ofReal_le_ofReal (by gcongr)),
    hEnd.2.trans (ENNReal.ofReal_le_ofReal (by gcongr)),
    hCov.1.trans (ENNReal.ofReal_le_ofReal (by gcongr)),
    hCov.2.1.trans (ENNReal.ofReal_le_ofReal (by gcongr)),
    fun tree => ⟨(hCov.2.2 tree).1.trans (ENNReal.ofReal_le_ofReal (by gcongr)),
      (hCov.2.2 tree).2.1.trans (ENNReal.ofReal_le_ofReal (by gcongr)),
      (hCov.2.2 tree).2.2.1.trans (ENNReal.ofReal_le_ofReal (by gcongr)),
      (hCov.2.2 tree).2.2.2.trans (ENNReal.ofReal_le_ofReal (by gcongr))⟩⟩

end TiltedIsing.Impl.RG.Packet3
