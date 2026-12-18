-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePhasePairing
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceInitialEnvelope
import Mathlib.Tactic

/-! # Norm-preserving phase transport of marked source operators -/

public section

namespace TiltedIsing.Impl.RG

/-- Moving a word's character from the physical origin to the marked
origin and back gives the identity. -/
theorem renormalizedLatticeCharacter_mul_neg_site
    (p : ℝ × ℝ) (u : ℤ × ℤ) :
    renormalizedLatticeCharacter p u * renormalizedLatticeCharacter p (-u) = 1 := by
  rw [renormalizedLatticeCharacter, renormalizedLatticeCharacter, ← Complex.exp_add]
  have h : sourceMomentumDot p (rgIntegerDisplacement (-u)) =
      -sourceMomentumDot p (rgIntegerDisplacement u) := by
    simp only [sourceMomentumDot, rgIntegerDisplacement, Prod.fst_neg, Prod.snd_neg,
      Int.cast_neg, mul_neg]
    ring
  simp only [h, Complex.ofReal_neg, mul_neg, add_neg_cancel, Complex.exp_zero]

/-- The reverse Fermi phase is the inverse on raw coefficients. -/
theorem sourceRGRawFermiPhase_neg_cancel
    (p : Fin 2 → ℝ × ℝ) (u : ℤ × ℤ) (W : SourceRGRawKernel) :
    sourceRGRawFermiPhase p u (sourceRGRawFermiPhase p (-u) W) = W := by
  funext n α x
  simp only [sourceRGRawFermiPhase, mul_assoc]
  rw [mul_comm (renormalizedLatticeCharacter _ (-u)),
    renormalizedLatticeCharacter_mul_neg_site, mul_one]

/-- The recentered phase on the four local entries is an isometry
for the same matrix norm used by the local operator. -/
@[expose] noncomputable def sourceRGRawLocalPhaseIsometry
    (p : Fin 2 → ℝ × ℝ) (u : ℤ × ℤ) :
    (Fin 2 → Fin 2 → ℂ) →ₗᵢ[ℂ] (Fin 2 → Fin 2 → ℂ) := by
  let P (w w' : Fin 2) := renormalizedLatticeCharacter (jetWordMomentum p
    ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)]) u
  refine
    { toFun := fun M w w' => M w w' * P w w'
      map_add' := fun M N => ?_
      map_smul' := fun c M => ?_
      norm_map' := fun M => ?_ }
  · funext a b
    exact add_mul (M a b) (N a b) (P a b)
  · funext a b
    change (c * M a b) * P a b = c * (M a b * P a b)
    exact mul_assoc _ _ _
  · change ‖(fun w w' => M w w' * P w w')‖ = ‖M‖
    have he (w w' : Fin 2) : ‖M w w' * P w w'‖ = ‖M w w'‖ := by
      rw [norm_mul, renormalizedLatticeCharacter_norm, mul_one]
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg M)).mpr fun w =>
        (pi_norm_le_iff_of_nonneg (norm_nonneg M)).mpr fun w' => ?_
      rw [he]
      exact (norm_le_pi_norm (M w) w').trans (norm_le_pi_norm M w)
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun w =>
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun w' => ?_
      rw [← he]
      exact (norm_le_pi_norm (fun j => M w j * P w j) w').trans
        (norm_le_pi_norm (fun i j => M i j * P i j) w)

/-- The outgoing local matrix and the raw coefficient carry the same
phase. -/
theorem sourceRGRawBilinearReadout_fermiPhase_isometry
    (p : Fin 2 → ℝ × ℝ) (u : ℤ × ℤ) (W : SourceRGRawKernel) :
    sourceRGRawBilinearReadout (sourceRGRawFermiPhase p u W) =
      sourceRGRawLocalPhaseIsometry p u (sourceRGRawBilinearReadout W) := by
  funext w w'
  exact sourceRGRawBilinearReadout_fermiPhase p u W w w'

/-- Rephasing the full marked disc norm leaves its absolute
coefficient series unchanged. -/
theorem hmsosSampledSourceDiscMass_fermiPhase
    (p : Fin 2 → ℝ × ℝ) (u : ℤ × ℤ) (W : SourceRGRawKernel) (κ ρ s : ℝ) :
    (fun i : HmsosSampledSourceCoefficient => hmsosSampledSourceDiscWeight κ ρ s 0 i *
      ‖sourceRGRawFermiPhase p u W i.1 i.2.1 i.2.2‖) =
      fun i => hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖W i.1 i.2.1 i.2.2‖ := by
  funext i
  simp only [sourceRGRawFermiPhase, norm_mul, renormalizedLatticeCharacter_norm, mul_one]

end TiltedIsing.Impl.RG
