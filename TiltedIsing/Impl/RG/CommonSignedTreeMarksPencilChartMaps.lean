-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksInheritedDatumDerivative
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksDatumPath

import TiltedIsing.Impl.RG.CommonSignedTreeKernelRootReassembly
import Mathlib.Tactic

/-! # Carry and field conversion in the recursive derivative charts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- In the pretrim chart the spatial weight stays at the incoming scale.
Halving the dimensional scale therefore allows the carry a factor of
`√2` in its outgoing degree weight, with a degree-independent cost of
four. This reserve can pay for the next field conversion. -/
theorem carry_pretrimNorm_le (p : Fin 2 → ℝ × ℝ) (K : JetKernel p)
    (κ b s R : ℝ) (hb : 0 ≤ b) (hs : 0 < s) (hR : 0 ≤ R)
    (hR₂ : R ≤ Real.sqrt 2) :
    K.pretrimNorm κ (b * R) s ≤ 4 * K.normAt κ b s := by
  have hd (n : ℕ) : K.pretrimDegreeNorm κ s n ≤ K.degreeNorm κ s n := by
    rw [K.pretrimDegreeNorm_eq_at_zero, JetKernel.degreeNorm]
    apply mul_le_mul_right
    apply ENNReal.tsum_le_tsum
    intro a
    rw [K.sectorNorm_eq_at κ s (n + 1) a 0]
    apply ENNReal.tsum_le_tsum
    intro x
    simp only [add_zero]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (half_pos hs).le (half_le_self hs.le) _)
        (Real.exp_pos _).le) (norm_nonneg _)
  have he (n : ℕ) :
      (b * R) ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2) ≤
        4 * (b ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) := by
    calc
      _ ≤ (b * Real.sqrt 2) ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2) := by
        gcongr
      _ = _ := by
        rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
          Real.div_rpow hs.le (by norm_num)]
        push_cast
        rw [show (1 / 2 : ℝ) * ((n : ℝ) + 2) = ((n : ℝ) + 2) / 2 by ring,
          Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_two]
        have hn : (2 : ℝ) ^ (((n : ℝ) + 2) / 2) ≠ 0 :=
          (Real.rpow_pos_of_pos (by norm_num) _).ne'
        field_simp
        ring
  unfold JetKernel.pretrimNorm JetKernel.normAt
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  calc
    _ ≤ ENNReal.ofReal (4 * (b ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2))) *
        K.degreeNorm κ s n := mul_le_mul' (ENNReal.ofReal_le_ofReal (he n)) (hd n)
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]; norm_num

/-- The literal carry is continuous between the incoming and full pretrim
weighted spaces, including at the enlarged outgoing degree weight. -/
theorem exists_continuousPencilCarry {p : Fin 2 → ℝ × ℝ}
    (Q : JetKernelTreeNormParameters) (R : ℝ) (hR : 0 < R) (hR₂ : R ≤ Real.sqrt 2) :
    let P := coefficientRgPretrimParameters { Q with ρ := Q.ρ * R, rho_pos := mul_pos Q.rho_pos hR }
    ∃ L : JetKernelFiniteInputSpace p Q →L[ℂ] JetKernelTreeFullSpace p P,
      ∀ V, (L V).val = V.val := by
  intro P
  have hmass (K : JetKernelFiniteInputSpace p Q) :
      K.val.normAt P.κ P.ρ P.s ≤ 4 * K.val.normAt Q.κ Q.ρ Q.s := by
    change K.val.normAt (Real.sqrt 2 * Q.κ) (Q.ρ * R) (Q.s / 2) ≤ _
    rw [← JetKernel.pretrimNorm_eq_normAt_sqrt_two]
    exact carry_pretrimNorm_le p K.val _ _ _ R Q.rho_pos.le Q.scale_pos hR.le hR₂
  let L : JetKernelFiniteInputSpace p Q →ₗ[ℂ] JetKernelTreeFullSpace p P :=
    { toFun := fun K => ⟨K.val, (hmass K).trans_lt (ENNReal.mul_lt_top (by norm_num) K.property)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨L.mkContinuous 4 (fun K => ?_), fun _ => rfl⟩
  change (K.val.normAt P.κ P.ρ P.s).toReal ≤ 4 * (K.val.normAt Q.κ Q.ρ Q.s).toReal
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) K.property.ne) (hmass K)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using h

/-- The next field conversion maps a trimmed child with a degree reserve
continuously into the prepared input chart. -/
theorem exists_continuousPencilNormalize {p : Fin 2 → ℝ × ℝ}
    (Q : JetKernelTreeNormParameters) (ζ : ℂ) (R : ℝ)
    (hR : 1 ≤ R) (hζ : ‖ζ⁻¹‖ ≤ R) :
    let P : JetKernelTreeNormParameters :=
      { Q with ρ := Q.ρ * R, rho_pos := mul_pos Q.rho_pos (zero_lt_one.trans_le hR) }
    ∃ L : JetKernelTreeFullSpace p P →L[ℂ] JetKernelFiniteInputSpace p Q,
      ∀ V, (L V).val = V.val.normalize ζ := by
  intro P
  have hm (V : JetKernelTreeFullSpace p P) :
      (V.val.normalize ζ).normAt Q.κ Q.ρ Q.s ≤ V.val.normAt P.κ P.ρ P.s :=
    normalize_normAt_le_of_degree_reserve V.val ζ Q.rho_pos.le Q.scale_pos.le hR hζ
  let A := jetKernelNormalizeLinear p ζ
  let L : JetKernelTreeFullSpace p P →ₗ[ℂ] JetKernelFiniteInputSpace p Q :=
    { toFun := fun V => ⟨A V.val, (hm V).trans_lt V.property⟩
      map_add' := fun V W => Subtype.ext (A.map_add V.val W.val)
      map_smul' := fun c V => Subtype.ext (A.map_smul c V.val) }
  refine ⟨L.mkContinuous 1 (fun V => ?_), fun _ => rfl⟩
  change ((V.val.normalize ζ).normAt Q.κ Q.ρ Q.s).toReal ≤
    1 * (V.val.normAt P.κ P.ρ P.s).toReal
  rw [one_mul]
  exact ENNReal.toReal_mono V.property.ne (hm V)

end TiltedIsing.Impl.RG.Packet3
