-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCanonicalReciprocalRectangles
public import TiltedIsing.Impl.RG.DefsAdmissible
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! # Centered cells for the actual skew reciprocal lattice -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Metric Set
open scoped Function

/-- The dual coordinate map `Bᵀ` associated with the
actual period basis. Its inverse is the transpose of the inverse
stored in that basis. -/
@[expose] noncomputable def coefficientRgPeriodPairing (B : RGPeriodBasis) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (show (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) from
    { toFun := fun p => (p.1 * B.a + p.2 * B.c, p.1 * B.b + p.2 * B.d)
      invFun := fun q => (q.1 * B.i₁₁ + q.2 * B.i₂₁, q.1 * B.i₁₂ + q.2 * B.i₂₂)
      left_inv := fun p => by
        apply Prod.ext
        · dsimp
          linear_combination p.1 * B.left₁₁ + p.2 * B.left₂₁
        · dsimp
          linear_combination p.1 * B.left₁₂ + p.2 * B.left₂₂
      right_inv := fun q => by
        apply Prod.ext
        · dsimp
          linear_combination q.1 * B.right₁₁ + q.2 * B.right₂₁
        · dsimp
          linear_combination q.1 * B.right₁₂ + q.2 * B.right₂₂
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun a p => by ext <;> simp [smul_eq_mul] <;> ring }).toContinuousLinearEquiv

/-- A reciprocal cell centered at `p` in physical coordinates. Its
edges follow the columns of `(B⁻¹)ᵀ`. -/
@[expose] def coefficientRgReciprocalCell (B : RGPeriodBasis) (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  coefficientRgPeriodPairing B ⁻¹'
    coefficientRgReciprocalRectangle (2 * Real.pi) (2 * Real.pi) (coefficientRgPeriodPairing B p)

theorem coefficientRgReciprocalCell_dist_le (B : RGPeriodBasis) {p x : ℝ × ℝ}
    (hx : x ∈ coefficientRgReciprocalCell B p) :
    dist x p ≤ ‖(coefficientRgPeriodPairing B).symm.toContinuousLinearMap‖ * Real.pi := by
  let U := coefficientRgPeriodPairing B
  have hrect := coefficientRgReciprocalRectangle_dist_le (c := U p) (x := U x) hx
  rw [max_self] at hrect
  have hdist : ‖U x - U p‖ ≤ Real.pi := by
    rw [← dist_eq_norm]
    linarith
  rw [dist_eq_norm, ← U.symm_apply_apply x, ← U.symm_apply_apply p, ← map_sub]
  exact (U.symm.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))

theorem coefficientRgReciprocalCell_reflect (B : RGPeriodBasis) (p x : ℝ × ℝ) :
    p + (-x) ∈ coefficientRgReciprocalCell B p ↔ p + x ∈ coefficientRgReciprocalCell B p := by
  simpa only [coefficientRgReciprocalCell, mem_preimage, map_add, map_neg] using
    coefficientRgReciprocalRectangle_reflect (2 * Real.pi) (2 * Real.pi)
      (coefficientRgPeriodPairing B p) (coefficientRgPeriodPairing B x)

/-- Centered reciprocal cells for the actual shifted quotient characters
in a period basis. Two distinct characters differ by a nonzero integer
multiple of `2π` in at least one dual coordinate. This proof uses
null overlap in physical Lebesgue measure and allows oblique periods
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem coefficientRgReciprocalCell_pairwise (B : RGPeriodBasis)
    [Fintype ((ℤ × ℤ) ⧸ rgPeriodLattice B)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1) (origin : ℝ × ℝ) :
    Pairwise (AEDisjoint volume on fun χ : AddChar ((ℤ × ℤ) ⧸ rgPeriodLattice B) ℂ =>
      coefficientRgReciprocalCell B
        (infraredCharacterMomentum (infraredShiftedCharacter (rgPeriodLattice B) τ χ) - origin)) := by
  intro χ ψ hne
  let Γ := rgPeriodLattice B
  let U := coefficientRgPeriodPairing B
  let q (η : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) :=
    infraredCharacterMomentum (infraredShiftedCharacter Γ τ η)
  let γ₁ : Γ := ⟨(B.a, B.c), AddSubgroup.subset_closure ⟨0, by simp⟩⟩
  let γ₂ : Γ := ⟨(B.b, B.d), AddSubgroup.subset_closure ⟨1, by simp⟩⟩
  obtain ⟨k, hk⟩ := infraredTorus_character_resonance Γ τ hτ χ ψ γ₁
  obtain ⟨l, hl⟩ := infraredTorus_character_resonance Γ τ hτ χ ψ γ₂
  have hk' : (U (q χ)).1 - (U (q ψ)).1 = (2 * Real.pi) * k := by
    change (q χ).1 * B.a + (q χ).2 * B.c - ((q ψ).1 * B.a + (q ψ).2 * B.c) = _
    change (q χ).1 * B.a + (q χ).2 * B.c =
      ((q ψ).1 * B.a + (q ψ).2 * B.c) + 2 * Real.pi * k at hk
    linarith
  have hl' : (U (q χ)).2 - (U (q ψ)).2 = (2 * Real.pi) * l := by
    change (q χ).1 * B.b + (q χ).2 * B.d - ((q ψ).1 * B.b + (q ψ).2 * B.d) = _
    change (q χ).1 * B.b + (q χ).2 * B.d =
      ((q ψ).1 * B.b + (q ψ).2 * B.d) + 2 * Real.pi * l at hl
    linarith
  have hlabels : k ≠ 0 ∨ l ≠ 0 := by
    by_contra! hz
    apply hne (infraredShiftedCharacter_momentum_injective Γ τ hτ (U.injective ?_))
    apply Prod.ext
    · exact sub_eq_zero.mp (by simpa [hz.1] using hk')
    · exact sub_eq_zero.mp (by simpa [hz.2] using hl')
  let A (η : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) :=
    coefficientRgReciprocalRectangle (2 * Real.pi) (2 * Real.pi) (U (q η - origin))
  have hd : AEDisjoint volume (A χ) (A ψ) := by
    apply coefficientRgReciprocalRectangle_aedisjoint
    simp only [map_sub, Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right]
    rcases hlabels with hk0 | hl0
    · left
      rw [hk', abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hkabs : (1 : ℝ) ≤ |(k : ℝ)| := by
        exact_mod_cast (show (1 : ℤ) ≤ |k| from Int.add_one_le_iff.mpr (abs_pos.mpr hk0))
      exact le_mul_of_one_le_right (by positivity) hkabs
    · right
      rw [hl', abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hlabs : (1 : ℝ) ≤ |(l : ℝ)| := by
        exact_mod_cast (show (1 : ℤ) ≤ |l| from Int.add_one_le_iff.mpr (abs_pos.mpr hl0))
      exact le_mul_of_one_le_right (by positivity) hlabs
  change (volume : Measure (ℝ × ℝ)) (U ⁻¹' (A χ ∩ A ψ)) = 0
  rw [Measure.addHaar_preimage_continuousLinearEquiv, hd.eq, mul_zero]

/-- Every reciprocal cell has the same physical area. The determinant
scales the fixed dual cell area, with no dependence on the shift. -/
theorem coefficientRgReciprocalCell_measureReal (B : RGPeriodBasis) (p : ℝ × ℝ) :
    volume.real (coefficientRgReciprocalCell B p) =
      |LinearMap.det ((coefficientRgPeriodPairing B).symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| *
        (2 * Real.pi) ^ 2 := by
  rw [Measure.real, coefficientRgReciprocalCell, Measure.addHaar_preimage_continuousLinearEquiv,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  change _ * volume.real (coefficientRgReciprocalRectangle (2 * Real.pi) (2 * Real.pi)
    (coefficientRgPeriodPairing B p)) = _
  rw [coefficientRgReciprocalRectangle_measureReal (by positivity) (by positivity), pow_two]

/-- In physical coordinates the centered reciprocal cell is compact. -/
theorem coefficientRgReciprocalCell_isCompact (B : RGPeriodBasis) (p : ℝ × ℝ) :
    IsCompact (coefficientRgReciprocalCell B p) := by
  let U := coefficientRgPeriodPairing B
  simpa only [coefficientRgReciprocalCell, ContinuousLinearEquiv.image_eq_preimage_symm,
    ContinuousLinearEquiv.symm_symm, U] using
    (coefficientRgReciprocalRectangle_isCompact _ _ (U p)).image U.symm.continuous

end TiltedIsing.Impl.RG
