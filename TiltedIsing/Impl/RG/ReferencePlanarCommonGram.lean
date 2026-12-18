-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarGramNormalize
public import TiltedIsing.Impl.RG.ReferenceIRShellBounds
import Mathlib.Tactic

/-! # Common Gram normalization for torus and planar shells

Both actual shell covariances admit unit Gram vectors with the same positive
scale factor, uniformly in the torus side and ultraviolet carrier.
-/

public section
open MeasureTheory
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- The actual torus and planar occurrence covariances have a common Gram
scale; their Gram spaces may differ. -/
theorem referencePlanar_torus_common_unit_gram :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
      ∀ (M : ℕ) (j : ℤ), ∀ (m : ℕ)
      (χ ψ : Fin m → Bool) (x y : Fin m → ℝ × ℝ),
      let ρ := infraredDiscreteMomentumMeasure (referenceUV_shellActive L hL M j)
        (fun k => referenceDensityShellMomentum L k.1) (L^2)⁻¹
      let HT := PiLp 2 (fun _ : Bool => Lp ℂ 2 ρ)
      let HP := PiLp 2 (fun _ : Bool => Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
      ∃ UT VT : Fin m → HT, ∃ UP VP : Fin m → HP,
        (∀ i, ‖UT i‖ ≤ 1) ∧ (∀ i, ‖VT i‖ ≤ 1) ∧
        (∀ i, ‖UP i‖ ≤ 1) ∧ (∀ i, ‖VP i‖ ≤ 1) ∧
        (∀ i k, referenceUV_torusOccurrenceCovariance L hL M (j-1) 1 χ ψ x y i k =
          ((C * (2 : ℝ)^j : ℝ) : ℂ) * ⟪UT i, VT k⟫_ℂ) ∧
        (∀ i k, (if χ i = ψ k then
          -shellInverseFourierInterpolation (referenceDensityShellProfilePropagator j (χ i))
            (-(x i - y k)) else 0) =
          ((C * (2 : ℝ)^j : ℝ) : ℂ) * ⟪UP i, VP k⟫_ℂ) := by
  obtain ⟨D, hD, hp⟩ := referencePlanar_shellOccurrence_uniform_gram
  let C := max 1000 D
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro L hL hL₁ M j m χ ψ x y ρ HT HP
  obtain ⟨U, V, huv, hu, hv⟩ := referenceIR_torusShellOccurrence_gram L hL hL₁ M j χ ψ x y
  obtain ⟨A, B, hab, ha, hb⟩ := hp j m χ ψ x y
  have hz : 0 < (2 : ℝ)^j := by positivity
  have hr : 0 < C * (2 : ℝ)^j := mul_pos hC hz
  have ht : Real.sqrt (1000 * (2 : ℝ)^j) ≤ Real.sqrt (C * (2 : ℝ)^j) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_max_left _ _) hz.le)
  have hd : Real.sqrt (D * (2 : ℝ)^j) ≤ Real.sqrt (C * (2 : ℝ)^j) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_max_right _ _) hz.le)
  obtain ⟨U', V', hu', hv', huv'⟩ := referencePlanar_gram_normalize U V
    (Real.sqrt (C * (2 : ℝ)^j)) (Real.sqrt_pos.2 hr)
    (fun i => (hu i).trans ht) (fun i => (hv i).trans ht)
  obtain ⟨A', B', ha', hb', hab'⟩ := referencePlanar_gram_normalize A B
    (Real.sqrt (C * (2 : ℝ)^j)) (Real.sqrt_pos.2 hr)
    (fun i => (ha i).trans hd) (fun i => (hb i).trans hd)
  refine ⟨U', V', A', B', hu', hv', ha', hb', ?_, ?_⟩
  · intro i k
    rw [huv]
    simp only [Matrix.of_apply, huv', ← Complex.ofReal_pow, Real.sq_sqrt hr.le]
  · intro i k
    rw [hab, hab', ← Complex.ofReal_pow, Real.sq_sqrt hr.le]

end TiltedIsing.Impl.RG
