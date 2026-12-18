-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusBoundaryExtension
public import TiltedIsing.Impl.RG.InfraredTorusImageTranslation
import Mathlib.Tactic

/-! # Source-basis Gram bound for every unitary twist

The full-shell squared Gram clause of Corollary 5.35 [`cor:infrared-torus`]. The kernel below is the
actual image sum over the direct-period subgroup, for the boundary
character originally supplied, with no Fourier or counting hypotheses.
This is a clause helper; it is not the complete `cor:infrared-torus` node.
-/

public section
open Classical MeasureTheory
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- The actual image covariance has squared Gram norms `O(s_j)` under
exactly the upper and lower scaled basis bounds in Corollary 5.35 [`cor:infrared-torus`],
uniformly in every unitary boundary character. -/
theorem infraredTorus_basis_shell_gram
    (D : InfraredShellData) (B b cstar : ℝ) (hB : 0 ≤ B) (hb : 0 < b) (hc : 0 < cstar) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
      (P : InfraredTorusPeriodBasis Γ) (n : ℝ), 0 < n →
      (∀ x, momentumNorm (P.linear x) ≤ B * n * momentumNorm x) →
      (∀ x, b * n * momentumNorm x ≤ momentumNorm (P.linear x)) →
      ∀ (η : AddChar Γ ℂ), (∀ γ, ‖η γ‖ = 1) →
      ∀ j flavor, cstar ≤ n * infraredScale D j →
      let τ := infraredTorusBoundaryExtension P η
      let point := fun χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ =>
        infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)
      let v : ℝ := (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℝ)⁻¹
      ∃ A W : (ℤ × ℤ) → Lp ℂ 2 (infraredDiscreteMomentumMeasure Finset.univ point v),
        (∀ x y, (∑' γ : Γ, η γ * shellCovariance D j flavor (x - y + γ.val)) =
          ⟪A x, W y⟫_ℂ) ∧
        (∀ x, ‖A x‖ ^ 2 ≤ C * infraredScale D j) ∧
        (∀ y, ‖W y‖ ^ 2 ≤ C * infraredScale D j) := by
  obtain ⟨C, hC, hgram⟩ := shellCovariance_torus_image_gram_of_period_bounds D B b cstar hB hb hc
  refine ⟨C, hC, ?_⟩
  intro Γ inst P n hn hupper hlower η hη j flavor hstop τ point v
  have hτ := infraredTorusBoundaryExtension_unitary P η
  obtain ⟨A, W, hi, hA, hW⟩ := hgram Γ P.first P.second n hn
    P.pairing_injective (P.pairing_bound B n hupper) (P.separation b n hb.le hn.le hlower)
    τ hτ j flavor hstop
  refine ⟨A, W, ?_, hA, hW⟩
  intro x y
  have he := hi x y
  rw [infraredTorusImageCovariance_eq_image_sum] at he
  simpa only [τ, infraredTorusBoundaryExtension_restrict P η hη] using he

/-- Boundedly many actual frequencies remain at the stopping scale,
for every direct-period basis and every unitary boundary character.
This is the single-ball form of Corollary 5.35 [`cor:infrared-torus`]. -/
theorem infraredTorus_basis_final_modes
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (P : InfraredTorusPeriodBasis Γ) (B n r a : ℝ)
    (hB : 0 ≤ B) (hn : 0 ≤ n) (hr : 0 ≤ r) (hstop : n * r ≤ a)
    (hupper : ∀ x, momentumNorm (P.linear x) ≤ B * n * momentumNorm x)
    (η : AddChar Γ ℂ)
    (S : Finset (AddChar ((ℤ × ℤ) ⧸ Γ) ℂ))
    (hS : ∀ χ ∈ S, momentumNorm (infraredCharacterMomentum
      (infraredShiftedCharacter Γ (infraredTorusBoundaryExtension P η) χ)) ≤ r) :
    (S.card : ℝ) ≤ (B * a / Real.pi + 1) ^ 2 :=
  infraredTorus_actual_final_frequency_card Γ (infraredTorusBoundaryExtension P η)
    (infraredTorusBoundaryExtension_unitary P η) P.first P.second P.pairing_injective
    B n r a hB hn hr hstop (P.pairing_bound B n hupper) S hS

end TiltedIsing.Impl.RG
