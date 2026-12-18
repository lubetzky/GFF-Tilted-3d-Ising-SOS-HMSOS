-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalColour
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import all TiltedIsing.Impl.RG.TorusFirstStepSingularTwistPartial
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourCoordinates
import Mathlib.Tactic

/-! # Terminal scalar, diagonal quadratic coefficients and connected quartic -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG Lozenge
open scoped FirstSourceGaussianBanach

private theorem lastMode_pair₀_monomial :
    pair (n := 2) 0 0 = monomialBasis 2 ({0, 2} : Finset (Fin 4)) := by
  have hs : ({0, 2} : Finset (Fin 4)).sort (· ≤ ·) = [0, 2] := by
    apply ({0, 2} : Finset (Fin 4)).sortedLT_sort.eq_of_mem_iff
    · decide
    · simp
  rw [monomialBasis_sort, hs]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Pi.basisFun_apply]
  rfl

private theorem lastMode_pair₁_monomial :
    pair (n := 2) 1 1 = monomialBasis 2 ({1, 3} : Finset (Fin 4)) := by
  have hs : ({1, 3} : Finset (Fin 4)).sort (· ≤ ·) = [1, 3] := by
    apply ({1, 3} : Finset (Fin 4)).sortedLT_sort.eq_of_mem_iff
    · decide
    · simp
  rw [monomialBasis_sort, hs]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Pi.basisFun_apply]
  rfl

private theorem lastMode_pair_product_monomial :
    pair (n := 2) 0 0 * pair 1 1 = -(monomialBasis 2 Finset.univ) := by
  have h := prod_pairs_eq_wedges 2 2 blackVector whiteVector
  rw [wedges_eq_monomialBasis 2] at h
  simpa [List.ofFn_succ, pair, psiB, psiW, blackVector, whiteVector,
    pairNormalization] using h

private theorem lastMode_selectedPolynomial_shape
    (Q : Algebra 2) (hColour : ExteriorAlgebra.map (lastModeColourScale 2 2) Q = Q)
    (h₀₁ : (monomialBasis 2).coord {0, 3} Q = 0)
    (h₁₀ : (monomialBasis 2).coord {1, 2} Q = 0) :
    Q = grassmannScalarPart 2 Q • 1 + (monomialBasis 2).coord {0, 2} Q • pair 0 0 +
      (monomialBasis 2).coord {1, 3} Q • pair 1 1 -
      (monomialBasis 2).coord Finset.univ Q • (pair 0 0 * pair 1 1) := by
  classical
  let a (i : Fin 4) : ℝ := if i.val < 2 then 2 else 2⁻¹
  have ha : lastModeColourScale 2 2 = gaussianDiagonalScale (n := 2) (fun i => (a i : ℂ)) := by
    have hscale (j : Fin 4) :
        gaussianDiagonalScale (n := 2) (fun i => (a i : ℂ)) ((Pi.basisFun ℂ (Fin 4)) j) =
          (a j : ℂ) • (Pi.basisFun ℂ (Fin 4)) j := by
      funext i
      by_cases hi : i = j <;> simp [gaussianDiagonalScale, Pi.basisFun_apply, hi]
    apply (Pi.basisFun ℂ (Fin 4)).ext
    intro j
    rw [hscale]
    obtain ⟨i | i, rfl⟩ := (colorSumEquiv 2).surjective j
    · rw [Pi.basisFun_apply, colorSumEquiv_inl]
      change lastModeColourScale 2 2 (blackVector i) = (a (colorSumEquiv 2 (Sum.inl i)) : ℂ) • blackVector i
      have he : a (colorSumEquiv 2 (Sum.inl i)) = 2 := by
        apply ite_eq_left
        rw [colorSumEquiv_inl]
        exact i.isLt
      norm_num [lastModeColourScale, he]
    · rw [Pi.basisFun_apply, colorSumEquiv_inr]
      change lastModeColourScale 2 2 (whiteVector i) = (a (colorSumEquiv 2 (Sum.inr i)) : ℂ) • whiteVector i
      have he : a (colorSumEquiv 2 (Sum.inr i)) = 2⁻¹ := by
        apply ite_eq_right
        rw [colorSumEquiv_inr]
        change ¬ 2 + i.val < 2
        omega
      norm_num [lastModeColourScale, he]
  rw [ha] at hColour
  have hclass : ∀ U : Finset (Fin 4),
      U = ∅ ∨ U = {0, 2} ∨ U = {1, 3} ∨ U = Finset.univ ∨ U = {0, 3} ∨ U = {1, 2} ∨
      (U.filter fun i => i.val < 2).card ≠ (U.filter fun i => ¬ i.val < 2).card := by
    decide
  have hvanish (U : Finset (Fin 4))
      (hU : (U.filter fun i => i.val < 2).card ≠ (U.filter fun i => ¬ i.val < 2).card) :
      (monomialBasis 2).coord U Q = 0 := by
    have h := congrArg ((monomialBasis 2).coord U) hColour
    rw [initialEndpoint_diagonal_coordinate] at h
    have hu : (∏ i ∈ U, (a i : ℂ)) ≠ 1 := by
      intro he
      have hr : (∏ i ∈ U, a i) = 1 := by exact_mod_cast he
      unfold a at hr
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, inv_pow, ← div_eq_mul_inv,
        div_eq_one_iff_eq (by positivity)] at hr
      exact hU ((pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)) hr)
    exact (mul_eq_zero.mp (show ((∏ i ∈ U, (a i : ℂ)) - 1) *
        (monomialBasis 2).coord U Q = 0 by rw [sub_mul, one_mul, h, sub_self])).resolve_left
      (sub_ne_zero.mpr hu)
  rw [lastMode_pair_product_monomial, lastMode_pair₀_monomial, lastMode_pair₁_monomial,
    ← monomialBasis_empty, smul_neg, sub_neg_eq_add]
  apply (monomialBasis 2).repr.injective
  ext U
  change (monomialBasis 2).coord U Q = _
  rcases hclass U with h | h | h | h | h | h | h
  all_goals first
    | subst U
      simp (disch := decide) [grassmannScalarPart, Module.Basis.coord_apply,
        Module.Basis.repr_self, h₀₁, h₁₀]
    | have hne : U ≠ ∅ ∧ U ≠ {0, 2} ∧ U ≠ {1, 3} ∧ U ≠ Finset.univ := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          intro he <;> subst U <;> apply h <;> decide
      simp [hvanish U h, Module.Basis.coord_apply, Module.Basis.repr_self,
        hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]

set_option backward.isDefEq.respectTransparency false in
/-- The terminal four-field partition has only the scalar, two diagonal
quadratics and the oriented quartic. Colour charge and physical
translations remove every other coefficient (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.terminalChart_polynomial_eq_scalar_add_pairs
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (ω : Fin S.discarded → Fin 2) (p : Fin 2 → ℝ × ℝ)
    (hθ : ∀ x, ‖(torusFirstStepOrientationCharacter y)⁻¹ x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)) (hU : WitnessGridChartBalanced U)
    (g : Fin d → ℂ) (c : ℂ) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let X := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U
    let sel := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘
      Fin.natAdd S.discarded
    let Q := finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id
      (c • lastModeGridRestriction sel) (IsNilpotent.exp X)
    Q = grassmannScalarPart 2 Q • 1 + (monomialBasis 2).coord {0, 2} Q • pair 0 0 +
      (monomialBasis 2).coord {1, 3} Q • pair 1 1 -
      (monomialBasis 2).coord Finset.univ Q • (pair 0 0 * pair 1 1) := by
  intro Γ τ X sel Q
  let e : Fin 2 ↪ Fin d := ⟨sel,
    grid.symm.injective.comp ((S.terminalGridEmbedding ω (Function.Embedding.refl _)).injective.comp
      (Fin.natAdd_injective 2 S.discarded))⟩
  apply lastMode_selectedPolynomial_shape
  · exact lastMode_terminalChart_map_colourScale Γ p τ grid κ ρ s hρ hs U hU _ e c 2 (by norm_num)
  · exact S.terminalChart_offDiagonal_coordinate_eq_zero ω p hθ grid κ ρ s hρ hs U hU g c 0 1
      (by decide)
  · exact S.terminalChart_offDiagonal_coordinate_eq_zero ω p hθ grid κ ρ s hρ hs U hU g c 1 0
      (by decide)

end TiltedIsing.Impl.Transfer
