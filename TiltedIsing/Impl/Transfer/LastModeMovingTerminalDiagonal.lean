-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalTranslation
public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalSelectedAndDiscarded
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourCoordinates
import TiltedIsing.Impl.Grassmann.Relabel
import TiltedIsing.Impl.RG.TorusFirstTreesGaussianConvolution

/-! # Absence of mixed-momentum quadratic terms in the terminal polynomial -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG Lozenge

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The terminal balanced chart cannot produce a mixed black–white
quadratic between two selected modes with distinct physical characters.
The vanishing holds before division by the vacuum coefficient
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_terminalChart_offDiagonal_coordinate_eq_zero
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U)
    (g : Fin d → ℂ) (e : Fin 2 ↪ Fin d) (c : ℂ)
    (b w : Fin 2) (hchar : (grid (e b)).2 ≠ (grid (e w)).2) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let X := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U
    let P := finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id
      (c • lastModeGridRestriction e) (IsNilpotent.exp X)
    let legs := {colorSumEquiv 2 (Sum.inl b), colorSumEquiv 2 (Sum.inr w)}
    (monomialBasis 2).coord legs P = 0 := by
  classical
  intro τ X P legs
  obtain ⟨x, hx⟩ : ∃ x : Q[Γ], (grid (e b)).2 x ≠ (grid (e w)).2 x := by
    by_contra! he
    exact hchar (DFunLike.ext _ _ he)
  let a (i : Fin (2 * 2)) := Sum.elim (fun v => (grid (e v)).2 x)
    (fun v => ((grid (e v)).2 x)⁻¹) ((colorSumEquiv 2).symm i)
  have hscale (j : Fin (2 * 2)) :
      gaussianDiagonalScale a ((Pi.basisFun ℂ (Fin (2 * 2))) j) =
        a j • (Pi.basisFun ℂ (Fin (2 * 2))) j := by
    funext i
    by_cases hi : i = j <;> simp [gaussianDiagonalScale, Pi.basisFun_apply, hi]
  have hmap : lastMode_selectedTranslation Γ grid e x = gaussianDiagonalScale a := by
    apply (Pi.basisFun ℂ (Fin (2 * 2))).ext
    intro j
    rw [hscale]
    obtain ⟨i | i, rfl⟩ := (colorSumEquiv 2).surjective j
    · have h : ((Pi.basisFun ℂ (Fin (2 * 2))) (colorSumEquiv 2 (Sum.inl i))) =
          blackVector i := by rw [Pi.basisFun_apply, colorSumEquiv_inl]; rfl
      rw [h, lastMode_selectedTranslation, firstStepGaussianLinearGeneratorMap_black]
      simp [a]
    · have h : ((Pi.basisFun ℂ (Fin (2 * 2))) (colorSumEquiv 2 (Sum.inr i))) =
          whiteVector i := by rw [Pi.basisFun_apply, colorSumEquiv_inr]; rfl
      rw [h, lastMode_selectedTranslation, firstStepGaussianLinearGeneratorMap_white]
      simp [a]
  have hfix := lastMode_terminalChart_map_translation Γ p θ hθ grid κ ρ s hρ hs U hU g e c x
  change ExteriorAlgebra.map (lastMode_selectedTranslation Γ grid e x) P = P at hfix
  rw [hmap] at hfix
  have hprod : ∏ j ∈ legs, a j = (grid (e b)).2 x * ((grid (e w)).2 x)⁻¹ := by
    have hne : colorSumEquiv 2 (Sum.inl b) ≠ colorSumEquiv 2 (Sum.inr w) := by
      intro he
      exact Sum.inl_ne_inr ((colorSumEquiv 2).injective he)
    simp [legs, Finset.prod_insert, hne, a]
  have hn : (grid (e w)).2 x ≠ 0 := ((grid (e w)).2.val_isUnit x).ne_zero
  have hne : (∏ j ∈ legs, a j) ≠ 1 := by
    rw [hprod, ← div_eq_mul_inv]
    exact fun h => hx ((div_eq_one_iff_eq hn).mp h)
  have he := congrArg ((monomialBasis 2).coord legs) hfix
  rw [initialEndpoint_diagonal_coordinate] at he
  exact (mul_eq_zero.mp (show
    ((∏ j ∈ legs, a j) - 1) * (monomialBasis 2).coord legs P = 0 by
      rw [sub_mul, one_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr hne)

/-- On the actual stopped mode pair the characters differ because the
selected physical Fourier indices differ. This gives the two vanishing
off-diagonal coefficients of the canonical terminal readout
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.terminalChart_offDiagonal_coordinate_eq_zero
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (ω : Fin S.discarded → Fin 2) (p : Fin 2 → ℝ × ℝ)
    (hθ : ∀ x, ‖(torusFirstStepOrientationCharacter y)⁻¹ x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)) (hU : WitnessGridChartBalanced U)
    (g : Fin d → ℂ) (c : ℂ) (b w : Fin 2) (hbw : b ≠ w) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let X := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U
    let sel := grid.symm ∘ S.terminalGridEmbedding ω (Function.Embedding.refl _) ∘
      Fin.natAdd S.discarded
    let P := finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id
      (c • lastModeGridRestriction sel) (IsNilpotent.exp X)
    let legs := {colorSumEquiv 2 (Sum.inl b), colorSumEquiv 2 (Sum.inr w)}
    (monomialBasis 2).coord legs P = 0 := by
  intro Γ τ X sel P legs
  let e : Fin 2 ↪ Fin d :=
    ⟨sel, grid.symm.injective.comp ((S.terminalGridEmbedding ω (Function.Embedding.refl _)).injective.comp
      (Fin.natAdd_injective 2 S.discarded))⟩
  have he : (grid (e b)).2 ≠ (grid (e w)).2 := by
    intro h
    change (grid (sel b)).2 = (grid (sel w)).2 at h
    dsimp only [sel, Function.comp_apply] at h
    rw [grid.apply_symm_apply, grid.apply_symm_apply, S.terminalGridEmbedding_natAdd,
      S.terminalGridEmbedding_natAdd] at h
    change (((torusFirstStepCharacterModeIndex T).symm
        (S.order (Fin.natAdd S.discarded b)).val)⁻¹) =
      (((torusFirstStepCharacterModeIndex T).symm
        (S.order (Fin.natAdd S.discarded w)).val)⁻¹) at h
    exact hbw (Fin.natAdd_injective 2 S.discarded (S.order.injective
      (Subtype.ext ((torusFirstStepCharacterModeIndex T).symm.injective (inv_injective h)))))
  exact lastMode_terminalChart_offDiagonal_coordinate_eq_zero Γ p
    (torusFirstStepOrientationCharacter y)⁻¹ hθ grid κ ρ s hρ hs U hU g e c b w he

end TiltedIsing.Impl.Transfer
