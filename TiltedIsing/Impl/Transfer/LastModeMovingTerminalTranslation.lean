-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingChartTranslation
public import TiltedIsing.Impl.Transfer.LastModeMovingGridCorrection
import TiltedIsing.Impl.Grassmann.Relabel
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSelectedCumulant
import TiltedIsing.Impl.RG.TorusFirstTreesGaussianConvolution

/-! # Translation on the surviving fields after the last Gaussian contraction -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Fourier translation on the selected pair of modes, ordered by the
same inclusion as the two-field output (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] noncomputable def lastMode_selectedTranslation
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (e : Fin 2 → Fin d) (x : Q[Γ]) :
    GeneratorSpace 2 →ₗ[ℂ] GeneratorSpace 2 :=
  firstStepGaussianLinearGeneratorMap (fun i j => if i = j then (grid (e i)).2 x else 0)
    (fun i j => if i = j then ((grid (e i)).2 x)⁻¹ else 0)

/-- The diagonal Gaussian contraction of the actual balanced terminal
chart preserves translations on its two selected fields. A discarded
contraction pairs opposite charges of the same mode
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_terminalChart_map_translation
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U)
    (g : Fin d → ℂ) (e : Fin 2 ↪ Fin d) (c : ℂ) (x : Q[Γ]) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let X := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U
    let P := finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id
      (c • lastModeGridRestriction e) (IsNilpotent.exp X)
    ExteriorAlgebra.map (lastMode_selectedTranslation Γ grid e x) P = P := by
  classical
  intro τ X P
  let B (i j : Fin d) := if i = j then (grid i).2 x else 0
  let W (i j : Fin d) := if i = j then ((grid i).2 x)⁻¹ else 0
  let T := lastMode_gridTranslation Γ grid x
  let T₂ := lastMode_selectedTranslation Γ grid e x
  let R := c • lastModeGridRestriction e
  let I : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := LinearMap.id
  have hcov : (Matrix.of fun i j => ∑ a, ∑ b, B i a * Matrix.diagonal g a b * W j b) =
      Matrix.diagonal g := by
    ext i j
    have hnon : (grid i).2 x ≠ 0 := ((grid i).2.val_isUnit x).ne_zero
    by_cases he : i = j
    · subst j
      simp [B, W, Matrix.diagonal_apply, ite_mul, mul_ite, hnon, mul_assoc, mul_left_comm]
    · simp [B, W, Matrix.diagonal_apply, ite_mul, mul_ite, he]
  have hR : T₂.comp R = R.comp T := by
    apply (Pi.basisFun ℂ (Fin (2 * d))).ext
    intro j
    obtain ⟨i | i, rfl⟩ := (colorSumEquiv d).surjective j
    · rw [Pi.basisFun_apply, colorSumEquiv_inl]
      change T₂ (R (blackVector i)) = R (T (blackVector i))
      by_cases hi : i ∈ Set.range e
      · obtain ⟨k, rfl⟩ := hi
        simp [T₂, R, T, lastMode_selectedTranslation, lastModeGridRestriction,
          lastMode_gridTranslation, e.injective.eq_iff, eq_comm, smul_smul, mul_comm]
      · have hn (k : Fin 2) : i ≠ e k := fun h => hi ⟨k, h.symm⟩
        simp [R, T, lastModeGridRestriction, lastMode_gridTranslation, hn, eq_comm]
    · rw [Pi.basisFun_apply, colorSumEquiv_inr]
      change T₂ (R (whiteVector i)) = R (T (whiteVector i))
      by_cases hi : i ∈ Set.range e
      · obtain ⟨k, rfl⟩ := hi
        simp [T₂, R, T, lastMode_selectedTranslation, lastModeGridRestriction,
          lastMode_gridTranslation, e.injective.eq_iff, eq_comm, smul_smul, mul_comm]
      · have hn (k : Fin 2) : i ≠ e k := fun h => hi ⟨k, h.symm⟩
        simp [R, T, lastModeGridRestriction, lastMode_gridTranslation, hn, eq_comm]
  have hsplit : (T.prodMap T₂).comp (I.prod R) = (I.prod R).comp T := by
    apply LinearMap.ext
    intro v
    exact Prod.ext rfl (LinearMap.congr_fun hR v)
  have hX : ExteriorAlgebra.map T X = X :=
    lastMode_gridChartPolynomial_map_translation Γ p θ hθ grid κ ρ s hρ hs U hU x
  have hn : IsNilpotent X := (witnessGridChartPolynomial_even_nilpotent Γ p τ grid κ ρ s hρ hs U hU).2
  have h := externalCovarianceFunctional_colourLinear_naturality (Matrix.diagonal g) B W T₂
    (ExteriorAlgebra.map (I.prod R) (IsNilpotent.exp X))
  rw [hcov] at h
  change externalCovarianceFunctional (Matrix.diagonal g)
      (ExteriorAlgebra.map (T.prodMap T₂) (ExteriorAlgebra.map (I.prod R) (IsNilpotent.exp X))) =
    ExteriorAlgebra.map T₂ P at h
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hsplit,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, IsNilpotent.map_exp hn, hX] at h
  exact h.symm

end TiltedIsing.Impl.Transfer
