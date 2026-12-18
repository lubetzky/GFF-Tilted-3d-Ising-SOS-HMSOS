-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalDiagonal
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSelectedCumulant
import Mathlib.Tactic

/-! # Colour symmetry of the selected terminal polynomial -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The global colour scaling multiplies the black fields by (u) and
the white fields by its inverse. -/
@[expose] noncomputable def lastModeColourScale (d : ℕ) (u : ℂ) :
    GeneratorSpace d →ₗ[ℂ] GeneratorSpace d :=
  firstStepGaussianLinearGeneratorMap
    (fun i j => if i = j then u else 0) (fun i j => if i = j then u⁻¹ else 0)

private theorem lastMode_colourScale_gridField
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (l : Fin 4) (χ : AddChar Q[Γ] ℂ) (u : ℂ) :
    lastModeColourScale d u (finiteVolumeBBFGridField Γ grid l χ) =
      (if l.val % 2 = 0 then u else u⁻¹) • finiteVolumeBBFGridField Γ grid l χ := by
  classical
  by_cases hl : l.val % 2 = 0 <;>
    simp [lastModeColourScale, finiteVolumeBBFGridField, hl, smul_smul, mul_comm]

private theorem lastMode_gridChartPolynomial_map_colourScale
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (p : Fin 2 → ℝ × ℝ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U) (u : ℂ) (hu : u ≠ 0) :
    let X := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U
    ExteriorAlgebra.map (lastModeColourScale d u) X = X := by
  classical
  intro X
  have hbal := (witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs U).mp hU
  dsimp only [X, finiteVolumeBBFGridChartPolynomial, finiteVolumeJetRowPolynomial]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · by_cases ha : InfraredBalancedLabels (fun i => (a i).1)
    · let c (i : Fin (n + 2)) : ℂ := if (a i).1.val % 2 = 0 then u else u⁻¹
      let v i := finiteVolumeBBFGridField Γ grid (a i).1 (a i).2
      have hprod : ∏ i, c i = 1 := by
        have he : (Finset.univ.filter fun i => ¬ (a i).1.val % 2 = 0) =
            Finset.univ.filter fun i => (a i).1.val % 2 = 1 := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        unfold c
        rw [Finset.prod_ite, he, Finset.prod_const, Finset.prod_const]
        change (Finset.univ.filter fun i => (a i).1.val % 2 = 0).card =
          (Finset.univ.filter fun i => (a i).1.val % 2 = 1).card at ha
        rw [ha, ← mul_pow, mul_inv_cancel₀ hu, one_pow]
      simp only [map_smul, ExteriorAlgebra.map_apply_ιMulti, Function.comp_def,
        lastMode_colourScale_gridField]
      have hm : ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => c i • v i) =
          (∏ i, c i) • ExteriorAlgebra.ιMulti ℂ (n + 2) v :=
        (ExteriorAlgebra.ιMulti ℂ (n + 2)).toMultilinearMap.map_smul_univ c v
      change _ • ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => c i • v i) =
        _ • ExteriorAlgebra.ιMulti ℂ (n + 2) v
      rw [hm, hprod, one_smul]
    · have hz (m : Fin (n + 2) → JetMultiIndex) (x : Fin (n + 1) → Q[Γ]) :
          finiteVolumeJetChartDecode Γ κ ρ s U n (fun i => ((a i).1, m i)) x = 0 :=
        hbal n _ ha x
      simp [finiteVolumeJetRowSymbol, Function.comp_def, hz]
  · simp

set_option backward.isDefEq.respectTransparency false in
/-- Equal colour degree of the terminal chart is preserved by contraction
and by the rescaled readout in the two selected momenta
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_terminalChart_map_colourScale
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (p : Fin 2 → ℝ × ℝ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U)
    (G : Matrix (Fin d) (Fin d) ℂ) (e : Fin 2 ↪ Fin d) (c u : ℂ) (hu : u ≠ 0) :
    let X := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U
    let P := finiteVolumeShellMoment G LinearMap.id
      (c • lastModeGridRestriction e) (IsNilpotent.exp X)
    ExteriorAlgebra.map (lastModeColourScale 2 u) P = P := by
  classical
  intro X P
  let B (i j : Fin d) := if i = j then u else 0
  let W (i j : Fin d) := if i = j then u⁻¹ else 0
  let T := lastModeColourScale d u
  let T₂ := lastModeColourScale 2 u
  let R := c • lastModeGridRestriction e
  let I : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := LinearMap.id
  have hcov : (Matrix.of fun i j => ∑ a, ∑ b, B i a * G a b * W j b) = G := by
    ext i j
    simp [B, W, mul_ite, hu, mul_comm]
  have hR : T₂.comp R = R.comp T := by
    apply (Pi.basisFun ℂ (Fin (2 * d))).ext
    intro j
    obtain ⟨i | i, rfl⟩ := (colorSumEquiv d).surjective j
    · rw [Pi.basisFun_apply, colorSumEquiv_inl]
      change T₂ (R (blackVector i)) = R (T (blackVector i))
      by_cases hi : i ∈ Set.range e
      · obtain ⟨k, rfl⟩ := hi
        simp [T₂, R, T, lastModeColourScale, lastModeGridRestriction, e.injective.eq_iff,
          eq_comm, smul_smul, mul_comm]
      · have hn (k : Fin 2) : i ≠ e k := fun h => hi ⟨k, h.symm⟩
        simp [R, T, lastModeColourScale, lastModeGridRestriction, hn, eq_comm]
    · rw [Pi.basisFun_apply, colorSumEquiv_inr]
      change T₂ (R (whiteVector i)) = R (T (whiteVector i))
      by_cases hi : i ∈ Set.range e
      · obtain ⟨k, rfl⟩ := hi
        simp [T₂, R, T, lastModeColourScale, lastModeGridRestriction, e.injective.eq_iff,
          eq_comm, smul_smul, mul_comm]
      · have hn (k : Fin 2) : i ≠ e k := fun h => hi ⟨k, h.symm⟩
        simp [R, T, lastModeColourScale, lastModeGridRestriction, hn, eq_comm]
  have hsplit : (T.prodMap T₂).comp (I.prod R) = (I.prod R).comp T := by
    apply LinearMap.ext
    intro v
    exact Prod.ext rfl (LinearMap.congr_fun hR v)
  have hX : ExteriorAlgebra.map T X = X :=
    lastMode_gridChartPolynomial_map_colourScale Γ p τ grid κ ρ s hρ hs U hU u hu
  have hn : IsNilpotent X := (witnessGridChartPolynomial_even_nilpotent Γ p τ grid κ ρ s hρ hs U hU).2
  have h := externalCovarianceFunctional_colourLinear_naturality G B W T₂
    (ExteriorAlgebra.map (I.prod R) (IsNilpotent.exp X))
  rw [hcov] at h
  change externalCovarianceFunctional G
      (ExteriorAlgebra.map (T.prodMap T₂) (ExteriorAlgebra.map (I.prod R) (IsNilpotent.exp X))) =
    ExteriorAlgebra.map T₂ P at h
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hsplit,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, IsNilpotent.map_exp hn, hX] at h
  exact h.symm

end TiltedIsing.Impl.Transfer
