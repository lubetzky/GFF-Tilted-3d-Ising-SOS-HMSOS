-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessGridChartProjectedHistory
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridMomentum
import TiltedIsing.Impl.RG.TorusFirstTreesGaussianConvolution

/-! # Translation invariance of the actual shifted-grid chart readout -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The Fourier action of a torus translation on the shifted-grid fields.
The inverse character on white fields is the opposite boundary charge
(Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] noncomputable def lastMode_gridTranslation
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (x : Q[Γ]) :
    GeneratorSpace d →ₗ[ℂ] GeneratorSpace d :=
  firstStepGaussianLinearGeneratorMap (fun i j => if i = j then (grid i).2 x else 0)
    (fun i j => if i = j then ((grid i).2 x)⁻¹ else 0)

/-- Each finite translation fixes the balanced chart polynomial. The
proof uses the reciprocal-momentum test in the actual chart readout,
with the common boundary twist canceled by equal colour degree
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_gridChartPolynomial_map_translation
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U) (x : Q[Γ]) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let X := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U
    ExteriorAlgebra.map (lastMode_gridTranslation Γ grid x) X = X := by
  classical
  intro τ X
  let P := lastMode_gridTranslation Γ grid x
  have hfield (l : Fin 4) (χ : AddChar Q[Γ] ℂ) :
      P (finiteVolumeBBFGridField Γ grid l χ) =
        finiteVolumeBBFCharge l χ x • finiteVolumeBBFGridField Γ grid l χ := by
    by_cases hl : l.val % 2 = 0
    · simp [P, lastMode_gridTranslation, finiteVolumeBBFGridField, finiteVolumeBBFCharge,
        hl, eq_comm, smul_smul, mul_comm]
    · simp [P, lastMode_gridTranslation, finiteVolumeBBFGridField, finiteVolumeBBFCharge,
        hl, eq_comm, AddChar.map_neg_eq_inv]
  have hbal := (witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs U).mp hU
  change ExteriorAlgebra.map P (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U) = _
  dsimp only [X, finiteVolumeBBFGridChartPolynomial, finiteVolumeJetRowPolynomial]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro a _
  split_ifs with hrec
  · by_cases hα : InfraredBalancedLabels (fun j => (a j).1)
    · have hchar := (finiteVolumeBBFGrid_product_eq_one_iff Γ p θ hθ
        (fun j => (a j).1) (fun j => (a j).2) hα).mpr hrec
      have hcharge : (∏ i, (finiteVolumeBBFCharge (a i).1 (a i).2) x) = 1 := by
        simpa only [finiteVolumeBBFCharge, AddChar.prod_apply, AddChar.one_apply] using
          congrArg (fun χ : AddChar Q[Γ] ℂ => χ x) hchar
      simp only [map_smul, ExteriorAlgebra.map_apply_ιMulti, Function.comp_def, hfield]
      let c i := finiteVolumeBBFCharge (a i).1 (a i).2 x
      let v i := finiteVolumeBBFGridField Γ grid (a i).1 (a i).2
      have hm : ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => c i • v i) =
          (∏ i, c i) • ExteriorAlgebra.ιMulti ℂ (n + 2) v :=
        (ExteriorAlgebra.ιMulti ℂ (n + 2)).toMultilinearMap.map_smul_univ c v
      change _ • ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => c i • v i) =
        _ • ExteriorAlgebra.ιMulti ℂ (n + 2) v
      rw [hm, show (∏ i, c i) = 1 from hcharge, one_smul]
    · have hz (m : Fin (n + 2) → JetMultiIndex) (y : Fin (n + 1) → Q[Γ]) :
          finiteVolumeJetChartDecode Γ κ ρ s U n (fun j => ((a j).1, m j)) y = 0 :=
        hbal n _ hα y
      simp [finiteVolumeJetRowSymbol, Function.comp_def, hz]
  · simp

end TiltedIsing.Impl.Transfer
