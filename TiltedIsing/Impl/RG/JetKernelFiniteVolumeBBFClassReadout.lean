-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeRowEvaluation
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeClassRecursion
import Mathlib.Tactic

/-! # Summed quotient rows on the active finite fields

Lemma 5.36 [`lem:finite-size-source-kernels`]. The finite field polynomial is evaluated
coefficientwise on the weighted chart. This evaluation commutes with
the absolutely convergent datum sum, before or after restricting the
fields.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The continuous readout of an ordered row symbol on the weighted chart. -/
@[expose] noncomputable def finiteVolumeJetChartSymbolCLM
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (κ ρ s : ℝ) (n : ℕ)
    (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ) :
    FiniteVolumeJetChart Γ →L[ℂ] ℂ := by
  letI : Fact (1 ≤ (1 : ENNReal)) := ⟨le_rfl⟩
  exact ∑ m : Fin (n + 2) → JetMultiIndex, ∑ x : Fin (n + 1) → Q[Γ],
    let a := fun i => (α i, m i)
    let I : FiniteVolumeJetIndex Γ := ⟨n, a, x⟩
    ((finiteVolumeJetChartWeight Γ κ ρ s I : ℂ)⁻¹ *
      (∏ j : Fin (n + 1), finiteVolumeJetChargeCharacter (α j.succ) (q j.succ)
        (infraredTorusImageEquiv Γ (x j, 0))) * jetWordMultiplier α m q) •
      lp.evalCLM ℂ (fun _ : FiniteVolumeJetIndex Γ => ℂ) 1 I

/-- The continuous symbol readout evaluates precisely the decoded row. -/
theorem finiteVolumeJetChartSymbolCLM_apply
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (κ ρ s : ℝ) (n : ℕ)
    (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ)
    (u : FiniteVolumeJetChart Γ) :
    finiteVolumeJetChartSymbolCLM Γ κ ρ s n α q u =
      finiteVolumeJetRowSymbol Γ (finiteVolumeJetChartDecode Γ κ ρ s u) n α q := by
  simp only [finiteVolumeJetChartSymbolCLM, finiteVolumeJetRowSymbol,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    finiteVolumeJetChartDecode, tsum_fintype, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro x _
  change (_ * _ * _) * u ⟨n, _, x⟩ = (u ⟨n, _, x⟩ / _ * _) * _
  rw [div_eq_mul_inv]
  ring

/-- Every finite exterior coefficient of the decoded weighted chart is
a continuous linear map, including restriction to the retained fields. -/
@[expose] noncomputable def finiteVolumeJetChartCoefficientCLM
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (κ ρ s : ℝ)
    {M : Type*} [Fintype M] {d : ℕ}
    (p : Fin 2 → ℝ × ℝ) (α : M → Fin 4) (q : M → ℝ × ℝ)
    (ψ : M → GeneratorSpace d) (weight : ℕ → ℂ)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (U : Finset (Fin (2 * d))) :
    FiniteVolumeJetChart Γ →L[ℂ] ℂ :=
  ∑ n ∈ Finset.range (2 * d), ∑ a : Fin (n + 2) → M,
    if InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p (α ∘ a) (q ∘ a) i) then
      (weight n * (monomialBasis d).coord U
        (ExteriorAlgebra.map P (ExteriorAlgebra.ιMulti ℂ (n + 2) (ψ ∘ a)))) •
          finiteVolumeJetChartSymbolCLM Γ κ ρ s n (α ∘ a) (q ∘ a)
    else 0

/-- The chart coefficient uses the source momentum constraint and the
original order of the output wedge. -/
theorem finiteVolumeJetChartCoefficientCLM_apply
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (κ ρ s : ℝ)
    {M : Type*} [Fintype M] {d : ℕ}
    (p : Fin 2 → ℝ × ℝ) (α : M → Fin 4) (q : M → ℝ × ℝ)
    (ψ : M → GeneratorSpace d) (weight : ℕ → ℂ)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (U : Finset (Fin (2 * d)))
    (u : FiniteVolumeJetChart Γ) :
    finiteVolumeJetChartCoefficientCLM Γ κ ρ s p α q ψ weight P U u =
      (monomialBasis d).coord U (ExteriorAlgebra.map P
        (finiteVolumeJetRowPolynomial Γ p α q ψ weight
          (finiteVolumeJetChartDecode Γ κ ρ s u))) := by
  simp only [finiteVolumeJetChartCoefficientCLM, finiteVolumeJetRowPolynomial,
    ContinuousLinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · rw [ContinuousLinearMap.smul_apply, finiteVolumeJetChartSymbolCLM_apply,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  · simp

/-- A signed sum of chart terms represents the finite connected class
as soon as the signed datum regrouping gives its actual finite
coefficients. The passage from coordinate sums to the chart sum
introduces no additional limit of exterior polynomials. -/
theorem finiteVolumeJetChart_tsum_class_eq_of_coefficients
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (κ ρ s : ℝ)
    {M ι : Type*} [Fintype M] {d : ℕ}
    (p : Fin 2 → ℝ × ℝ) (α : M → Fin 4) (q : M → ℝ × ℝ)
    (ψ : M → GeneratorSpace d) (weight : ℕ → ℂ)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (Z : Algebra d)
    (T : ι → FiniteVolumeJetChart Γ) (hT : Summable T)
    (hZ : ∀ U, (∑' i, finiteVolumeJetChartCoefficientCLM Γ κ ρ s p α q ψ weight P U (T i)) =
      (monomialBasis d).coord U (ExteriorAlgebra.map P Z)) :
    (Quotient.mk _ (finiteVolumeJetRowPolynomial Γ p α q ψ weight
      (finiteVolumeJetChartDecode Γ κ ρ s (∑' i, T i))) : FiniteVolumeModeClass P) =
      Quotient.mk _ Z := by
  apply Quotient.sound
  change ExteriorAlgebra.map P _ = ExteriorAlgebra.map P Z
  apply (monomialBasis d).repr.injective
  ext U
  simp only [← Module.Basis.coord_apply]
  rw [← finiteVolumeJetChartCoefficientCLM_apply]
  rw [(finiteVolumeJetChartCoefficientCLM Γ κ ρ s p α q ψ weight P U).map_tsum hT]
  exact hZ U

end TiltedIsing.Impl.RG
