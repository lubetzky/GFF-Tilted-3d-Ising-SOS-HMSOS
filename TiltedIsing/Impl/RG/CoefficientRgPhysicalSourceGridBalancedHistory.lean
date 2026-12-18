-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridBalance
import TiltedIsing.Impl.Grassmann.Even
import Mathlib.Tactic

/-! # Normalized finite integration on balanced physical quotient rows -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The finite grid interaction from a balanced chart is even, with
each surviving word in its actual homogeneous exterior degree. -/
theorem finiteVolumeBBFGridChartPolynomial_even_of_balanced
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (p : Fin 2 → ℝ × ℝ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (κ ρ s : ℝ)
    (u : FiniteVolumeJetChart Γ) (hu : FiniteVolumeJetChart.Balanced u) :
    GrassmannEven (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s u) := by
  classical
  unfold finiteVolumeBBFGridChartPolynomial finiteVolumeJetRowPolynomial
  apply grassmannEven_sum
  intro n _
  apply grassmannEven_sum
  intro f _
  split_ifs
  · by_cases hbal : InfraredBalancedLabels (fun i => (f i).1)
    · have he : Even (n + 2) := by
        obtain ⟨m, hm⟩ := infraredBalancedLabels_even _ hbal
        exact ⟨m, by omega⟩
      exact (grassmannEven_of_mem_exteriorPower he
        (ExteriorAlgebra.ιMulti_range ℂ (M := GeneratorSpace d) (n + 2) ⟨_, rfl⟩)).smul _
    · have hz (a : Fin (n + 2) → JetMultiIndex) (x : Fin (n + 1) → Q[Γ]) :
          finiteVolumeJetChartDecode Γ κ ρ s u n (fun i => ((f i).1, a i)) x = 0 := by
        simp [finiteVolumeJetChartDecode, hu n (fun i => ((f i).1, a i)) hbal x]
      simp [finiteVolumeJetRowSymbol, hz, GrassmannEven]
  · simp [GrassmannEven]

/-- The zero vacuum of a balanced positive-degree chart makes its finite
Grassmann exponential a polynomial. -/
theorem finiteVolumeBBFGridChartPolynomial_nilpotent_of_balanced
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (p : Fin 2 → ℝ × ℝ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (κ ρ s : ℝ)
    (u : FiniteVolumeJetChart Γ) (hu : FiniteVolumeJetChart.Balanced u) :
    IsNilpotent (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s u) := by
  unfold finiteVolumeBBFGridChartPolynomial
  apply finiteVolumeJetRowPolynomial_isNilpotent_of_balanced
  intro k α hα m x
  simp [finiteVolumeJetChartDecode, hu k (fun i => (α i, m i)) hα x]

/-- The actual finite connected history for balanced input charts.
In particular, the parity, nilpotence and commutation needed for
resummation hold throughout the shifted-grid history. The two analytic
summability hypotheses still concern its actual ordered series
(§5.4.1 [`sec:infrared-scales`]). -/
theorem finiteVolumeNormalizedPartitionHistory_eq_gridCharts_of_balanced_inputs_and_summable
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (g : ℕ → Fin 2 → (ℝ × ℝ) → ℂ) (κ ρ : ℝ)
    (s cΓ : ℕ → ℝ) (hρ : 0 < ρ) (hs : ∀ j, 0 < s j)
    (hcΓ : ∀ j, 0 < cΓ j) (hhalf : ∀ j, s (j + 1) = s j / 2)
    (ζ t : ℕ → ℂ) (ht : ∀ j, (t j) ^ 2 = (ζ j)⁻¹)
    (A : ℕ → FiniteVolumeJetChart Γ) (U₀ : FiniteVolumeJetChart Γ)
    (hA : ∀ j, FiniteVolumeJetChart.Balanced (A j))
    (hU₀ : FiniteVolumeJetChart.Balanced U₀) (last : ℕ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let read := fun j => finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j)
    let C := fun j => finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let P : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := fun j => t j • LinearMap.id
    let U := finiteVolumeBBFGridChartHistory Γ d τ g κ ρ s cΓ hρ hs ζ A U₀
    let T := fun j => finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j) (cΓ j)
      hρ (hs j) (ζ j) (U j + A j)
    let vacuum := fun j r => grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (C j) (P j) (read j (U j + A j)) r)
    (∀ j < last, Summable (fun r => ‖T j r‖)) →
    (∀ j < last, Summable (fun r => ‖vacuum j r‖)) →
    let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id) P
      (fun j => read j (A j)) (IsNilpotent.exp (read 0 U₀))
    (∀ j ≤ last, Z j = IsNilpotent.exp (read j (U j))) ∧
      (∀ j < last, grassmannScalarPart d (finiteVolumeShellMoment (C j) LinearMap.id (P j)
        (Z j * IsNilpotent.exp (read j (A j)))) = Complex.exp (∑' r, vacuum j r)) ∧
      ∀ j ≤ last, ∀ Q : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d,
        finiteVolumeModeClassConnected Q (Quotient.mk _ (Z j)) =
          (Quotient.mk _ (read j (U j)) : FiniteVolumeModeClass Q) := by
  intro τ read C P U T vacuum hT hv Z
  have hU (j : ℕ) : FiniteVolumeJetChart.Balanced (U j) :=
    finiteVolumeBBFGridChartHistory_balanced Γ d τ g κ ρ s cΓ hρ hs ζ A U₀ hA hU₀ j
  refine finiteVolumeNormalizedPartitionHistory_eq_gridCharts_and_connected_of_summable
    Γ p θ hθ grid site g κ ρ s cΓ hρ hs hcΓ hhalf ζ t ht A U₀ last ?_ ?_ ?_ ?_ hT hv
  · intro j _ k α hα x
    change finiteVolumeJetChartDecode Γ κ ρ (s j) (U j + A j) k α x = 0
    rw [finiteVolumeJetChartDecode, lp.coeFn_add, Pi.add_apply,
      hU j k α hα x, hA j k α hα x, add_zero, zero_div]
  · intro j _
    exact finiteVolumeBBFGridChartPolynomial_nilpotent_of_balanced Γ p τ grid κ ρ (s j) _ (hU j)
  · intro j _
    exact finiteVolumeBBFGridChartPolynomial_nilpotent_of_balanced Γ p τ grid κ ρ (s j) _ (hA j)
  · intro j _
    exact (finiteVolumeBBFGridChartPolynomial_even_of_balanced Γ p τ grid κ ρ (s j) _ (hU j)).commute _

end TiltedIsing.Impl.RG
