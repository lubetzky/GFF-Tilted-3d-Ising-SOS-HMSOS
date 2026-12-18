-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFConnectedHistory
import Mathlib.Tactic

/-! # Assembled chart representatives of normalized finite histories -/

public section
namespace TiltedIsing.Impl.RG
open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Linearity of the grid readout also transports the local correction
in the incoming fields, before the Gaussian integration. -/
theorem finiteVolumeBBFGridChartPolynomial_add
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (p : Fin 2 → ℝ × ℝ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (κ ρ s : ℝ)
    (U W : FiniteVolumeJetChart Γ) :
    finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s (U + W) =
      finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U +
        finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s W := by
  apply (monomialBasis d).ext_elem
  intro b
  let obs := finiteVolumeJetChartCoefficientCLM Γ κ ρ s p
    (M := Fin 4 × AddChar Q[Γ] ℂ) Prod.fst
    (fun a => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a.1, a.2))
    (fun a => finiteVolumeBBFGridField Γ grid a.1 a.2)
    (fun k => (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)) LinearMap.id b
  have ho (X : FiniteVolumeJetChart Γ) : obs X =
      (monomialBasis d).coord b (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s X) := by
    simp only [obs, finiteVolumeJetChartCoefficientCLM_apply, ExteriorAlgebra.map_id,
      AlgHom.id_apply, finiteVolumeBBFGridChartPolynomial]
  change (monomialBasis d).coord b (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s (U + W)) =
    (monomialBasis d).coord b (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U +
      finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s W)
  rw [map_add, ← ho, ← ho, ← ho, map_add]

/-- The assembled chart recursion. The correction includes the next
local endpoint and the subtraction of the preceding bulk jets. -/
@[expose] noncomputable def finiteVolumeBBFGridChartHistory
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (d : ℕ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (g : ℕ → Fin 2 → (ℝ × ℝ) → ℂ) (κ ρ : ℝ)
    (s cΓ : ℕ → ℝ) (hρ : 0 < ρ) (hs : ∀ j, 0 < s j)
    (ζ : ℕ → ℂ) (A : ℕ → FiniteVolumeJetChart Γ)
    (U₀ : FiniteVolumeJetChart Γ) : ℕ → FiniteVolumeJetChart Γ
  | 0 => U₀
  | j + 1 =>
    ∑' r, finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j) (cΓ j) hρ (hs j)
      (ζ j) (finiteVolumeBBFGridChartHistory Γ d τ g κ ρ s cΓ hρ hs ζ A U₀ j + A j) r

set_option backward.isDefEq.respectTransparency false in
/-- At every prefix the assembled shifted-grid chart exponentiates to
the actual scalar-normalized finite Grassmann partition. In particular
the unnormalized moment at each step has a nonzero vacuum coefficient.
The connected class of that partition is represented by the same chart
polynomial restricted to the active generators. -/
theorem finiteVolumeNormalizedPartitionHistory_eq_gridCharts_and_connected_of_summable
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (g : ℕ → Fin 2 → (ℝ × ℝ) → ℂ) (κ ρ : ℝ)
    (s cΓ : ℕ → ℝ) (hρ : 0 < ρ) (hs : ∀ j, 0 < s j)
    (hcΓ : ∀ j, 0 < cΓ j) (hhalf : ∀ j, s (j + 1) = s j / 2)
    (ζ t : ℕ → ℂ) (ht : ∀ j, (t j) ^ 2 = (ζ j)⁻¹)
    (A : ℕ → FiniteVolumeJetChart Γ) (U₀ : FiniteVolumeJetChart Γ) (last : ℕ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let read := fun j => finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j)
    let C := fun j => finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let P : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := fun j => t j • LinearMap.id
    let U := finiteVolumeBBFGridChartHistory Γ d τ g κ ρ s cΓ hρ hs ζ A U₀
    let T := fun j => finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j) (cΓ j)
      hρ (hs j) (ζ j) (U j + A j)
    let vacuum := fun j r => grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (C j) (P j) (read j (U j + A j)) r)
    (∀ j < last, ∀ k (α : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun i => (α i).1) →
      ∀ x, finiteVolumeJetChartDecode Γ κ ρ (s j) (U j + A j) k α x = 0) →
    (∀ j ≤ last, IsNilpotent (read j (U j))) →
    (∀ j < last, IsNilpotent (read j (A j))) →
    (∀ j < last, Commute (read j (U j)) (read j (A j))) →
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
  intro τ read C P U T vacuum hbal hU hA hcomm hsum hv Z
  have hstep (j : ℕ) (hj : j < last) :
      grassmannScalarPart d (finiteVolumeShellMoment (C j) LinearMap.id (P j)
        (IsNilpotent.exp (read j (U j)) * IsNilpotent.exp (read j (A j)))) =
          Complex.exp (∑' r, vacuum j r) ∧
      finiteVolumeNormalizedPartitionStep (C j) LinearMap.id (P j) (read j (A j))
        (IsNilpotent.exp (read j (U j))) = IsNilpotent.exp (read (j + 1) (U (j + 1))) := by
    have hnext : read (j + 1) (U (j + 1)) =
        finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j / 2) (∑' r, T j r) := by
      change finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s (j + 1)) (∑' r, T j r) = _
      rw [hhalf]
    have h := finiteVolumeNormalizedPartitionStep_eq_gridChart_of_summable Γ p θ hθ
      (g j) grid site κ ρ (s j) (cΓ j) hρ (hs j) (hcΓ j) (ζ j) (t j) (ht j)
      (U j + A j) (hbal j hj) (hsum j hj) (hv j hj) (hnext ▸ hU (j + 1) hj)
    change grassmannScalarPart d (finiteVolumeShellMoment (C j) LinearMap.id (P j)
      (IsNilpotent.exp (read j (U j + A j)))) = Complex.exp (∑' r, vacuum j r) ∧
      finiteVolumeNormalizedPartitionStep (C j) LinearMap.id (P j) 0
        (IsNilpotent.exp (read j (U j + A j))) =
          IsNilpotent.exp (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j / 2)
            (∑' r, T j r)) at h
    have he : IsNilpotent.exp (read j (U j + A j)) =
        IsNilpotent.exp (read j (U j)) * IsNilpotent.exp (read j (A j)) := by
      rw [show read j (U j + A j) = read j (U j) + read j (A j) from
        finiteVolumeBBFGridChartPolynomial_add Γ p τ grid κ ρ (s j) _ _,
        IsNilpotent.exp_add_of_commute (hcomm j hj) (hU j hj.le) (hA j hj)]
    refine ⟨?_, ?_⟩
    · simpa only [he] using h.1
    · rw [hnext]
      simpa only [finiteVolumeNormalizedPartitionStep, he, IsNilpotent.exp_zero, mul_one] using h.2
  have he (j : ℕ) : j ≤ last → Z j = IsNilpotent.exp (read j (U j)) := by
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro hj
      change finiteVolumeNormalizedPartitionStep (C j) LinearMap.id (P j) (read j (A j))
        (Z j) = _
      rw [ih (Nat.le_of_succ_le hj)]
      exact (hstep j hj).2
  refine ⟨he, ?_, ?_⟩
  · intro j hj
    rw [he j hj.le]
    exact (hstep j hj).1
  · intro j hj Q
    exact finiteVolumeModeClassConnected_eq_chart_of_partition_eq Q _ _
      (hU j hj) (he j hj)

/-- The partition and vacuum components of the exact assembled history. -/
theorem finiteVolumeNormalizedPartitionHistory_eq_gridCharts_of_summable
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (g : ℕ → Fin 2 → (ℝ × ℝ) → ℂ) (κ ρ : ℝ)
    (s cΓ : ℕ → ℝ) (hρ : 0 < ρ) (hs : ∀ j, 0 < s j)
    (hcΓ : ∀ j, 0 < cΓ j) (hhalf : ∀ j, s (j + 1) = s j / 2)
    (ζ t : ℕ → ℂ) (ht : ∀ j, (t j) ^ 2 = (ζ j)⁻¹)
    (A : ℕ → FiniteVolumeJetChart Γ) (U₀ : FiniteVolumeJetChart Γ) (last : ℕ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let read := fun j => finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j)
    let C := fun j => finiteVolumeBBFGridCovariance Γ τ grid (g j)
    let P : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := fun j => t j • LinearMap.id
    let U := finiteVolumeBBFGridChartHistory Γ d τ g κ ρ s cΓ hρ hs ζ A U₀
    let T := fun j => finiteVolumeBBFGridOrderChart Γ d τ (g j) κ ρ (s j) (cΓ j)
      hρ (hs j) (ζ j) (U j + A j)
    let vacuum := fun j r => grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (C j) (P j) (read j (U j + A j)) r)
    (∀ j < last, ∀ k (α : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun i => (α i).1) →
      ∀ x, finiteVolumeJetChartDecode Γ κ ρ (s j) (U j + A j) k α x = 0) →
    (∀ j ≤ last, IsNilpotent (read j (U j))) →
    (∀ j < last, IsNilpotent (read j (A j))) →
    (∀ j < last, Commute (read j (U j)) (read j (A j))) →
    (∀ j < last, Summable (fun r => ‖T j r‖)) →
    (∀ j < last, Summable (fun r => ‖vacuum j r‖)) →
    let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id) P
      (fun j => read j (A j)) (IsNilpotent.exp (read 0 U₀))
    (∀ j ≤ last, Z j = IsNilpotent.exp (read j (U j))) ∧
      ∀ j < last, grassmannScalarPart d (finiteVolumeShellMoment (C j) LinearMap.id (P j)
        (Z j * IsNilpotent.exp (read j (A j)))) = Complex.exp (∑' r, vacuum j r) := by
  intro τ read C P U T vacuum hbal hU hA hcomm hsum hv Z
  have h := finiteVolumeNormalizedPartitionHistory_eq_gridCharts_and_connected_of_summable
    Γ p θ hθ grid site g κ ρ s cΓ hρ hs hcΓ hhalf ζ t ht A U₀ last hbal hU hA hcomm hsum hv
  exact ⟨h.1, h.2.1⟩

end TiltedIsing.Impl.RG
