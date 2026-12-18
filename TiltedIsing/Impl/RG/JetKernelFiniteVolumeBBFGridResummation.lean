-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLogReindex
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import Mathlib.Tactic

/-! # Resumming the actual shifted-grid shell logarithm -/

public section
namespace TiltedIsing.Impl.RG
open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The finite exterior polynomial read from a weighted quotient chart on
the shifted grid, with the volume and factorial normalization of the rows. -/
@[expose] noncomputable def finiteVolumeBBFGridChartPolynomial
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (p : Fin 2 → ℝ × ℝ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (κ ρ s : ℝ)
    (u : FiniteVolumeJetChart Γ) : Algebra d :=
  finiteVolumeJetRowPolynomial Γ p (M := Fin 4 × AddChar Q[Γ] ℂ) Prod.fst
    (fun a => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a.1, a.2))
    (fun a => finiteVolumeBBFGridField Γ grid a.1 a.2)
    (fun k => (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ))
    (finiteVolumeJetChartDecode Γ κ ρ s u)

/-- The actual diagonal covariance in the shifted-grid generators. -/
@[expose] noncomputable def finiteVolumeBBFGridCovariance
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun j => g (grid j).1 (finiteVolumeBBFGridMomentum Γ τ (grid j))

/-- The positive-degree chart at each order, on the same input chart
and shifted-grid covariance used for the finite logarithm. -/
@[expose] noncomputable def finiteVolumeBBFGridOrderChart
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (d : ℕ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (κ ρ s cΓ : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ) (u : FiniteVolumeJetChart Γ) :
    ℕ → FiniteVolumeJetChart Γ
  | 0 => 0
  | r + 1 => finiteVolumeBBFCanonicalChart Γ (fun f : Fin (r + 1) → Fin (2 * d) =>
      finiteVolumeBBFColorChartSum Γ τ κ ρ s cΓ hρ hs ζ
        (finiteVolumeJetBBFUnitPairing Γ τ g s (cΓ * s)) (fun i => (f i).val) (fun _ => u))

/-- The order coefficients before the vacuum part is removed. -/
@[expose] noncomputable def finiteVolumeBBFGridLogCoefficient
    {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) (V : Algebra d) (r : ℕ) : Algebra d :=
  firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
    ((externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod P)).toLinearMap) V) r

/-- The finite Fourier degree bound in the grid assembly preserves
the full degree-uniform absolute envelope. This lets the bulk BBF
degree estimate supply positive-degree summability on the grid. -/
theorem finiteVolumeBBFGridOrderChart_summable_of_degree_sums
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (d : ℕ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (κ ρ s cΓ : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ) (u : FiniteVolumeJetChart Γ) :
    let F (r : ℕ) (f : Fin (r + 1) → ℕ) :=
      finiteVolumeBBFColorChartSum Γ τ κ ρ s cΓ hρ hs ζ
        (finiteVolumeJetBBFUnitPairing Γ τ g s (cΓ * s)) f (fun _ => u)
    (∀ r, Summable (fun f => ‖F r f‖)) →
    Summable (fun r => ∑' f, ‖F r f‖) →
    Summable (fun r => ‖finiteVolumeBBFGridOrderChart Γ d τ g κ ρ s cΓ hρ hs ζ u r‖) := by
  classical
  intro F hmass hsum
  apply (summable_nat_add_iff 1).mp
  apply hsum.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro r
  let e : (Fin (r + 1) → Fin (2 * d)) ↪ (Fin (r + 1) → ℕ) :=
    ⟨fun f i => (f i).val, fun f f' h => funext fun k => Fin.ext (congrFun h k)⟩
  change ‖∑ f, F r (e f)‖ ≤ ∑' f, ‖F r f‖
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_map Finset.univ e (fun f => ‖F r f‖)]
  exact (hmass r).sum_le_tsum _ (fun _ _ => norm_nonneg _)

private theorem finiteVolumeJetRowPolynomial_scalar_zero
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {M : Type*} [Fintype M] {d : ℕ}
    (p : Fin 2 → ℝ × ℝ) (α : M → Fin 4) (q : M → ℝ × ℝ)
    (ψ : M → GeneratorSpace d) (weight : ℕ → ℂ) (K : FiniteVolumeJetRows Γ) :
    grassmannScalarPart d (finiteVolumeJetRowPolynomial Γ p α q ψ weight K) = 0 := by
  simp only [finiteVolumeJetRowPolynomial, map_sum]
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro a _
  split_ifs
  · rw [map_smul]
    have hmem := ExteriorAlgebra.ιMulti_range ℂ (M := GeneratorSpace d) (k + 2)
      ⟨ψ ∘ a, rfl⟩
    change _ • (monomialBasis d).repr (ExteriorAlgebra.ιMulti ℂ (k + 2) (ψ ∘ a)) ∅ = _
    rw [monomialBasis_repr_eq_zero_of_mem_exteriorPower _ hmem ∅ (by simp), smul_zero]
  · exact map_zero _

set_option backward.isDefEq.respectTransparency false in
/-- The shifted-grid identity with a specified vacuum coefficient.
The positive-degree polynomial has zero augmentation at every order. -/
theorem finiteVolumeBBFGridLogCoefficient_eq_chart_add_vacuum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) {d n : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (ζ t : ℂ) (ht : t ^ 2 = ζ⁻¹) (u : FiniteVolumeJetChart Γ)
    (hu : ∀ k (α : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (α j).1) →
      ∀ x, finiteVolumeJetChartDecode Γ κ ρ s u k α x = 0) (r : ℕ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let read := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ
    let C := finiteVolumeBBFGridCovariance Γ τ grid g
    let P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t • LinearMap.id
    let T := finiteVolumeBBFGridOrderChart Γ d τ g κ ρ s cΓ hρ hs ζ u
    let L := finiteVolumeBBFGridLogCoefficient C P (read s u) r
    L = read (s / 2) (T r) + grassmannScalarPart d L • 1 := by
  intro τ read C P T L
  cases r with
  | zero =>
    have hL : L = 0 := by simp [L, finiteVolumeBBFGridLogCoefficient, firstSourceOrdinaryLogCoefficient]
    rw [hL, map_zero, zero_smul, add_zero]
    simp [T, read, finiteVolumeBBFGridOrderChart, finiteVolumeBBFGridChartPolynomial,
      finiteVolumeJetRowPolynomial, finiteVolumeJetRowSymbol, finiteVolumeJetChartDecode]
  | succ r =>
    obtain ⟨v, hv⟩ := finiteVolumeBBFAssembledChart_eq_gridLog Γ p θ hθ g grid site
      κ ρ s cΓ hρ hs hcΓ ζ t ht u hu r
    change read (s / 2) (T (r + 1)) + v • 1 = L at hv
    have hscalar : grassmannScalarPart d (read (s / 2) (T (r + 1))) = 0 :=
      finiteVolumeJetRowPolynomial_scalar_zero Γ _ _ _ _ _ _
    have hv' := congrArg (grassmannScalarPart d) hv
    have hone : grassmannScalarPart d (1 : Algebra d) = 1 := by
      rw [grassmannScalarPart_eq_augmentation]
      exact map_one (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ)
    rw [map_add, hscalar, zero_add, map_smul, hone, smul_eq_mul, mul_one] at hv'
    rw [← hv']
    exact hv.symm

set_option backward.isDefEq.respectTransparency false in
/-- Absolute summation of the shifted-grid chart and its scalar sector
gives the normalized finite Gaussian step, with the vacuum factor
explicit and nonzero. The input chart includes the local correction. -/
theorem finiteVolumeNormalizedPartitionStep_eq_gridChart_of_summable
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) {d n : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (ζ t : ℂ) (ht : t ^ 2 = ζ⁻¹) (u : FiniteVolumeJetChart Γ)
    (hu : ∀ k (α : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (α j).1) →
      ∀ x, finiteVolumeJetChartDecode Γ κ ρ s u k α x = 0) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let read := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ
    let C := finiteVolumeBBFGridCovariance Γ τ grid g
    let P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t • LinearMap.id
    let T := finiteVolumeBBFGridOrderChart Γ d τ g κ ρ s cΓ hρ hs ζ u
    let vacuum r := grassmannScalarPart d (finiteVolumeBBFGridLogCoefficient C P (read s u) r)
    let W := read (s / 2) (∑' r, T r)
    Summable (fun r => ‖T r‖) → Summable (fun r => ‖vacuum r‖) → IsNilpotent W →
    grassmannScalarPart d (finiteVolumeShellMoment C LinearMap.id P
      (IsNilpotent.exp (read s u))) = Complex.exp (∑' r, vacuum r) ∧
    finiteVolumeNormalizedPartitionStep C LinearMap.id P 0 (IsNilpotent.exp (read s u)) =
      IsNilpotent.exp W := by
  intro τ read C P T vacuum W hT hv hW
  let α : Fin 4 × AddChar Q[Γ] ℂ → Fin 4 := Prod.fst
  let q (a : Fin 4 × AddChar Q[Γ] ℂ) :=
    finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a.1, a.2)
  let η (a : Fin 4 × AddChar Q[Γ] ℂ) := finiteVolumeBBFGridField Γ grid a.1 a.2
  let w (k : ℕ) : ℂ := (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)
  have hinput : IsNilpotent (read s u) := by
    apply finiteVolumeJetRowPolynomial_isNilpotent_of_balanced Γ p α q η w
    intro k a ha m x
    exact hu k (fun i => (a i, m i)) ha x
  have h := finiteVolumeNormalizedPartitionStep_eq_chart_and_vacuum_of_signedCoefficients
    Γ κ ρ (s / 2) p α q η w C LinearMap.id P (read s u) 0 hinput
    (IsNilpotent.zero) (Commute.zero_right _) T vacuum hT hv hW
  have hb := h (fun r U => by
    have he := finiteVolumeBBFGridLogCoefficient_eq_chart_add_vacuum Γ p θ hθ g grid site
      κ ρ s cΓ hρ hs hcΓ ζ t ht u hu r
    change finiteVolumeBBFGridLogCoefficient C P (read s u) r =
      read (s / 2) (T r) + vacuum r • 1 at he
    change (monomialBasis d).coord U (finiteVolumeBBFGridLogCoefficient C P (read s u + 0) r) = _
    rw [add_zero, he, map_add, map_smul, smul_eq_mul, add_comm,
      finiteVolumeJetChartCoefficientCLM_apply, ExteriorAlgebra.map_id, AlgHom.id_apply]
    rfl)
  refine ⟨?_, ?_⟩
  · simpa only [IsNilpotent.exp_zero, mul_one] using hb.1
  · change _ = IsNilpotent.exp (finiteVolumeJetRowPolynomial Γ p α q η w
      (finiteVolumeJetChartDecode Γ κ ρ (s / 2) (∑' r, T r)))
    exact hb.2

end TiltedIsing.Impl.RG
