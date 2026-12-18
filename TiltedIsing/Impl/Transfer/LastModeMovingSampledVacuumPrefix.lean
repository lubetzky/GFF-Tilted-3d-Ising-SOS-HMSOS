-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingSampledVacuum
import TiltedIsing.Impl.Transfer.LastModeMovingVacuumFieldUnits

/-! # The bare annulus in the sampled vacuum history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- The bare annulus followed by the absorbed shells is one sampled
history, indexed by the incoming scale. The bare annulus has no kinetic
correction. Its outgoing chart carries the first field normalization
and the bare sampling shift. The scalar coefficient is independent of
that outgoing field map (§5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledVacuum_eq_bare_add_absorbed
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (p : Fin 2 → ℝ × ℝ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (g : SourceRGNormalizedShells) (κ ρ : ℝ) (s cΓ : ℕ → ℝ)
    (hρ : 0 < ρ) (hs : ∀ j, 0 < s j)
    (ζ t : ℕ → ℂ) (A shift : ℕ → FiniteVolumeJetChart Γ)
    (incoming : FiniteVolumeJetChart Γ)
    (hA : A 0 = 0) :
    let bareOrders r := finiteVolumeBBFGridOrderChart Γ d τ (g 0) κ ρ (s 0) (cΓ 0)
      hρ (hs 0) (ζ 0) incoming r
    let initial := witnessGridChartAlternating Γ τ hτ κ ρ (s 0 / 2) hρ (half_pos (hs 0))
      (∑' r, bareOrders r) + shift 0
    let full := lastModeSampledChartHistory Γ d τ hτ g κ ρ s cΓ hρ hs ζ A shift incoming
    let absorbed := lastModeSampledChartHistory Γ d τ hτ (fun j => g (j + 1)) κ ρ
      (fun j => s (j + 1)) (fun j => cΓ (j + 1)) hρ (fun j => hs (j + 1))
      (fun j => ζ (j + 1)) (fun j => A (j + 1)) (fun j => shift (j + 1)) initial
    let vacuum j r := grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (finiteVolumeBBFGridCovariance Γ τ grid (g j))
        (t j • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
        (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s j) (full j + A j)) r)
    let bare r := grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (finiteVolumeBBFGridCovariance Γ τ grid (g 0))
        LinearMap.id (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s 0) incoming) r)
    let rest j r := grassmannScalarPart d
      (finiteVolumeBBFGridLogCoefficient (finiteVolumeBBFGridCovariance Γ τ grid (g (j + 1)))
        (t (j + 1) • (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
        (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (s (j + 1))
          (absorbed j + A (j + 1))) r)
    full 1 = initial ∧
    (∀ j, full (j + 1) = absorbed j) ∧
    vacuum 0 = bare ∧ (∀ j, vacuum (j + 1) = rest j) ∧
    ∀ J : ℕ, (∑ j ∈ Finset.range (J + 1), ∑' r, vacuum j r) =
      (∑' r, bare r) + ∑ j ∈ Finset.range J, ∑' r, rest j r := by
  intro bareOrders initial full absorbed vacuum bare rest
  have hfirst : full 1 = initial := by
    simp only [full, lastModeSampledChartHistory, hA, add_zero, initial, bareOrders]
  have hread (j : ℕ) : full (j + 1) = absorbed j := by
    induction j with
    | zero => exact hfirst
    | succ j ih =>
      change witnessGridChartAlternating Γ τ hτ κ ρ (s (j + 1) / 2) hρ
        (half_pos (hs (j + 1))) (∑' r, finiteVolumeBBFGridOrderChart Γ d τ (g (j + 1))
          κ ρ (s (j + 1)) (cΓ (j + 1)) hρ (hs (j + 1)) (ζ (j + 1))
          (full (j + 1) + A (j + 1)) r) + shift (j + 1) = _
      rw [ih]
      rfl
  have hbare : vacuum 0 = bare := by
    funext r
    simp only [vacuum, full, lastModeSampledChartHistory, hA, add_zero, bare]
    exact lastMode_vacuumLogCoefficient_outputMap _ _ _ r
  have habs (j : ℕ) : vacuum (j + 1) = rest j := by
    funext r
    simp only [vacuum, hread, rest]
  refine ⟨hfirst, hread, hbare, habs, ?_⟩
  intro J
  rw [Finset.sum_range_succ', hbare]
  simp only [habs, add_comm]

end TiltedIsing.Impl.Transfer
