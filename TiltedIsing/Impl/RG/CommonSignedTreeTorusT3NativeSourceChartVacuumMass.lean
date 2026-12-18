-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAbsoluteMass
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumPhysicalChildMass

/-! # Scalar convergence for a bulk chart with an absolute sourced input -/

public section

namespace TiltedIsing.Impl.RG

open Transfer
open scoped InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The measured vacuum comparison applies to the carried sourced
chart on the same finite grid and the same covariance as the bulk
baseline. -/
theorem hmsosSampledShell_gridVacuumOrders_of_sourcedChartMass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ v x, ‖τ v x‖ = 1)
    {d n m : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ) (G : HmsosCanonicalSampledShells d) (j : ℕ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hg : ∀ i, G.eigenvalue j i = g (grid i).1 (finiteVolumeBBFGridMomentum Γ τ (grid i)))
    {κ ρ s c Λ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hc : 0 < c) (hΛ : 0 ≤ Λ)
    (hReserve : 4 * ((5 / 4) * Real.sqrt c / ρ) ≤ 1)
    (U : FiniteVolumeJetChart Γ) (hU : WitnessGridChartBalanced U)
    (e : Fin m → Q[Γ]) (V : SourcedJetChart Γ)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (A B : JetLeg × Q[Γ] → H) :
    let u := finiteVolumeJetBBFUnitPairing Γ τ g s (c * s)
    (∀ l m, u l m = ⟪A l, B m⟫_ℂ) → (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    (∀ l m t, ‖u (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t ≤ Λ) →
    (∀ l m, s ^ 2 * (∑ t, ‖u (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t) ≤ Λ) →
    Λ * (‖U‖ + s ^ 2 * ‖V‖) ≤ 1 →
    let K := ((SourcedBBFChild.sourced m e V).siteWordCoefficient (d := d) τ κ ρ s) ∘
      finiteVolumeBBFAbsoluteWordEmbedding Γ d
    let row := hmsosSampledShell_gridVacuumRow Γ τ grid site G j κ ρ s U
    Summable (fun r => ‖row 0 r‖) →
    Summable (fun r => ‖row K r‖) ∧ Summable (fun r => ‖row 0 r‖) := by
  intro u hGram hA hB hp hm hsmall K row hzero
  apply hmsosSampledShell_gridVacuumOrders_of_markedInputMass Γ τ hτ grid site G j g hg
    hκ hρ hs hc hΛ hReserve U hU K A B hGram hA hB hp hm _ hzero
  exact (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (sourcedJetChart_absoluteWordMass_le Γ (d := d) τ e κ ρ s hκ hρ hs V))
      hΛ).trans hsmall

end TiltedIsing.Impl.RG
