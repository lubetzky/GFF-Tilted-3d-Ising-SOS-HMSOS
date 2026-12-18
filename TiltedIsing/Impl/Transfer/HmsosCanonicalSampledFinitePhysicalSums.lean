-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedStopOuterSize
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellStoppedRows

/-! # The measured positive and signed vacuum rows on one sampled stop -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Measured physical rows for a sourced prefix through the common bare
annulus and sampled shells. The mixed defect compares the finite orders to
their planar orders. The signed scalar uses the same incoming chart and
word at every step (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
structure HmsosSampledFinitePhysicalShellSumsAt
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {d n : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (G : HmsosCanonicalSampledShells d) (κ ρ : ℝ)
    (sHistory : ℕ → ℝ) (U : ℕ → FiniteVolumeJetChart Γ)
    (K₀ : HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (D : InfraredShellData) (N : ℝ) (J : ℕ)
    (b c c' B₀ B₁ L η Pbound Cvac : ℝ) (reference : ℕ → ℂ) : Prop where
  mixed : HmsosSampledFiniteMixedRowsAt Γ τ grid site G κ ρ sHistory U K₀ D N J
    b c B₀ B₁ L η Pbound
  positiveOrders :
    let K := hmsosSampledShell_gridWordHistory Γ τ grid site G κ ρ sHistory U K₀
    ∀ j < J, ∀ q,
      let row := hmsosSampledShell_gridOrderRow Γ τ grid site G j κ ρ (sHistory j) (U j)
      Summable (fun r => ‖row (K j) r q‖) ∧ Summable (fun r => ‖row 0 r q‖)
  vacuumOrders :
    let K := hmsosSampledShell_gridWordHistory Γ τ grid site G κ ρ sHistory U K₀
    ∀ j < J,
      let row := hmsosSampledShell_gridVacuumRow Γ τ grid site G j κ ρ (sHistory j) (U j)
      Summable (fun r => ‖row (K j) r‖) ∧ Summable (fun r => ‖row 0 r‖)
  signedVacuum :
    let K := hmsosSampledShell_gridWordHistory Γ τ grid site G κ ρ sHistory U K₀
    ∀ j < J,
      let row := hmsosSampledShell_gridVacuumRow Γ τ grid site G j κ ρ (sHistory j) (U j)
      ‖(∑' r, (row (K j) r - row 0 r)) - reference j‖ ≤
        Cvac * dyadicSourceTerm (1 / 2) c' (N * D.dStar.val) j

set_option backward.isDefEq.respectTransparency false in
/-- Consume the positive and vacuum rows on one stop. The mixed recurrence
gives the full terminal word mass. The signed prefix identity gives the
convergent connected orders and the physical scalar shell increment. -/
theorem hmsosSampledFinitePhysicalPrefix_of_shellSums
    (lo b c c' B₀ B₁ L η Pbound dmin : ℝ) (hlo : 0 < lo)
    (hc' : 0 < c') (hcc' : c' < c)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hL : 0 ≤ L) (hη : 0 < η)
    (hP : 0 ≤ Pbound) (hdmin : 0 < dmin) :
    ∃ outer Ubound : ℝ, 0 < outer ∧ 0 < Ubound ∧
    ∀ (D : InfraredShellData) (N : ℝ) (J : ℕ), 0 ≤ N →
    dmin ≤ D.dStar.val → outer ≤ N * D.dStar.val →
    lo ≤ N * infraredScale D (J + 1) →
    ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
      (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ), (∀ x, ‖θ x‖ = 1) →
      ∀ {d n : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
        (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
        (G : HmsosCanonicalSampledShells d) (seed base : Algebra d),
      (∀ j < J, G.active (j + 1) ⊆ G.active j) →
      (∀ j < J, ∀ i, i ∉ G.active j → G.eigenvalue j i = 0) →
      ∀ (κ ρ : ℝ) (sHistory : ℕ → ℝ), 0 < ρ → (∀ j < J, 0 < sHistory j) →
      ∀ (U : ℕ → FiniteVolumeJetChart Γ), (∀ j < J, WitnessGridChartBalanced (U j)) →
      ∀ (K₀ : HmsosSampledShellAbsoluteWord Γ d → ℂ) (Cvac : ℝ) (reference : ℕ → ℂ),
      let τ := finiteVolumeBBFFlavorTwist p θ
      let wave (l : JetLeg × Q[Γ]) :=
        finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) l.1.1 l.1.2 l.2
      let E j := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active j))
      let poly := hmsosSampledShell_absoluteWordPolynomial Γ wave
      let K := hmsosSampledShell_gridWordHistory Γ τ grid site G κ ρ sHistory U K₀
      E 0 (seed - base) = E 0 (poly K₀) →
      (∀ j < J, E j (G.action base j + bilinearForm d (G.kinetic j)) =
        E j (finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ (sHistory j) (U j))) →
      HmsosSampledFinitePhysicalShellSumsAt Γ τ grid site G κ ρ sHistory U K₀ D N J
        b c c' B₀ B₁ L η Pbound Cvac reference →
      (∑ q, hmsosSampledFiniteMixedWeight Γ (infraredScale D (J + 1)) ρ q * ‖K J q‖) ≤
        Ubound * Real.sqrt (infraredScale D (J + 1)) ∧
      (∀ j ≤ J, E j (G.action seed j - G.action base j) = E j (poly (K j))) ∧
      ∀ j < J,
        G.action seed (j + 1) - G.action base (j + 1) = E (j + 1) (poly (K (j + 1))) ∧
        (Summable (fun r => ‖G.logOrder j (G.action seed j) r‖) ∧
          Summable (fun r => ‖G.logOrder j (G.action base j) r‖)) ∧
        ‖G.shellLog seed j - G.shellLog base j - reference j‖ ≤
          Cvac * dyadicSourceTerm (1 / 2) c' (N * D.dStar.val) j := by
  obtain ⟨outer, Ubound, hOuter, hUbound, hMass⟩ :=
    hmsosSampledFiniteMixedMass_atStop_of_outerSize_and_orderComparison
      lo b c c' B₀ B₁ L η Pbound dmin hlo hc' hcc' hB₀ hB₁ hL hη hP hdmin
  refine ⟨outer, Ubound, hOuter, hUbound, ?_⟩
  intro D N J hN hd hSize hFloor Γ inst p θ hθ d n grid site G seed base hNest hCov κ ρ sHistory hρ hs
    U hU K₀ Cvac reference τ wave E poly K hSeed hBase hSums
  have h := HmsosCanonicalSampledShells.gridWordHistory_of_summedRows Γ p θ hθ grid site G J seed base hNest hCov
    κ ρ sHistory hρ hs U hU K₀ hSeed hBase hSums.positiveOrders hSums.vacuumOrders
  refine ⟨hMass D N J hN hd hSize hFloor Γ τ grid site G κ ρ sHistory U K₀ hSums.mixed, h.1, ?_⟩
  intro j hj
  obtain ⟨hStep, hLog, hVac⟩ := h.2 j hj
  exact ⟨hStep, hLog, by rw [hVac]; exact hSums.signedVacuum j hj⟩

end TiltedIsing.Impl.Transfer
