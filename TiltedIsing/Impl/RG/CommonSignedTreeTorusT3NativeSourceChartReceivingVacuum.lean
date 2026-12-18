-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartActualVacuum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartOrdinaryLog
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularSuccessor

/-! # Shared ordinary and centered vacuum sums for the sourced receiving step -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer
open scoped FirstSourceGaussianBanach InnerProductSpace

/-- The ordinary orders and centered vacuum difference use the same
physical pairing and the same carried source-free chart. -/
theorem physicalT3PreparedStep_receivingVacuum_summable_of_sharedReserve
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (B : JetKernel A.shell.p)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (matched : PhysicalT3ReferenceHistory A B u)
    (k : ℕ) (P₀ P₁ : Algebra G.modes) (κ ρ cg Λ : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hcg : 0 < cg) (hΛ : 0 ≤ Λ)
    (hReserve : (5 / 4 : ℝ) * (1 / Real.sqrt 2) +
      4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1) {m n : ℕ}
    (site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let D := physicalNativeShellChart A
    let τ := G.flavorTwist D
    let s := infraredScale D.shell k
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let H := physicalT3HybridSampledShells G A u
    let g := PhysicalT2BulkHistory.shells A B k
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
    ∀ {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
      (l r : JetLeg × ((ℤ × ℤ) ⧸ Γ) → M),
    (∀ a b, J a b = ⟪l a, r b⟫_ℂ) → (∀ a, ‖l a‖ ≤ 1) → (∀ b, ‖r b‖ ≤ 1) →
    (∀ a b t, ‖J (a, t) (b, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t ≤ Λ) →
    (∀ a b, s ^ 2 * (∑ t, ‖J (a, t) (b, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t) ≤ Λ) →
    ∀ (e : Fin m → (ℤ × ℤ) ⧸ Γ) (U : FiniteVolumeJetChart Γ) (V : SourcedJetChart Γ),
    WitnessGridChartBalanced U →
    (∀ n (a : Fin (n + 2) → JetLeg) x, ¬Even (n + 2) →
      sourcedJetChartDecode Γ e 2 κ ρ s V n a x = 0) →
    let wave a x := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ G.grid) a.1 a.2 x
    let bulk := G.read D κ ρ k U
    let project := ExteriorAlgebra.map (G.projection D k)
    project P₀ = project bulk →
    project P₁ = project (bulk + sourcedJetChartPolynomial Γ e κ ρ s (2 * G.modes) wave V) →
    Λ * (‖U‖ + s ^ 2 * ‖V‖) ≤ 1 →
    Summable (fun r => ‖finiteVolumeBBFGridOrderChart Γ G.modes τ g κ ρ s cg hρ hs 1 U r‖) ∧
    Summable (fun r => ‖grassmannScalarPart G.modes (finiteVolumeBBFGridLogCoefficient
      (finiteVolumeBBFGridCovariance Γ τ G.grid g) LinearMap.id bulk r)‖) ∧
    Summable (fun r => ‖grassmannScalarPart G.modes
      (H.logOrder k P₁ (r + 1) - H.logOrder k P₀ (r + 1))‖) := by
  intro Γ D τ s hs H g J M _ _ l r hPair hl hr hPoint hLine e U V hU hEven
    wave bulk project h₀ h₁ hMass
  have hBulk : Λ * ‖U‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hΛ).trans hMass
  have hLine' (a b : JetLeg) :
      (∑' t, ‖J (a, t) (b, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t) ≤ Λ / s ^ 2 := by
    rw [tsum_fintype]
    exact (le_div_iff₀ (pow_pos hs 2)).2 (by simpa only [mul_comm] using hLine a b)
  obtain ⟨hOrd, hVac⟩ := physicalT3_nativeRegularChartOrders_summable_of_reserve
    G A B k κ ρ cg Λ hκ hρ hcg hΛ hReserve U hU hBulk l r hPair hl hr hLine'
  obtain ⟨_, hLog, _⟩ := physicalT3PreparedStep_ordinaryLog_hasSum_of_chartOrders
    G matched k P₀ κ ρ cg hρ hcg U hU h₀ hOrd hVac
  have hCov : physicalT3HybridCovariance G A u k =
      finiteVolumeBBFGridCovariance Γ τ G.grid g := by
    cases k <;>
      simp only [g, physicalT3HybridCovariance, physicalTorusGridMatrix_eq_grid,
        matched.eq_state] <;> rfl
  have hEigen (i : Fin G.modes) :
      H.eigenvalue k i = g (G.grid i).1 (finiteVolumeBBFGridMomentum Γ τ (G.grid i)) := by
    have h := congrFun (congrFun ((physicalT3HybridCovariance_diag G A u k).1.trans hCov) i) i
    simpa only [finiteVolumeBBFGridCovariance, Matrix.diagonal_apply_eq] using h
  have hScalarReserve : 4 * ((5 / 4 : ℝ) * Real.sqrt cg / ρ) ≤ 1 := by
    rw [mul_div_assoc]
    exact (le_add_of_nonneg_left (by positivity)).trans hReserve
  exact ⟨hOrd, hVac, physicalT3PreparedStep_centeredVacuum_summable_of_chartMass
    G A u k P₀ P₁ κ ρ cg Λ hκ hρ hcg hΛ hScalarReserve site g hEigen
      l r hPair hl hr hPoint hLine e U V hU hEven h₀ h₁ hMass hLog⟩

end TiltedIsing.Impl.RG.Packet3
