-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartQuotientInput
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridTwoSlot

/-! # A retained quotient chart through the next physical prepared integration -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Transfer

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- The centered physical order only needs the incoming active polynomial
of the surviving sourced chart. This applies to a chart produced by the
preceding torus integration. -/
theorem physicalT3PreparedStep_logOrder_sub_eq_carriedChart_add_scalar_of_even
    (k r : ℕ) (P₁ P₀ : Algebra G.modes) (κ ρ cg : ℝ)
    (hρ : 0 < ρ) (hcg : 0 < cg) {m n : ℕ}
    (site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let D := physicalNativeShellChart A
    let τ := G.flavorTwist D
    let s := infraredScale D.shell k
    let H := physicalT3HybridSampledShells G A u
    let wave l x := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ G.grid)
      l.1 l.2 x
    let project := ExteriorAlgebra.map (G.projection D k)
    ∀ (e : Fin m → (ℤ × ℤ) ⧸ Γ) (U : FiniteVolumeJetChart Γ) (V : SourcedJetChart Γ),
    WitnessGridChartBalanced U →
    (∀ n (a : Fin (n + 2) → JetLeg) x, ¬Even (n + 2) →
      sourcedJetChartDecode Γ e 2 κ ρ s V n a x = 0) →
    let bulk := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ G.grid κ ρ s U
    project P₁ = project (bulk + sourcedJetChartPolynomial Γ e κ ρ s (2 * G.modes) wave V) →
    project P₀ = project bulk →
    let z : ConditionalRenormalizedTreesHistoryCoordinates k :=
      match k with
      | 0 => fun _ => (((u 0).1 0).1, 0)
      | j + 1 => (u (j + 1)).1
    let g := criticalComplexShells D (physicalShellRatio z) false k
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
    let value := H.logOrder k P₁ (r + 1) - H.logOrder k P₀ (r + 1)
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let chart := ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
      sourcedBBFGridOrderChart Γ (2 * G.modes) τ e κ ρ s cg hρ hs 1 J
        (fun i => if a i then .sourced m e V else .bulk U)
    value = sourcedJetChartPolynomial Γ e κ ρ (s / 2) (2 * G.modes)
      (fun l x => finiteVolumeActiveModeProjection (H.active (k + 1)) (wave l x)) chart +
        grassmannScalarPart G.modes value • 1 := by
  intro Γ D τ s H wave project e U V hU hEven bulk hP₁ hP₀ z g J value hs chart
  let θ : AddChar (ℤ × ℤ) ℂ := (torusFirstStepOrientationCharacter G.twist)⁻¹
  have hθ : ∀ x, ‖θ x‖ = 1 := fun x => by simp [θ, torusFirstStepOrientationCharacter_norm]
  have hg (i : Fin G.modes) :
      H.eigenvalue k i = g (G.grid i).1 (finiteVolumeBBFGridMomentum Γ τ (G.grid i)) := by
    have hC : physicalT3HybridCovariance G A u k = physicalTorusGridMatrix G A k z := by
      cases k <;> rfl
    change physicalT3HybridCovariance G A u k i i = _
    rw [hC, physicalTorusGridMatrix_eq_grid]
    exact Matrix.diagonal_apply_eq _ _
  obtain ⟨_, hcov⟩ := physicalT3HybridCovariance_diag G A u k
  have hnest : H.active (k + 1) ⊆ H.active k :=
    coefficientRgRetainedCutoffModes_succ_subset D k _
  have hkin : bilinearForm G.modes (H.kinetic k) = 0 := by
    change bilinearForm G.modes 0 = 0
    simp [bilinearForm]
  have hg' := HmsosCanonicalSampledShells.logOrder_sub_eq_carriedChart_add_scalar_of_even
    Γ D.shell.p θ hθ G.grid site H k r P₁ P₀ hnest hcov κ ρ s cg hρ hs hcg U hU e V hEven g
    hg (by rw [hkin, add_zero]; exact hP₁) (by rw [hkin, add_zero]; exact hP₀)
  have hτ : finiteVolumeBBFFlavorTwist D.shell.p θ = τ := rfl
  have hOne : H.fieldScale k = 1 := rfl
  dsimp only [value, chart, J, wave]
  simpa only [hτ, hOne, one_smul] using hg'

end TiltedIsing.Impl.RG.Packet3
