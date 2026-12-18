-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartReceivingStep
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartReceivingVacuum

/-! # Receiving step with the same ordinary and vacuum reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer
open scoped FirstSourceGaussianBanach InnerProductSpace

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- The actual receiving step closes both scalar guards using the
shared ordinary shell and centered vacuum estimates. Only the retained
series and its signed comparison are supplied separately. -/
theorem physicalT3RegularMoment_receivingChart_of_sharedVacuumReserve
    {B : JetKernel A.shell.p} (matched : PhysicalT3ReferenceHistory A B u)
    (UV₀ UV₁ : Algebra G.modes) (hUV₀ : GrassmannEven UV₀) (hUV₁ : GrassmannEven UV₁) (k : ℕ)
    (κ ρ cg Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hcg : 0 < cg) (hΛ : 0 ≤ Λ)
    (hReserve : (5 / 4 : ℝ) * (1 / Real.sqrt 2) +
      4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1) {m n : ℕ}
    (site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let D := physicalNativeShellChart A
    let τ := G.flavorTwist D
    let s := infraredScale D.shell k
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let Y (UV : Algebra G.modes) := physicalT3RegularMoment G A u UV k
    grassmannScalarPart G.modes (Y UV₀) ≠ 0 → grassmannScalarPart G.modes (Y UV₁) ≠ 0 →
    let P UV := physicalT3HybridPreparedOf G A u k (Y UV)
    ∀ (e : Fin m → (ℤ × ℤ) ⧸ Γ) (U : FiniteVolumeJetChart Γ) (V : SourcedJetChart Γ),
    WitnessGridChartBalanced U →
    (∀ n (a : Fin (n + 2) → JetLeg) x, ¬Even (n + 2) →
      sourcedJetChartDecode Γ e 2 κ ρ s V n a x = 0) →
    let wave l x := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ G.grid) l.1 l.2 x
    let bulk := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ G.grid κ ρ s U
    let project j := ExteriorAlgebra.map (G.projection D j)
    project k (P UV₁) = project k (bulk + sourcedJetChartPolynomial Γ e κ ρ s (2 * G.modes) wave V) →
    project k (P UV₀) = project k bulk →
    let g₀ := PhysicalT2BulkHistory.shells A B k
    let J₀ := finiteVolumeJetBBFUnitPairing Γ τ g₀ s (cg * s)
    ∀ {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
      (l r : JetLeg × ((ℤ × ℤ) ⧸ Γ) → M),
    (∀ a b, J₀ a b = ⟪l a, r b⟫_ℂ) → (∀ a, ‖l a‖ ≤ 1) → (∀ b, ‖r b‖ ≤ 1) →
    (∀ a b t, ‖J₀ (a, t) (b, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t ≤ Λ) →
    (∀ a b, s ^ 2 * (∑ t, ‖J₀ (a, t) (b, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t) ≤ Λ) →
    Λ * (‖U‖ + s ^ 2 * ‖V‖) ≤ 1 →
    let h : ConditionalRenormalizedTreesHistoryCoordinates k :=
      match k with
      | 0 => fun _ => (((u 0).1 0).1, 0)
      | j + 1 => (u (j + 1)).1
    let g := criticalComplexShells D (physicalShellRatio h) false k
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cg * s)
    let order (z : ℂ) (r : ℕ) :=
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
        sourcedBBFGridOrderChart Γ (2 * G.modes) τ e κ ρ s cg hρ hs z J
          (fun i => if a i then .sourced m e V else .bulk U)
    let z := 1 + KernelChart.z (u (k + 1)).1
    Summable (fun r => ‖order 1 r‖) → Summable (order z) →
    ∀ (plane : SourcedJetChart Γ) (error : ℝ), ‖(∑' r, order z r) - plane‖ ≤ error →
    let receive := sourcedJetChartAlternating Γ e 2 κ ρ (s / 2) hρ (half_pos hs)
    let chart := receive (∑' r, order z r)
    ‖chart - receive plane‖ ≤ error ∧
    (∀ n α x, ¬Even (n + 2) → sourcedJetChartDecode Γ e 2 κ ρ (s / 2) chart n α x = 0) ∧
    grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV₀ (k + 1)) ≠ 0 ∧
    grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV₁ (k + 1)) ≠ 0 ∧
    project (k + 1) (physicalT3NativeRegularPrepared G A u UV₁ (k + 1) -
        physicalT3NativeRegularPrepared G A u UV₀ (k + 1)) =
      project (k + 1) (sourcedJetChartPolynomial Γ e κ ρ (infraredScale D.shell (k + 1))
        (2 * G.modes) wave chart) := by
  intro Γ D τ s hs Y hScalar₀ hScalar₁ P e U V hU hEven wave bulk project hP₁ hP₀
    g₀ J₀ M _ _ l r hPair hL hR hPoint hLine hMass h g J order z hOrder hOut plane error hError
  obtain ⟨hOrd, hVac₀, hVac⟩ := physicalT3PreparedStep_receivingVacuum_summable_of_sharedReserve
    G A B u matched k (P UV₀) (P UV₁) κ ρ cg Λ hκ hρ hcg hΛ hReserve site
    l r hPair hL hR hPoint hLine e U V hU hEven hP₀ hP₁ hMass
  exact physicalT3RegularMoment_receivingChart_of_ordinaryAndCenteredOrders G A u matched
    UV₀ UV₁ hUV₀ hUV₁ k κ ρ cg hκ hρ hcg site hScalar₀ hScalar₁ hVac
    e U V hU hEven hP₁ hP₀ hOrd hVac₀ hOrder hOut plane error hError

end TiltedIsing.Impl.RG.Packet3
