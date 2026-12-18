-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartActualOrders
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAlternating
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAlternatingReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartParity
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPreparedCarry

/-! # Receiving the actual centered moment on the winding chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer
open scoped FirstSourceGaussianBanach

noncomputable section

local instance receivingStepReadoutSpace (n : ℕ) : NormedSpace ℂ (Algebra n) :=
  (FirstSourceGaussianBanach.externalAlgebra n).toNormedSpace

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- Receive the actual sourced successor in the same exterior
representative as the full planar comparison. The norm estimate
survives exterior projection and the next chart has even degree. -/
theorem physicalT3RegularMoment_receivingChart_of_ordinaryAndCenteredOrders
    {B : JetKernel A.shell.p} (matched : PhysicalT3ReferenceHistory A B u)
    (UV₀ UV₁ : Algebra G.modes) (hUV₀ : GrassmannEven UV₀) (hUV₁ : GrassmannEven UV₁) (k : ℕ)
    (κ ρ cg : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hcg : 0 < cg) {m n : ℕ}
    (site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let D := physicalNativeShellChart A
    let τ := G.flavorTwist D
    let s := infraredScale D.shell k
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let Y (UV : Algebra G.modes) := physicalT3RegularMoment G A u UV k
    grassmannScalarPart G.modes (Y UV₀) ≠ 0 → grassmannScalarPart G.modes (Y UV₁) ≠ 0 →
    let P UV := physicalT3HybridPreparedOf G A u k (Y UV)
    let H := physicalT3HybridSampledShells G A u
    let L₀ := H.logOrder k (P UV₀)
    let dif r := H.logOrder k (P UV₁) (r + 1) - L₀ (r + 1)
    Summable (fun r => ‖grassmannScalarPart G.modes (dif r)‖) →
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
    let ordinary := finiteVolumeBBFGridOrderChart Γ G.modes τ g₀ κ ρ s cg hρ hs 1 U
    let vac r := grassmannScalarPart G.modes (finiteVolumeBBFGridLogCoefficient
      (finiteVolumeBBFGridCovariance Γ τ G.grid g₀) LinearMap.id bulk r)
    Summable (fun r => ‖ordinary r‖) → Summable (fun r => ‖vac r‖) →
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
  intro Γ D τ s hs Y hScalar₀ hScalar₁ P H L₀ dif hVac e U V hU hEven wave bulk project hP₁ hP₀
    g₀ ordinary vac hOrd hVac₀ h g J order z hOrder hOut plane error hError receive chart
  obtain ⟨hNext₀, hNext₁, hRead⟩ :=
    physicalT3RegularMoment_centeredPrepared_succ_nonzero_of_ordinaryAndCenteredOrders G A u
      matched UV₀ UV₁ hUV₀ hUV₁ k κ ρ cg hκ hρ hcg site hScalar₀ hScalar₁ hVac e U V hU hEven
      hP₁ hP₀ hOrd hVac₀ hOrder hOut
  have hOdd (n : ℕ) (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → (ℤ × ℤ) ⧸ Γ)
      (hn : ¬Even (n + 2)) :
      sourcedJetChartDecode Γ e 2 κ ρ (s / 2) (∑' r, order z r) n a x = 0 := by
    have hZero : sourcedJetChartDecode Γ e 2 κ ρ s (0 : SourcedJetChart Γ) n a x = 0 := by
      simp [sourcedJetChartDecode]
    have h := sourcedBBFGridOrderChart_centered_tsum_sub_halfCarry_decode_odd_of_even Γ
      (cap := 2 * G.modes) τ e κ ρ s cg hκ hρ hs z J U V 0 a x hn hZero hOut
    simpa only [map_zero, sub_zero] using h
  refine ⟨(sourcedJetChartAlternating_sub_norm_le Γ e 2 κ ρ (s / 2) hρ (half_pos hs)
    (∑' r, order z r) plane).trans hError, ?_, hNext₀, hNext₁, ?_⟩
  · intro n a x hn
    dsimp only [chart, receive]
    rw [sourcedJetChartAlternating_decode]
    simp only [jetKernelOneStepAlternating, hOdd n _ _ hn, mul_zero, Finset.sum_const_zero]
  · dsimp only [project]
    rw [map_sub, infraredScale_succ, sourcedJetChartPolynomial_map]
    change _ = sourcedJetChartPolynomial Γ e κ ρ (s / 2) (2 * G.modes)
      (fun l x => G.projection D (k + 1) (wave l x)) (receive (∑' r, order z r))
    rw [show receive = sourcedJetChartAlternating Γ e 2 κ ρ (s / 2) hρ (half_pos hs) from rfl,
      sourcedJetChartPolynomial_alternating]
    exact hRead

end

end TiltedIsing.Impl.RG.Packet3
