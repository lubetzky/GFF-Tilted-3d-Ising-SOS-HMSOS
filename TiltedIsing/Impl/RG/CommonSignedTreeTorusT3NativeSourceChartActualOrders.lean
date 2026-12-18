-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartActualRestart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartOrdinaryLog
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartVacuumReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartNormalizedReadout

/-! # One successor of the actual sourced prepared history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer
open scoped FirstSourceGaussianBanach

noncomputable section

local instance actualMomentChartReadoutSpace (n : ℕ) : NormedSpace ℂ (Algebra n) :=
  (FirstSourceGaussianBanach.externalAlgebra n).toNormedSpace

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

private theorem physicalT3HybridPreparedOf_isNilpotent_of_even
    (k : ℕ) (Y : Algebra G.modes) (hEven : GrassmannEven Y)
    (hY : grassmannScalarPart G.modes Y ≠ 0) : IsNilpotent (physicalT3HybridPreparedOf G A u k Y) := by
  let m := grassmannScalarPart G.modes Y
  have hUnit : grassmannScalarPart G.modes (m⁻¹ • Y) = 1 := by
    rw [map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ hY
  obtain ⟨hW, _⟩ := finiteVolume_exp_connectedInteraction _ (hEven.smul _) hUnit
  let B := bilinearForm G.modes (physicalT3HybridKinetic G A u k)
  have hB : IsNilpotent B := ⟨_, bilinearForm_pow_eq_zero _⟩
  have hComm : Commute (finiteVolumeConnectedInteraction (m⁻¹ • Y)) B :=
    ((bilinearForm_even _).commute _).symm
  exact (hComm.isNilpotent_add hW hB).map _

/-- A step of the actual prepared history with its two scalar nonvanishing
conditions. The source-free logarithm and its retained term are supplied
by the incoming ordinary chart orders. -/
theorem physicalT3RegularMoment_centeredPrepared_succ_nonzero_of_ordinaryAndCenteredOrders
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
    grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV₀ (k + 1)) ≠ 0 ∧
    grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV₁ (k + 1)) ≠ 0 ∧
    (project (k + 1) (physicalT3NativeRegularPrepared G A u UV₁ (k + 1)) -
      project (k + 1) (physicalT3NativeRegularPrepared G A u UV₀ (k + 1)) =
      sourcedJetChartPolynomial Γ e κ ρ (s / 2) (2 * G.modes)
        (fun l x => G.projection D (k + 1) (wave l x)) (∑' r, order z r)) := by
  intro Γ D τ s hs Y hScalar₀ hScalar₁ P H L₀ dif hVac e U V hU hEven wave bulk project hP₁ hP₀
    g₀ ordinary vac hOrd hVac₀ h g J order z hOrder hOut
  have hEven₀ : GrassmannEven (Y UV₀) := physicalT3_regularMoment_even_of_uvEven G A u UV₀ hUV₀ k
  have hEven₁ : GrassmannEven (Y UV₁) := physicalT3_regularMoment_even_of_uvEven G A u UV₁ hUV₁ k
  obtain ⟨hW, hSum₀, hBase⟩ :=
    physicalT3PreparedStep_ordinaryLog_hasSum_of_chartOrders G matched k (P UV₀) κ ρ cg hρ hcg U hU
      hP₀ hOrd hVac₀
  exact physicalT3RegularMoment_centeredPrepared_succ_nonzero_of_chartSums G A u UV₀ UV₁ _ _
    hW k κ ρ cg hκ hρ hcg site hEven₀ hEven₁ hScalar₀ hScalar₁
    (physicalT3HybridPreparedOf_isNilpotent_of_even G A u k _ hEven₀ hScalar₀)
    (physicalT3HybridPreparedOf_isNilpotent_of_even G A u k _ hEven₁ hScalar₁)
    hSum₀ hBase hVac e U V hU hEven hP₁ hP₀ hOrder hOut

end

end TiltedIsing.Impl.RG.Packet3
