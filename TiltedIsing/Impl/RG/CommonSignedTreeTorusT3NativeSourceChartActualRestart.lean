-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartOrdinaryLog
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartVacuumReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartNormalizedReadout

/-! # One successor of the actual sourced prepared history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer
open scoped FirstSourceGaussianBanach

noncomputable section

local instance restartChartReadoutSpace (n : ℕ) : NormedSpace ℂ (Algebra n) :=
  (FirstSourceGaussianBanach.externalAlgebra n).toNormedSpace

local instance restartChartReadoutNorm (Γ : AddSubgroup (ℤ × ℤ)) (n : ℕ) :
    Norm (SourcedJetChart Γ →L[ℂ] Algebra n) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℂ)

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- Both regular moments remain nonzero in the scalar sector when the
same signed chart sums identify their centered prepared successor. -/
theorem physicalT3RegularMoment_centeredPrepared_succ_nonzero_of_chartSums
    (UV₀ UV₁ W : Algebra G.modes) (z₀ : ℂ) (hW : IsNilpotent W) (k : ℕ)
    (κ ρ cg : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hcg : 0 < cg) {m n : ℕ}
    (site : Fin n ≃ FiniteVolumeBBFGridLeg (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let D := physicalNativeShellChart A
    let τ := G.flavorTwist D
    let s := infraredScale D.shell k
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let Y (UV : Algebra G.modes) := physicalT3RegularMoment G A u UV k
    GrassmannEven (Y UV₀) → GrassmannEven (Y UV₁) →
    grassmannScalarPart G.modes (Y UV₀) ≠ 0 → grassmannScalarPart G.modes (Y UV₁) ≠ 0 →
    let P UV := physicalT3HybridPreparedOf G A u k (Y UV)
    IsNilpotent (P UV₀) → IsNilpotent (P UV₁) →
    let H := physicalT3HybridSampledShells G A u
    let L₀ := H.logOrder k (P UV₀)
    let dif r := H.logOrder k (P UV₁) (r + 1) - L₀ (r + 1)
    Summable (fun r => ‖L₀ r‖) → HasSum L₀ (z₀ • 1 + W) →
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
  intro Γ D τ s hs Y hEven₀ hEven₁ hScalar₀ hScalar₁ P hNil₀ hNil₁ H L₀ dif hSum₀ hBase hVac
    e U V hU hEven wave bulk project hP₁ hP₀ h g J order z hOrder hOut
  let ψ l x := G.projection D (k + 1) (wave l x)
  let read := sourcedJetChartPolynomial Γ e κ ρ (s / 2) (2 * G.modes) ψ
  let vac r := grassmannScalarPart G.modes (dif r)
  let ret r := dif r - vac r • 1
  have hRet (r : ℕ) : ret r = read (order 1 r) := by
    have hr := physicalT3PreparedStep_logOrder_sub_eq_carriedChart_add_scalar_of_even
      G A u k r (P UV₁) (P UV₀) κ ρ cg hρ hcg site e U V hU hEven hP₁ hP₀
    change dif r = read (order 1 r) + vac r • 1 at hr
    exact sub_eq_of_eq_add hr
  let L : SourcedJetChart Γ →L[ℂ] Algebra G.modes :=
    ⟨read, sourcedJetChartPolynomial_continuous Γ e κ ρ (s / 2) (2 * G.modes) ψ⟩
  have hRetSum : Summable (fun r => ‖ret r‖) := (hOrder.mul_left ‖L‖).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun r => by rw [hRet]; exact L.le_opNorm (order 1 r))
  have hsVac : HasSum vac (∑' r, vac r) := hVac.of_norm.hasSum
  obtain ⟨hM₀, hM₁, hNormalized⟩ :=
    physicalT3PreparedStep_carriedChart_eq_normalized_sub_of_sampledSums
      G A u k (P UV₀) (P UV₁) W z₀ (∑' r, vac r) hNil₀ hNil₁ hW
      Γ e κ ρ s (2 * G.modes) hκ hρ hs ψ (order 1) 0
      hSum₀ hBase hVac hsVac hRetSum hOrder.of_norm hRet
  simp only [map_zero, sub_zero] at hNormalized
  have hNext (UV : Algebra G.modes) (hEven : GrassmannEven (Y UV))
      (hScalar : grassmannScalarPart G.modes (Y UV) ≠ 0)
      (hM : grassmannScalarPart G.modes (physicalT3PreparedStep G A u k (P UV)) ≠ 0) :
      grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV (k + 1)) ≠ 0 := by
    rw [physicalT3RegularMoment_succ_eq_hybridStep,
      physicalT3HybridStep_eq_smul_preparedStep G A u k _ hEven hScalar,
      map_smul, smul_eq_mul]
    exact mul_ne_zero hScalar hM
  refine ⟨hNext UV₀ hEven₀ hScalar₀ hM₀, hNext UV₁ hEven₁ hScalar₁ hM₁, ?_⟩
  exact physicalT3RegularMoment_centeredPrepared_succ_eq_rescaledChart_of_normalized_sub
    G A u UV₀ UV₁ k Γ τ e κ ρ s cg hρ hs J
    (fun _ a i => if a i then .sourced m e V else .bulk U) wave
    hEven₀ hEven₁ hScalar₀ hScalar₁ hOrder.of_norm hOut hNormalized

end

end TiltedIsing.Impl.RG.Packet3
