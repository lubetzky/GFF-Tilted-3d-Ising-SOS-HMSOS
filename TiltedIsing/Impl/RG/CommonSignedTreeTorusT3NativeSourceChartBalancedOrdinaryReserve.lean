-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartBalancedMatchedPrefix
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartStoppedOrdinaryReserve
import Mathlib.Tactic.Positivity

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Grassmann Packet3 Transfer Weak51
open scoped InnerProductSpace

/-- The ordinary base and cold error cap pay the bulk budget of the balanced
stopped prefix. The initial and planar error allowances share the same price. -/
theorem nativeState_balancedSourcedCharts_through_stop_of_ordinaryPrefixCaps
    (H I lo κ ρ c₁ cΓ a K Cp rate rate' sMax bulkMax planarMax Aerr : ℝ)
    (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (ha : 0 < a) (hCp : 0 ≤ Cp)
    (hK : κ + a * Real.sqrt (Real.sqrt 2) ≤ K)
    (hRate' : 0 < rate') (hRates : rate' < rate) :
    0 ≤ sMax → 0 ≤ bulkMax → 0 ≤ planarMax → 0 ≤ Aerr →
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    let Λ := c₁ / cg
    let L := max Λ ((Cp / cg) * Classical.choose (sourcedChart_quotientPoint_uniform hH hlo ha))
    50 * Real.sqrt cg ≤ ρ →
    ∃ C ≥ 0, ∃ d₀ > 0, ∃ ε > 0,
    ∀ {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
      (T : Packet8NativeTrajectoryAt hb hx w d), T.IsMatched →
    ∀ {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S),
    rgTorusShapeNorm S ≤ H → ‖jetAdaptedMomentumInverse T.native‖ ≤ I →
    ∀ (UV₀ UV₁ : Algebra G.modes), GrassmannEven UV₀ → GrassmannEven UV₁ →
    let Γ := torusFirstStepModePeriodLattice S
    let D := T.native
    let A := movingNativeChart T.outer
    let u := PhysicalT2BulkHistory.state A T.compensated
    let τ := G.flavorTwist D
    let s := infraredScale D.shell
    let N : ℝ := S.scale
    ∀ {n m : ℕ} (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ) (e : Fin m → (ℤ × ℤ) ⧸ Γ)
      (J : ℕ) (κWide baseMass coldMass bulkError planarError M initialPrice rateBulk ratePlane : ℝ)
      (Q Qplane Qwide : ℕ → FiniteVolumeJetChart Γ)
      (P Pwide : ℕ → SourcedJetChart Γ) (seed : SourcedJetChart Γ)
      (plane : ℕ → ℕ → SourcedJetChart Γ),
    0 ≤ bulkError → 0 ≤ planarError → 0 ≤ M → M ≤ ε → initialPrice ≤ ε →
    rate ≤ rateBulk → rate ≤ ratePlane → s 0 ≤ sMax →
    0 ≤ coldMass → coldMass ≤ d₀ → L * baseMass ≤ 1 / 4 →
    bulkError ≤ bulkMax → planarError ≤ planarMax →
    let price := max initialPrice ((2 * Λ * bulkError + planarError) * M)
    let wave l z := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ G.grid) l.1 l.2 z
    let project j := ExteriorAlgebra.map (G.projection D j)
    let aug UV j := grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV j)
    let prep UV j := physicalT3NativeRegularPrepared G A u UV j
    let read j v := sourcedJetChartPolynomial Γ e κ ρ (s j) (2 * G.modes) wave v
    let Good j v :=
      aug UV₀ j ≠ 0 ∧ aug UV₁ j ≠ 0 ∧
      (∀ n α z, ¬Even (n + 2) → sourcedJetChartDecode Γ e 2 κ ρ (s j) v n α z = 0) ∧
      (∀ n α z, ¬ InfraredBalancedLabels (fun i => (α i).1) →
        sourcedJetChartDecode Γ e 2 κ ρ (s j) v n α z = 0) ∧
      project j (prep UV₁ j - prep UV₀ j) = project j (read j v)
    let growth (j : ℕ) := (7 / 3 : ℝ) ^ j
    Good 0 seed → ‖seed - P 0‖ ≤ initialPrice * Real.exp (-rate * Real.sqrt (N * s 0)) →
    (∀ j ≤ J, lo ≤ N * s j ∧ ‖P j‖ ≤ growth j * M) →
    (∀ j ≤ J, max ‖Q j‖ ‖Qplane j‖ ≤ baseMass + Aerr * coldMass) →
    (∀ j < J,
      SourceRGShellBounds D j K c₁ cΓ (T.shells j) ∧
      (∀ (l r : JetLeg) (z : ℤ × ℤ),
        ‖(sourceRGShellPairing D (T.shells j)).value (l, z) (r, 0)‖ *
          jetKernelOneStepLineWeight K (s j) z ≤ Cp * s j ^ (1 + (l.2.order + r.2.order))) ∧
      WitnessGridChartBalanced (Q j) ∧ project j (prep UV₀ j) = project j (G.read D κ ρ j (Q j)) ∧
      ‖Q j - Qplane j‖ ≤ bulkError * Real.exp (-rateBulk * Real.sqrt (N * s j)) ∧
      finiteVolumeJetChartDecode Γ κ ρ (s j) (Qplane j) =
        finiteVolumeJetChartDecode Γ κWide ρ (s j) (Qwide j) ∧
      sourcedJetChartDecode Γ e 2 κ ρ (s j) (P j) =
        sourcedJetChartDecode Γ e 2 κWide ρ (s j) (Pwide j) ∧
      let hs : 0 < s j := div_pos D.shell.dStar.property (by positivity)
      let cov := finiteVolumeJetBBFUnitPairing Γ τ (T.shells j) (s j) (cg * s j)
      let reserved (r : ℕ) := ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
        ∑ dg : Fin (r + 1) → Fin (2 * G.modes),
          sourcedBBFReservedColorChartSum Γ τ e κ κWide ρ (s j) cg hρ hs
            (T.prescription.normalization j) cov (fun i => (dg i).val)
            (fun i => if a i then .sourced m e (Pwide j) else .bulk (Qwide j))
      Summable (fun r => ‖reserved r‖) ∧ Summable (fun r => ‖plane j r‖) ∧
      ‖(∑' r, reserved r) - ∑' r, plane j r‖ ≤
        planarError * Real.exp (-ratePlane * Real.sqrt (N * s j)) * (growth j * M) ∧
      sourcedJetChartDecode Γ e 2 κ ρ (s j / 2)
        (sourcedJetChartAlternating Γ e 2 κ ρ (s j / 2) hρ (half_pos hs) (∑' r, plane j r)) =
        sourcedJetChartDecode Γ e 2 κ ρ (s (j + 1)) (P (j + 1))) →
    ∃ chart : ℕ → SourcedJetChart Γ, chart 0 = seed ∧ ∀ j ≤ J,
      Good j (chart j) ∧
      L * max ‖Q j‖ ‖Qplane j‖ + L * s j ^ 2 * max ‖chart j‖ ‖P j‖ ≤ 1 ∧
      ‖chart j - P j‖ ≤ growth j * (price * C * Real.exp (-rate' * Real.sqrt (N * s j))) := by
  intro hsMax hBulkMax hPlanarMax hAerr cg Λ L hWeight
  obtain ⟨C, hC, hStop⟩ := nativeState_balancedSourcedCharts_through_stop_of_scaledPlanarOrders
    H I lo κ ρ c₁ cΓ a K Cp rate rate' hH hI hlo hκ hρ hc₁ hcΓ ha hCp hK hRate' hRates hWeight
  have hcg : 0 < cg := hcΓ.trans_le (le_max_left _ _)
  have hΛ : 0 ≤ Λ := div_nonneg hc₁.le hcg.le
  have hL : 0 ≤ L := hΛ.trans (le_max_left _ _)
  obtain ⟨d₀, hd₀, ε, hε, hReserve⟩ :=
    sourcedStopped_jointReserve_of_ordinaryPrefixCaps hL hC hsMax hΛ hBulkMax hPlanarMax hAerr
  refine ⟨C, hC, d₀, hd₀, ε, hε, ?_⟩
  intro F β x y hb hx w d T hMatched S G hShape hInv UV₀ UV₁ hEven₀ hEven₁ Γ D A u τ s N
    n m site e J κWide baseMass coldMass bulkError planarError M initialPrice rateBulk ratePlane
    Q Qplane Qwide P Pwide seed plane hBulkError hPlanarError hM hMCap hInitialPrice
    hRateBulk hRatePlane hsCap hCold hColdCap hBase hBulkErrorCap hPlanarErrorCap
    price wave project aug prep read Good growth hSeed hInitial hCaps hOrdinary hOrders
  have hs : 0 ≤ s 0 := div_nonneg D.shell.dStar.property.le (by positivity)
  obtain ⟨hOrd, hP, hForce, hJoint⟩ := hReserve Q Qplane J hs hsCap hCold hColdCap hBase hM
    hMCap hInitialPrice hBulkErrorCap hPlanarErrorCap hOrdinary
  have hPrefix j (hj : j ≤ J) :
      lo ≤ N * s j ∧ L * max ‖Q j‖ ‖Qplane j‖ ≤ 1 / 2 ∧ ‖P j‖ ≤ growth j * M :=
    ⟨(hCaps j hj).1, hOrd j hj, (hCaps j hj).2⟩
  have hPrice : 0 ≤ price :=
    (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by positivity) hΛ) hBulkError)
      hPlanarError) hM).trans hForce
  have hInitial' : ‖seed - P 0‖ ≤ price * Real.exp (-rate * Real.sqrt (N * s 0)) :=
    hInitial.trans (mul_le_mul_of_nonneg_right hP (Real.exp_pos _).le)
  with_reducible
    exact hStop T hMatched G hShape hInv UV₀ UV₁ hEven₀ hEven₁ site e J κWide (1 / 2) bulkError
      planarError M price rateBulk ratePlane Q Qplane Qwide P Pwide seed plane hBulkError
      hPlanarError hM hPrice hRateBulk hRatePlane hForce hJoint hSeed hInitial' hPrefix hOrders

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
