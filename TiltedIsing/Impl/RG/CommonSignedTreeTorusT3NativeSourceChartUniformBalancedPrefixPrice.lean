-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartBalancedOrdinaryReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedRegularOrders

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Grassmann Lozenge Packet3 Transfer Weak51
open scoped Classical ENNReal NNReal

/-- Choose the balanced prefix constants before the source support. The
support-dependent regular order construction only sets the torus-size floor.
Retain the actual restart price in the final chart error so that
shrinking the source amplitude also shrinks the estimate. -/
theorem nativeState_balancedSourcedCharts_through_stop_of_stoppedPlanarMass_uniformSupport_withPrice
    (H I lo κ ρ c₁ cΓ a K Cp sMax cap bulkMax Aerr : ℝ)
    (hH : 1 ≤ H) (hI : 1 ≤ I) (hlo : 0 < lo) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (ha : 0 < a) (hCp : 0 ≤ Cp)
    (hsMax : 0 < sMax) (hcap : 0 < cap)
    (hBulkMax : 0 ≤ bulkMax) (hAerr : 0 ≤ Aerr)
    (hKcap : κ + cap + a * Real.sqrt (Real.sqrt 2) ≤ K) :
    let cg := lastMode_physicalShellGramCost H I lo c₁ cΓ
    let Λ := c₁ / cg
    let L := max Λ ((Cp / cg) * Classical.choose (sourcedChart_quotientPoint_uniform hH hlo ha))
    50 * Real.sqrt cg ≤ ρ →
    ∃ c Lp q factor : ℝ, ∃ hc : 0 < c, c ≤ cap ∧ 0 ≤ Lp ∧ 0 < q ∧ 0 < factor ∧
    ∀ (rate rate' : ℝ), 0 < rate' → rate' < rate → rate ≤ q →
    ∃ C ≥ 0, ∃ d₀ > 0, ∃ ε > 0,
    ∀ (E : Finset CoefficientRgEdge), E.Nonempty → ∃ N₀ : ℕ,
    ∀ {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
      (T : Packet8NativeTrajectoryAt hb hx w d), T.IsMatched →
    ∀ {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S),
    rgTorusShapeNorm S ≤ H → N₀ ≤ S.scale → ‖jetAdaptedMomentumInverse T.native‖ ≤ I →
    ∀ (UV₀ UV₁ : Algebra G.modes), GrassmannEven UV₀ → GrassmannEven UV₁ →
    let Γ := torusFirstStepModePeriodLattice S
    let D := T.native
    let A := movingNativeChart T.outer
    let u := PhysicalT2BulkHistory.state A T.compensated
    let τ := G.flavorTwist D
    let s := infraredScale D.shell
    let N : ℝ := S.scale
    let e := fun i : Fin (Fintype.card E) =>
      selectedPatchFourierCoord ((Fintype.equivFin E).symm i).val.1
    let eQ := fun i => (e i : (ℤ × ℤ) ⧸ Γ)
    let χ := canonicalLegCharacter τ
    ∀ {n : ℕ} (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
      (J : ℕ) (baseMass coldMass bulkError M initialPrice rateBulk U : ℝ)
      (X : CoefficientRgFiniteSource E) (R : NNReal)
      (Q Qplane : ℕ → FiniteVolumeJetChart Γ)
      (P Pwide : ℕ → SourcedJetChart Γ) (seed : SourcedJetChart Γ),
    0 ≤ bulkError → 0 ≤ M → M ≤ ε → initialPrice ≤ ε →
    rate ≤ rateBulk → s 0 ≤ sMax →
    0 ≤ coldMass → coldMass ≤ d₀ → L * baseMass ≤ 1 / 4 → bulkError ≤ bulkMax →
    Λ * U + ((Cp / cg) * factor) * s 0 ^ 2 * M ≤ 1 →
    let V := sourceRGSourceFreeInput D T.shells T.prescription T.compensated
    let field k n := sourceRGSourceFieldDifference D T.shells T.prescription T.compensated T.sourceField k X (n+2)
    let row k : SourcedJetRows Γ := fun n α z =>
      (∏ i, χ (α i) (infraredTorusImageEquiv Γ (z i, 0))) *
        planarSourcedPeriodization Γ (fun _ a i => (χ (a i)).compAddMonoidHom Γ.subtype) (field k) n α z
    ∀ (hV : ∀ j, (V j).FiniteAt (κ+c) ρ (s j)),
    let Qwide j := G.periodize D (add_nonneg hκ.le hc.le) hρ j (V j) (hV j)
    let wave l z := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ G.grid) l.1 l.2 z
    let project j := ExteriorAlgebra.map (G.projection D j)
    let aug UV j := grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV j)
    let prep UV j := physicalT3NativeRegularPrepared G A u UV j
    let read j v := sourcedJetChartPolynomial Γ eQ κ ρ (s j) (2 * G.modes) wave v
    let Good j v :=
      aug UV₀ j ≠ 0 ∧ aug UV₁ j ≠ 0 ∧
      (∀ n α z, ¬Even (n + 2) → sourcedJetChartDecode Γ eQ 2 κ ρ (s j) v n α z = 0) ∧
      (∀ n α z, ¬ InfraredBalancedLabels (fun i => (α i).1) →
        sourcedJetChartDecode Γ eQ 2 κ ρ (s j) v n α z = 0) ∧
      project j (prep UV₁ j - prep UV₀ j) = project j (read j v)
    let growth (j : ℕ) := (7 / 3 : ℝ) ^ j
    Good 0 seed → ‖seed - P 0‖ ≤ initialPrice * Real.exp (-rate * Real.sqrt (N * s 0)) →
    (∀ j ≤ J, lo ≤ N * s j ∧ ‖P j‖ ≤ growth j * M) →
    (∀ j ≤ J, max ‖Q j‖ ‖Qplane j‖ ≤ baseMass + Aerr * coldMass) →
    (∀ j ≤ J,
      sourcedJetChartDecode Γ eQ 2 κ ρ (s j) (P j) = row j ∧
      sourcedJetChartDecode Γ eQ 2 (κ+c) ρ (s j) (Pwide j) = row j) →
    (∀ j < J,
      SourceRGShellBounds D j K c₁ cΓ (T.shells j) ∧
      (∀ (l r : JetLeg) (z : ℤ × ℤ),
        ‖(sourceRGShellPairing D (T.shells j)).value (l, z) (r, 0)‖ *
          jetKernelOneStepLineWeight K (s j) z ≤ Cp * s j ^ (1 + (l.2.order + r.2.order))) ∧
      WitnessGridChartBalanced (Q j) ∧ project j (prep UV₀ j) = project j (G.read D κ ρ j (Q j)) ∧
      ‖Q j - Qplane j‖ ≤ bulkError * Real.exp (-rateBulk * Real.sqrt (N * s j)) ∧
      finiteVolumeJetChartDecode Γ κ ρ (s j) (Qplane j) =
        finiteVolumeJetChartDecode Γ (κ+c) ρ (s j) (Qwide j) ∧
      ((V j).normAt (κ+c) ρ (s j)).toReal ≤ U ∧
      planarSourcedJetRowNorm e (field j) 2 (κ+c) ρ (s j) ≤ ENNReal.ofReal (growth j * M) ∧
      let ζ := T.prescription.normalization j
      ζ ≠ 0 ∧ (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) +
        4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1 ∧
      SourceRGOrdinaryWickWordBudget (sourceRGPairing D T.shells j)
        (T.runningSourceInput j E) ρ (s j) ζ R) →
    ∃ chart : ℕ → SourcedJetChart Γ, chart 0 = seed ∧ ∀ j ≤ J,
      Good j (chart j) ∧
      L * max ‖Q j‖ ‖Qplane j‖ + L * s j ^ 2 * max ‖chart j‖ ‖P j‖ ≤ 1 ∧
      ‖chart j - P j‖ ≤ growth j * (max initialPrice ((2 * Λ * bulkError + Lp) * M) * C *
        Real.exp (-rate' * Real.sqrt (N * s j))) := by
  intro cg Λ L hDegree
  obtain ⟨c, Lp, q, factor, hc, hcCap, hLp, hq, hf, hRegular⟩ :=
    runningSource_stoppedRegularOrders_of_pinnedMass H I lo κ c₁ cΓ a sMax cap
      hH hI hlo hκ hc₁ hcΓ ha hsMax hcap
  refine ⟨c, Lp, q, factor, hc, hcCap, hLp, hq, hf, ?_⟩
  intro rate rate' hRate' hRates hRateQ
  have hK : κ + c + a * Real.sqrt (Real.sqrt 2) ≤ K :=
    (add_le_add (add_le_add le_rfl hcCap) le_rfl).trans hKcap
  have hKN : κ + a * Real.sqrt (Real.sqrt 2) ≤ K := by linarith only [hK, hc.le]
  obtain ⟨C, hC, d₀, hd₀, ε, hε, hStop⟩ :=
    nativeState_balancedSourcedCharts_through_stop_of_ordinaryPrefixCaps
      H I lo κ ρ c₁ cΓ a K Cp rate rate' sMax bulkMax Lp Aerr
      hH hI hlo hκ.le hρ hc₁ hcΓ ha hCp
      hKN hRate' hRates
      hsMax.le hBulkMax hLp hAerr hDegree
  refine ⟨C, hC, d₀, hd₀, ε, hε, ?_⟩
  intro E hE
  obtain ⟨N₀, hRegular⟩ := hRegular E hE
  refine ⟨N₀, ?_⟩
  intro F β x y hb hx w d T hMatched S G hShape hN hInv UV₀ UV₁ hEven₀ hEven₁
    Γ D A u τ s N e eQ χ n site J baseMass coldMass bulkError M initialPrice rateBulk U X R
    Q Qplane P Pwide seed hBulkError hM hME hInitPrice hRateBulk hs₀ hCold hColdCap hBase hBcap
    hActivity V field row hV Qwide wave project aug prep read Good growth
    hSeed hInit hCaps hOrdinary hDecode hRegularCaps
  have hWide : 0 ≤ κ+c := add_nonneg hκ.le hc.le
  have hEach j (hj : j < J) := by
    obtain ⟨hShell, hPoint, _, _, _, _, hNorm, hMass, hζ, hArity, hWick⟩ :=
      hRegularCaps j hj
    exact hRegular T hInv G hShape hN j K Cp ρ hρ hs₀ (hCaps j hj.le).1 hCp hK hShell hPoint
      hζ hArity X R U M hM hWide (hV j) (Pwide j) (P (j+1)) (hDecode j hj.le).2
      (hDecode (j+1) (Nat.succ_le_of_lt hj)).1 hNorm hMass hActivity hWick
  -- The actual planar orders are only used at shells before the stop.
  classical
  let plane j := if hj : j < J then (hEach j hj).choose else fun _ => 0
  obtain ⟨chart, hZero, hChart⟩ := hStop T hMatched G hShape hInv UV₀ UV₁ hEven₀ hEven₁
    site eQ J (κ+c) baseMass coldMass bulkError Lp M initialPrice rateBulk q
    Q Qplane Qwide P Pwide seed plane hBulkError hLp hM hME hInitPrice hRateBulk hRateQ
    hs₀ hCold hColdCap hBase hBcap le_rfl hSeed hInit hCaps hOrdinary (by
      intro j hj
      obtain ⟨hShell, hPoint, hBal, hRead, hErr, hBulkDecode, _, _, _, _, _⟩ := hRegularCaps j hj
      refine ⟨hShell, hPoint, hBal, hRead, hErr, hBulkDecode,
        (hDecode j hj.le).1.trans (hDecode j hj.le).2.symm, ?_⟩
      dsimp only [plane]
      rw [dite_eq_left hj]
      exact (hEach j hj).choose_spec)
  exact ⟨chart, hZero, hChart⟩

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
