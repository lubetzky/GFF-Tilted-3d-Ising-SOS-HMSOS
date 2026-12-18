-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedRegularOrdinary
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridPhase
import Mathlib.Tactic.Positivity

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Grassmann Packet3 Lozenge Transfer Weak51
open scoped Classical ENNReal

/-- The ordinary stopped comparison at the sampled calculus degree. The
wide bulk chart is explicitly the physical periodization used by regular
reserved orders on the same shell. -/
theorem nativePrepared_stoppedBulkComparison_of_uvSeed_and_inputCaps
    (C : JetFlowConstants) (hC : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (κ κWide H I lo hi cPlanar cap M Buv rateUV B E b : ℝ)
    (hκ : 0 < κ) (hκWide : κ ≤ κWide) (hWideRate : κWide ≤ C.κ)
    (hReserveRate : κ + cap ≤ C.κ)
    (hH : 0 < H) (hI : 1 ≤ I) (hlo : 0 < lo) (hPlanar : 0 < cPlanar) (hcap : 0 < cap)
    (hM : 0 ≤ M) (hBuv : 0 ≤ Buv) (hRateUV : 0 < rateUV) (hB : 0 < B) (hE : 0 ≤ E)
    (hb : 0 < b) (hbSmall : C.c₁ / C.cΓ * b ≤ 1)
    (hCost : lastMode_physicalShellGramCost H I lo C.c₁ cPlanar ≤ C.cΓ) :
    ∃ d₀ Aerr rate : ℝ, 0 < d₀ ∧ 0 ≤ Aerr ∧ 0 < rate ∧
    ∀ {F : Weak51.Family} {β x y : ℝ} {hβ : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
      (T : Packet8NativeTrajectoryAt hβ hx w d), T.IsMatched →
    ∀ {κFlow ρFlow r : ℝ} (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κFlow ρFlow),
    0 ≤ r → 0 ≤ d → d ≤ d₀ → flow.dBeta ≤ d →
    T.history = flow.flow.history → T.normalization.Z = flow.referenceNormalization →
    flow.UniformBounds B r →
    let D := T.native
    let A := movingNativeChart T.outer
    let V := T.compensated
    let u := PhysicalT2BulkHistory.state A V
    let input := PhysicalT2BulkHistory.input A V
    let bulk := sourceRGSourceFreeInput D T.shells T.prescription V
    let s := infraredScale D.shell
    let hρ := zero_lt_one.trans_le C.rho_ge_one
    ‖jetAdaptedMomentumInverse D‖ ≤ I →
    ((@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt C.κ C.ρ (s 0) ≤
      ENNReal.ofReal (E * d)) →
    (∀ j, (input j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal (M * d)) →
    (∀ j, SourceRGShellBounds D j C.κ C.c₁ cPlanar (T.shells j)) →
    ∀ (J : ℕ) {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S)
      (UV : Algebra G.modes), GrassmannEven UV →
    ∀ uv : ℂ, grassmannScalarPart G.modes UV = Complex.exp uv →
    ∀ selected : Fin 2 → Fin G.modes, PhysicalT3TerminalGeometry G A u selected J lo hi →
    rgTorusShapeNorm S ≤ H → H ^ 2 / 4 ≤ (S.scale : ℝ) →
    let err j := Aerr * d * Real.exp (-rate * Real.sqrt ((S.scale : ℝ) * s j))
    let proj j := ExteriorAlgebra.map (G.projection D j)
    ∀ (h₀ : (input 0).FiniteAt κ C.ρ (s 0))
      (U₀ : FiniteVolumeJetChart (torusFirstStepModePeriodLattice S)),
    WitnessGridChartBalanced U₀ →
    proj 0 (physicalT3NativeRegularPrepared G A u UV 0) = proj 0 (G.read D κ C.ρ 0 U₀) →
    ‖U₀ - G.periodize D hκ.le hρ 0 (input 0) h₀‖ ≤
      Buv * d * Real.exp (-rateUV * Real.sqrt ((S.scale : ℝ) * s 0)) →
    ∃ (hBulk : ∀ j ≤ J, (bulk j).FiniteAt κ C.ρ (s j))
      (hWide : ∀ j, (bulk j).FiniteAt κWide C.ρ (s j))
      (Q : ℕ → FiniteVolumeJetChart (torusFirstStepModePeriodLattice S)),
      (∀ j (hj : j ≤ J),
        let Qplane := G.periodize D hκ.le hρ j (bulk j) (hBulk j hj)
        let Qwide := G.periodize D (hκ.le.trans hκWide) hρ j (bulk j) (hWide j)
        WitnessGridChartBalanced (Q j) ∧
        proj j (physicalT3NativeRegularPrepared G A u UV j) = proj j (G.read D κ C.ρ j (Q j)) ∧
        ‖Q j - Qplane‖ ≤ err j ∧ max ‖Q j‖ ‖Qplane‖ ≤ b + Aerr * d ∧
        finiteVolumeJetChartDecode (torusFirstStepModePeriodLattice S) κ C.ρ (s j) Qplane =
          finiteVolumeJetChartDecode (torusFirstStepModePeriodLattice S) κWide C.ρ (s j) Qwide) ∧
      (∀ j, (bulk j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal b) ∧
      (∀ j < J, Summable (fun r => ‖physicalT3NativeRegularVacuumOrder G A u UV j r‖)) := by
  obtain ⟨d₀, Aerr, rate, hd₀, hAerr, hRate, hRun⟩ :=
    nativePrepared_matchedOrdinaryCharts_of_uvSeed_and_inputCaps C hC
      κ H I lo hi cPlanar cap M Buv rateUV B E b hκ hReserveRate
      hH hI hlo hPlanar hcap hM hBuv hRateUV hB hE hb hbSmall hCost
  refine ⟨d₀, Aerr, rate, hd₀, hAerr, hRate, ?_⟩
  intro F β x y hβ hx w d T hMatched κFlow ρFlow r flow hr hd hd₀ hFlowD hHistory hZ hFlow
    D A V u input bulk s hρ hInv hTrim hInput hShell J S G UV hEven uv hUV selected hGeo hShape
    hSize err proj h₀ U₀ hBal hRead hSeed
  obtain ⟨hBulk, Q, hQ, hNorm, hVac⟩ := hRun T hMatched flow hr hd hd₀ hFlowD hHistory hZ hFlow
    hInv hTrim hInput hShell J G UV hEven uv hUV selected hGeo hShape hSize h₀ U₀ hBal hRead hSeed
  let Γ := torusFirstStepModePeriodLattice S
  have hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  have hWide (j : ℕ) : (bulk j).FiniteAt κWide C.ρ (s j) :=
    (((bulk j).normAt_le_of_spatialWeight_le (hs j).le hWideRate).trans (hNorm j)).trans_lt
      ENNReal.ofReal_lt_top
  refine ⟨hBulk, hWide, Q, ?_, hNorm, hVac⟩
  intro j hj Qplane Qwide
  obtain ⟨hQBal, hQRead, hQErr, hQNorm⟩ := hQ j hj
  let phase (n : ℕ) (a : Fin (n+2) → JetLeg) (i : Fin (n+1)) :=
    finiteVolumeBBFGridRowPhase Γ (G.flavorTwist D) (a i.succ).1
  have hPhase (n : ℕ) (a : Fin (n+2) → JetLeg) (i : Fin (n+1)) (γ : Γ) : ‖phase n a i γ‖ = 1 :=
    finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ D.shell.p
      (torusFirstStepOrientationCharacter G.twist)⁻¹
      (fun z => by simp [torusFirstStepOrientationCharacter_norm]) (a i.succ).1 γ
  have hn := (bulk j).periodizedChart_norm_le Γ phase hPhase κ C.ρ (s j) hκ.le hρ (hs j) (hBulk j hj)
  have hw := (bulk j).periodizedChart_norm_le Γ phase hPhase κWide C.ρ (s j)
    (hκ.le.trans hκWide) hρ (hs j) (hWide j)
  have hbPlane : ‖Qplane‖ ≤ b := (ENNReal.ofReal_le_ofReal_iff hb.le).mp
    (hn.2.trans (((bulk j).normAt_le_of_spatialWeight_le (hs j).le (hκWide.trans hWideRate)).trans (hNorm j)))
  have hExp : Real.exp (-rate * Real.sqrt ((S.scale : ℝ) * s j)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hRate.le) (Real.sqrt_nonneg _))
  have hErr : err j ≤ Aerr * d :=
    mul_le_of_le_one_right (mul_nonneg hAerr hd) hExp
  exact ⟨hQBal, hQRead, hQErr, max_le (hQNorm.trans (add_le_add le_rfl hErr))
    (hbPlane.trans (le_add_of_nonneg_right (mul_nonneg hAerr hd))), hn.1.trans hw.1.symm⟩

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
