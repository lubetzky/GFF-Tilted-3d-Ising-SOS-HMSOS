-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedOrdinaryFiniteness
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartOrdinaryStopped
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedPhysicalShellReserves
import TiltedIsing.Impl.RG.CriticalFlowNativeSampledReserve
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
public import TiltedIsing.Impl.Transfer.LastModeMovingCommonSampler
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Grassmann Packet3 Weak51 Transfer
open scoped ENNReal InnerProductSpace

/-- Construct the ordinary quotient prefix in the matched sampled representative.
The physical Gram cost is used for the finite-volume bounds and the norm cap
uses the ordinary sampled calculus at the same degree weight. -/
theorem nativePrepared_matchedOrdinaryCharts_of_uvSeed_and_inputCaps
    (C : JetFlowConstants) (hC : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (κ H I lo hi cPlanar cap M Buv rateUV B E b : ℝ)
    (hκ : 0 < κ) (hReserveRate : κ + cap ≤ C.κ)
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
      (Q : ℕ → FiniteVolumeJetChart (torusFirstStepModePeriodLattice S)),
      (∀ j (hj : j ≤ J), WitnessGridChartBalanced (Q j) ∧
        proj j (physicalT3NativeRegularPrepared G A u UV j) = proj j (G.read D κ C.ρ j (Q j)) ∧
        ‖Q j - G.periodize D hκ.le hρ j (bulk j) (hBulk j hj)‖ ≤ err j ∧
        ‖Q j‖ ≤ b + err j) ∧
      (∀ j, (bulk j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal b) ∧
      (∀ j < J, Summable (fun r => ‖physicalT3NativeRegularVacuumOrder G A u UV j r‖)) := by
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  obtain ⟨_, Aerr, rate, ε, _, hAerr, hrate, hε, hChart⟩ :=
    physicalT3_nativeRegularCharts_of_uvSeed_and_stoppedShellBounds
      κ H lo hi I C.c₁ cPlanar cap M Buv rateUV hκ hH hlo hI
      C.c₁_pos hPlanar hcap hM hBuv hRateUV C.ρ hρ
  obtain ⟨d₁, hd₁, hSample⟩ := sampledInputCap_of_coldMatch C hC hB hE hb
  let d₀ := min (min d₁ ε) (min 1 (min (b / (M + 1)) ((1 / 192) / B)))
  have hd₀ : 0 < d₀ := by
    dsimp only [d₀]
    positivity
  refine ⟨d₀, Aerr, rate, hd₀, hAerr, hrate, ?_⟩
  intro F β x y hβ hx w d T hMatched κFlow ρFlow r flow hr hd hdCold hFlowD hHistory hNorm hFlow
    D A V u input bulk s hρ' hInv hTrim hInput hShell J S G UV hEven uv hUV selected hGeo
    hShape hSize err proj h₀ U₀ hBal hRead hSeed
  have hd₁' : d ≤ d₁ := hdCold.trans ((min_le_left ..).trans (min_le_left ..))
  have hε' : d ≤ ε := hdCold.trans ((min_le_left ..).trans (min_le_right ..))
  have hd' : d ≤ min 1 (min (b / (M + 1)) ((1 / 192) / B)) :=
    hdCold.trans (min_le_right ..)
  have hBD : M * d ≤ b := by
    have h := (le_div_iff₀ (by positivity : 0 < M + 1)).mp
      (hd'.trans ((min_le_right ..).trans (min_le_left ..)))
    linarith only [h, hd]
  have hCold : B * flow.dBeta ^ 2 ≤ 1 / 192 := by
    have h := (le_div_iff₀ hB).mp (hd'.trans ((min_le_right ..).trans (min_le_right ..)))
    have hSq : flow.dBeta ^ 2 ≤ d :=
      (pow_le_pow_left₀ flow.dBeta_pos.le hFlowD 2).trans
        (by rw [pow_two]; exact mul_le_of_le_one_right hd (hd'.trans (min_le_left ..)))
    nlinarith only [h, mul_le_mul_of_nonneg_left hSq hB.le]
  have hGram : cPlanar ≤ C.cΓ := (le_max_left _ _).trans hCost
  have hShellC (j : ℕ) : SourceRGShellBounds D j C.κ C.c₁ C.cΓ (T.shells j) :=
    lastMode_sourceShellBounds_raiseGram hGram (hShell j)
  have hSampled := hSample T flow hr hd hd₁' hFlowD hHistory hNorm hFlow hTrim hShellC
  obtain ⟨_, hRes⟩ := T.nativeState_stoppedShellReserves_of_coldMatch_of_gramCost_le hMatched
    C hCost flow hNorm hFlow hCold J (fun j _ => hShell j)
  have hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  have hκLe : κ ≤ C.κ := (le_add_of_nonneg_right hcap.le).trans hReserveRate
  have hNative (j : ℕ) : (input j).normAt C.κ C.ρ (s j) ≤ ENNReal.ofReal b :=
    (hInput j).trans (ENNReal.ofReal_le_ofReal hBD)
  have hInput' (j : ℕ) : (input j).normAt (κ + cap) C.ρ (s j) ≤ ENNReal.ofReal (M * d) :=
    ((input j).normAt_le_of_spatialWeight_le (hs j).le hReserveRate).trans (hInput j)
  have hShell' (j : ℕ) :
      SourceRGShellBounds (physicalNativeShellChart A) j (κ + cap) C.c₁ cPlanar
        (PhysicalT2BulkHistory.shells A V j) := by
    rw [T.nativeShells_eq_shells hMatched]
    exact lastMode_sourceShellBounds_weakenWeight (add_nonneg hκ.le hcap.le) hReserveRate (hShell j)
  obtain ⟨hf, U, _, hU, hVac⟩ := hChart A V u T.nativeState_referenceHistory hInv J d hd hε'
    (fun j _ => hShell' j) hInput' (fun j hj => (hRes j hj).2.2.2.1.trans (by norm_num))
    (fun j hj => (hRes j hj).2.2.2.2.1) (fun j hj => (hRes j hj).2.2.2.2.2)
    G UV hEven uv hUV selected hGeo hShape hSize h₀ U₀ hBal hRead hSeed
  have hV : V.FiniteAt C.κ C.ρ (s 0) := by
    have hInit : input 0 = V := physicalT2_firstInput A V _
    rw [← hInit]
    exact (hNative 0).trans_lt ENNReal.ofReal_lt_top
  have hFin := T.nativeOrdinaryFiniteness_of_stoppedInputBounds hMatched C J hV
    (fun j hj => ⟨hShellC j, (hRes j hj).2.1⟩)
    (fun j _ => ⟨b, hb.le, hbSmall, hNative j, hSampled j⟩)
  have hDown (j : ℕ) (K : JetKernel D.shell.p) (hK : K.FiniteAt C.κ C.ρ (s j)) :
      K.FiniteAt κ C.ρ (s j) :=
    (K.normAt_le_of_spatialWeight_le (hs j).le hκLe).trans_lt hK
  have hBulk (j : ℕ) (_ : j ≤ J) : (bulk j).FiniteAt κ C.ρ (s j) :=
    hDown j (bulk j) ((hSampled j).trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨Q, hQ⟩ := T.nativePrepared_ordinaryPrefix_transport_of_finiteAt hMatched G UV
    hκ hρ J err (fun j _ => hf j) hBulk
    (fun j hj => by
      obtain ⟨hK, hL, hTK, hTL⟩ := hFin j hj
      exact ⟨hDown j _ hK, hDown j _ hL, hDown j _ hTK, hDown j _ hTL⟩)
    U (fun j hj => ⟨(hU j hj).1, (hU j hj).2.2, (hU j hj).2.1⟩)
  refine ⟨hBulk, Q, fun j hj => ?_, hSampled, hVac⟩
  obtain ⟨hQBal, hQRead, hQErr, hQNorm⟩ := hQ j hj
  refine ⟨hQBal, hQRead, hQErr, hQNorm.trans (add_le_add_left ?_ _)⟩
  let Γ := torusFirstStepModePeriodLattice S
  let θ := physicalTorusBoundary G
  have hθ (z : ℤ × ℤ) : ‖θ z‖ = 1 := by
    simp [θ, physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]
  let phase n (a : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) :=
    finiteVolumeBBFGridRowPhase Γ (G.flavorTwist D) (a i.succ).1
  have hPhase (n : ℕ) (a : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) (γ : Γ) :
      ‖phase n a i γ‖ = 1 :=
    finiteVolumeBBFGridRowPhase_flavorTwist_norm_eq_one Γ D.shell.p θ hθ (a i.succ).1 γ
  have hPer : ENNReal.ofReal ‖G.periodize D hκ.le hρ j (bulk j) (hBulk j hj)‖ ≤
      (bulk j).normAt κ C.ρ (s j) :=
    ((bulk j).periodizedChart_norm_le Γ phase hPhase κ C.ρ (s j)
      hκ.le hρ (hs j) (hBulk j hj)).2
  exact (ENNReal.ofReal_le_ofReal_iff hb.le).mp
    (hPer.trans (((bulk j).normAt_le_of_spatialWeight_le (hs j).le hκLe).trans (hSampled j)))

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
