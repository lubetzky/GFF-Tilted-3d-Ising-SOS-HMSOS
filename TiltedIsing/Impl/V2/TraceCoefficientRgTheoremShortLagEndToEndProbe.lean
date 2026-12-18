-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgTheoremShortLagEndToEndProbe
import all TiltedIsing.Impl.RG.CoefficientRgTheoremShortLagEndToEndProbe
public import TiltedIsing.Impl.V2.TraceShortLagDressing
public import TiltedIsing.Impl.V2.TraceDensityShortLagChecklist
public import TiltedIsing.Impl.V2.TraceDensityShortLagStrengthenedComparison
public import TiltedIsing.Impl.V2.TraceDensityShortLagWardChecklistClosure
public import TiltedIsing.Impl.V2.TraceRouteBReferenceNativeDifferenceCommonScale
public import TiltedIsing.Impl.V2.TraceFiniteWindowStagedBindersOnShortLag
public import TiltedIsing.Impl.V2.TraceFiniteWindowTransportedShellLimitsOnLeaf


public import TiltedIsing.Impl.Dimers.Input2Holds

public import TiltedIsing.Impl.Dimers.Input3Holds

public import TiltedIsing.Impl.RG.RouteBAtomicMarkedBudget

public import TiltedIsing.Impl.RG.DensityShortLagChecklist

public import TiltedIsing.Impl.RG.DensityShortLagStrengthenedComparison

public import TiltedIsing.Impl.RG.DensityShortLagWardChecklistClosure

public import TiltedIsing.Impl.RG.SelectedShortLagAnchoredShell

public import TiltedIsing.Impl.RG.RouteBReferenceNativeDifferenceCommonScale

public import TiltedIsing.Impl.RG.RouteBPeriodInputs

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedLocalizedIncoming

import TiltedIsing.Impl.RG.RouteBReferenceUVOn

import TiltedIsing.Impl.RG.RouteBLatticeUV

import TiltedIsing.Impl.RG.RouteBTestedMajorant

import TiltedIsing.Impl.RG.NativeLatticeTelescope

import TiltedIsing.Impl.RG.RouteBProjectedBandReadCanonical

import all TiltedIsing.Impl.RG.FiniteWindowTransportedShellLimitsOnLeaf

import TiltedIsing.Impl.RG.FiniteWindowStagedBindersOnShortLag

import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioShortLagRobust

import TiltedIsing.Impl.RG.NativeFixedPeriodSelectedCancellationOn

import TiltedIsing.Impl.RG.ReferenceNativeCancellationCoreDFCompactOn

import TiltedIsing.Impl.Reference.ContinuumSelectedParameters

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge MeasureTheory FiniteWindow.TwoRun Metric Set

open Packet3 Packet3.Item5PrescribedExpansion FiniteWindow

open TiltedIsing.Impl.Brouwer TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.TwoBlock

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open scoped ENNReal NNReal ContDiff RealInnerProductSpace SchwartzMap Topology

local instance traceShortLagEndToEndOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Trace selection variant of the declaration at `CoefficientRgTheoremShortLagEndToEndProbe.lean`. -/
theorem shortLagRouteBRows_of_commonScale_forTrace
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (F : Family) (hF : Admissible F) (L r : ℝ) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      traceShortLagPickV2_1_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    (hRouteBH3 : ShortLagRouteBH3On (I F hF) L r) →
    ShortLagRouteBRows (I F hF) L r := by
  intro ε hε hsmall hSelected I hRouteBH3
  obtain ⟨C, hCommon⟩ :=
    packet8RouteBReferenceNativeDifferenceCommonScaleOn_selectedShortLag_forTrace
      hBulk hL hksw hPrinted F hF L
  obtain ⟨k, e, δ, κVac, bVac, hk, _, _, _, he, hδ, hδε, V, hCommon⟩ := hCommon
  let prices := packet8RouteBItem5PricesAt (I F hF).hRun.support
    (packet8RouteBEndpointRate (I F hF).hRun.support)
    ⟨C.κ, C.κ_pos⟩ ⟨C.c₁, C.c₁_pos⟩ ⟨C.cΓ, C.cΓ_pos⟩
  let c₁ := prices.1.val
  let cΓ := prices.2.1.val
  let κ₀ := prices.2.2.val
  let d := packet8RouteBItem5FloorAt (I F hF).hRun.support
    (packet8RouteBEndpointRate (I F hF).hRun.support)
    ⟨C.κ, C.κ_pos⟩ ⟨C.c₁, C.c₁_pos⟩ ⟨C.cΓ, C.cΓ_pos⟩
  refine ⟨c₁, cΓ, κ₀, 1, 1, 1, 1, e, prices.1.property, prices.2.1.property,
    prices.2.2.property, by norm_num, by norm_num, by norm_num, by norm_num, he, ?_⟩
  have hTransport (Ac Ac' : AdaptedInfraredCutoffData) (h : Ac = Ac')
      (Z : Item5PrescribedExpansion (physicalKernelChart Ac false))
      (hCost : Packet8RouteBItem5CostAt (physicalKernelChart Ac false) c₁ cΓ κ₀ 1 1 1 1 k d e)
      (hRef : Packet8RouteBReferenceRowsAt Z c₁ cΓ 1 1 1 1 k d δ) :
      Packet8RouteBItem5CostAt (physicalKernelChart Ac' false) c₁ cΓ κ₀ 1 1 1 1 k d e ∧
        Packet8RouteBReferenceRowsAt
          ((h ▸ Z) : Item5PrescribedExpansion (physicalKernelChart Ac' false))
          c₁ cΓ 1 1 1 1 k d δ := by
    cases h
    exact ⟨hCost, hRef⟩
  unfold Packet8AtomicEventuallyOn at hCommon ⊢
  have hH3 := hRouteBH3
  unfold ShortLagRouteBH3On Packet8AtomicEventuallyOn at hH3
  refine (hCommon.and hH3).mono ?_
  rintro β₀ ⟨hAt, h3At⟩ hbase β hβ hb x y hx hd
  obtain ⟨i, hi, hCost, hw, hPin, hfin, E, M, hM, hE, ell, hEll,
    hNative, hRef, ⟨K, hDiff⟩, hEnv⟩ := hAt hbase β hβ hb x y hx hd
  have h3 := h3At hbase β hβ hb x y hx hd i hi (V ⟨_, hw⟩) hfin hPin ell hEll
  obtain ⟨hCost, hRef⟩ := hTransport _ _ hi _ hCost hRef
  exact ⟨k, d, _, ell, δ, K, hEll, hδ.le, hδε, hCost, hRef, h3, hNative, hDiff⟩

/-- Trace selection variant of the declaration at `CoefficientRgTheoremShortLagEndToEndProbe.lean`. -/
theorem shortLagProbe_densityRowsAndClosed_forTrace
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let hBulk := weightedBulkLocalStatisticsInput_holds
    let hL := freeLiquidLawExistenceInput_holds
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      traceShortLagPickV2_1_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    (∀ F hF, ∃ K C θ E : ℝ, 1 ≤ C ∧ 0 < θ ∧ θ < (2 : ℝ) ^ (-(3 / 4 : ℝ)) ∧
      Packet8AtomicPhysicalShortLagOn (I F hF) K C θ E) ∧
    (∀ F hF, let P := I F hF
      ∃ r rho, Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P.hRun.selection.P) r rho ∧
        ∀ i w, EqOn (rho i w) (fun _ => 1) (ball 0 r)) := by
  intro hBulk hL ε hε hsmall hSelected I
  exact packet8_shortLagLeaf_rows_and_closed_of_checklist_forTrace hksw hPrinted
      (fun F hF => packet8_shortLagPrimitiveComparison_on_canonicalSelection_forTrace
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds
        hksw hPrinted ε hε hsmall)
      (packet8_shortLagLeaf_wardClauses_of_approvedInputs_forTrace hksw hPrinted)

/-- Trace selection variant of the declaration at `CoefficientRgTheoremShortLagEndToEndProbe.lean`. -/
theorem shortLagProbe_referenceComponents_of_calibration_forTrace
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (F : Family) (hF : Admissible F) (C : ℝ) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let P := (traceShortLagPickV2_1_of_approvedInputs hF hL
      honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds
      hksw hPrinted ε hε hsmall).choose
    Packet9SelectedScaleBelowTerminalShellCapOn P hPrinted ε hε hsmall →
    ShortLagProbeReferenceCalibrationOn P C → Packet9AtomicMatchedReferenceComponentsNear P C := by
  intro ε hε hsmall P hCap hCalibration
  have hNative : Packet9SelectedNativeSourceShellByEdgeSetOn P :=
    (traceShortLagPickV2_1_of_approvedInputs hF hL honeycombTorusParitySignInput_holds
      hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall).choose_spec.2.2.2.2.2.2.2.1
  have hReferenceUV := packet9RouteBReferenceUVBound_on_selected P C ε hε hsmall
  have hShell := packet9StagedTransportedShellLimits_on_canonicalLeaf_forTrace hBulk hL hksw hPrinted C F hF
  have hWard := packet9_fixedPeriodCancellation_on_selectedTrace P C
  have hStaged := on_selectedTrace_of_chartUniform P C
    (fun D u _ => ∀ (G : GMT20WardTorusParameters) (χ : ReferenceLatticeProfile)
        {w δ : ℝ}, ReferenceLatticeWardHasGaussianWidth G w → 0 < δ → δ ≤ w →
        ∀ (K : Set (Matrix (Fin 2) (Fin 2) ℝ)), IsCompact K →
        (∀ S ∈ K, referenceLatticeVolume S = 1) →
        ∀ (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (V₀ : ℝ), S₀ ∈ K → 1 ≤ V₀ →
        ∀ hB₀ : (Real.sqrt V₀ • S₀).det ≠ 0,
        ∀ c, Packet9NativeFixedPeriodCancellationAllPeriodOn D u c →
        Packet9StagedTransportedShellLimits D u c →
        ∀ᶠ g : ℂ in 𝓝 (0 : ℂ), Packet9ReferenceTestedTelescope D u G χ
          (fun _ : ℕ => Real.sqrt V₀ • S₀) (fun _ => hB₀) c g)
    (by
      let M := P.hRun.selection.P
      obtain ⟨σ, hσ, hBall⟩ := packet9UVPhysicalBall_on_vacuumPacket M
      let terminal := packet9TerminalShellAnalyticEventual_on_member_of_proposition10
        P.hRun.support.val P.hRun.support.property hPrinted ε hε hsmall
      obtain ⟨ρ, hρ, hTerminal⟩ := terminal.choose_spec.2 M hCap
      obtain ⟨d, hd, hBinders⟩ :=
        packet9StagedTelescopeBinders_on_shortLag_forTrace hBulk hL hksw hPrinted F hF
      refine ⟨min (σ : ℝ) (min ρ d), lt_min (NNReal.coe_pos.mpr hσ) (lt_min hρ hd), ?_⟩
      intro i u hu _ G χ w δ hG hδ hw K hK hvol S₀ V₀ hS₀ hV₀ hB₀ c hWardAt hShellAt
      have huσ : ‖(u : ℂ)‖₊ < σ := by
        apply NNReal.coe_lt_coe.mp
        rw [coe_nnnorm, Complex.norm_real, Real.norm_eq_abs]
        exact hu.trans_le (min_le_left _ _)
      have huρ := hu.trans_le ((min_le_right _ _).trans (min_le_left ρ d))
      have hud := hu.trans_le ((min_le_right _ _).trans (min_le_right ρ d))
      have hWidth : packet7InitialRadius (packet7C3SelectedChart M i) / 2 ≤ 1 :=
        (packet7C3SelectedChart_gaussianWidth_mem_compact M i).2.2.trans (by norm_num)
      exact packet9ReferenceTestedTelescope_of_stagedJetEstimates
        (q := 7 / 10) (by norm_num) (by norm_num) _ u G χ c hG hδ hw K hK hvol
        S₀ V₀ hS₀ hV₀ hB₀ hWidth huσ (hBall i) (hTerminal i) huρ hWardAt hShellAt
        (fun J => (hBinders i u hud _ J).1) (fun J => (hBinders i u hud _ J).2.1)
        (fun J => (hBinders i u hud _ J).2.2.1) (fun J => (hBinders i u hud _ J).2.2.2))
  unfold ShortLagProbeReferenceCalibrationOn Packet8AtomicEventuallyOn at hCalibration
  unfold Packet8AtomicEventuallyOn at hShell hWard hStaged hReferenceUV
  unfold Packet9AtomicMatchedReferenceComponentsNear Packet8AtomicEventuallyOn
  filter_upwards [hCalibration, hShell, hWard, hStaged, hNative, hReferenceUV]
    with β₀ hCalibrationAt hShellAt hWardAt hStagedAt hNativeAt hReferenceUVAt
  intro hbase β hβ hb x y hx
  dsimp only
  intro hd
  obtain ⟨B₀, hUV, hShellRead, G, w, δ, χ, K, S₀, V₀, hG, hδ, hw, hK, hvol,
    hS₀, hV₀, hB₀, hCalibratedRows⟩ := hCalibrationAt hbase β hβ hb x y hx hd
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF
    P.toPacket10SectorLawStoppedProducerInputsOn β₀ hβ hb hx
  let B := packet8_traced_bulk_of_nativeResponseOn A B₀ hUV hShellRead
  have hNativeShell := hNativeAt hbase β hβ hb x y hx
  have hLattice := packet9NativeLatticeTestedTelescope_of_sourceShellByEdgeSet B A.trajectory
    hNativeShell ⟨hUV, hShellRead⟩
  have hLatticeUV := packet9RouteBLatticeUVBound_of_sourceShellByEdgeSet A.trajectory B
    hNativeShell hUV
  have hUVAt := hReferenceUVAt hbase β hβ hb x y hx hd
  have hNear := hStagedAt hbase β hβ hb x y hx (Classical.choice hd) G χ
    hG hδ hw K hK hvol S₀ V₀ hS₀ hV₀ hB₀ _
    (hWardAt hbase β hβ hb x y hx (Classical.choice hd)).1
    (hShellAt hbase β hβ hb x y hx hd)
  refine ⟨B₀, hUV, hShellRead, G, w, δ, χ, K, S₀, V₀, hG, hδ, hw, hK, hvol,
    hS₀, hV₀, hB₀, hNear.mono ?_⟩
  intro g hReference
  obtain ⟨hLowShell, hRecurrence⟩ := hCalibratedRows g hReference
  exact ⟨hReference, packet9TestedMajorant_of_subwordRecurrence hLattice hReference
    (packet9RouteB_periodInputs_of_bounds hLatticeUV hUVAt hLowShell) hRecurrence⟩

end TiltedIsing.Impl.RG.Weak51
