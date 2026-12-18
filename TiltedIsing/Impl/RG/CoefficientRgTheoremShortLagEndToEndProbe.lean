-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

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

local instance shortLagEndToEndOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The five Route B estimates that share prices and expansions. -/
@[expose] def ShortLagRouteBRows
    {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (C r : ℝ) : Prop :=
  ∃ c₁ cΓ κ₀ ρ Cend Cz Cs εB : ℝ,
  0 < c₁ ∧ 0 < cΓ ∧ 0 < κ₀ ∧ 0 < ρ ∧
  0 < Cend ∧ 0 ≤ Cz ∧ 0 < Cs ∧ 0 < εB ∧
  Packet8AtomicEventuallyOn P (fun A J =>
    ∀ hd : Nonempty (Packet8NativeSelectedDensityAt A.matched
      (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
        (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos) C),
    let T := A.trajectory
    let D := physicalKernelChart (movingNativeChart T.outer) false
    ∃ (k b : ℝ) (X : Item5PrescribedExpansion D) (ell δ K : ℝ),
      let Y := (packet8NativeRunYPhysical T).withoutLocalMass.routeBScale ell
      let v := (((ell : ℂ) ^ 2)⁻¹)
      0 < ell ∧ 0 ≤ δ ∧ δ ≤ εB ∧
      Packet8RouteBItem5CostAt D c₁ cΓ κ₀ ρ Cend Cz Cs k b εB ∧
      Packet8RouteBReferenceRowsAt X c₁ cΓ ρ Cend Cz Cs k b δ ∧
      Packet8F54PlaneIdentity T.native (J.inverse T.quarticLimit) r
        (packet9ChiralityTransport T.native (Classical.choice hd).c) v X ∧
      Packet8RouteBProjectedNativeRowsAt T ell c₁ cΓ ρ Cend Cz Cs k b δ ∧
      Packet8RouteBDifferenceAt X Y c₁ cΓ ρ k b K)

/-- The identity on the restored, rescaled reference expansion of the selected trace. -/
@[expose] def ShortLagRouteBH3On
    {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (L r : ℝ) : Prop :=
  Packet8AtomicEventuallyOn P fun A J =>
      ∀ hd : Nonempty (Packet8NativeSelectedDensityAt A.matched
        (packet7C3ReferenceDensityHistory A.trajectory.native J.inverse _
          (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos)
        L),
      let S := P.hRun.selection
      ∀ i : P.weights.weights × DressedSourceParameter S.s.val S.b,
        let Ac := movingNativeChart (S.P.O i.1 i.2)
        let D := packet7C3SelectedChart S.P i
        let g := J.inverse A.trajectory.quarticLimit
        ∀ (hi : Ac = movingNativeChart A.trajectory.outer) (V : RouteBReferenceOrders)
          (hfin : ∀ f m hf χ α, (∑' n, (((g : ℂ) /
            (packet7C3Parameters (physicalNativeShellChart Ac)).discriminant)^n •
            V f m hf χ α n).variation univ) ≠ ⊤),
        V.PinnedViaUV D → ∀ ell : ℝ, 0 < ell →
        let X := routeBRestoreInitialOrdinaryQuartic Ac g
          (routeBOrientedTaylorRun Ac 1 g (Classical.choice hd).c V hfin)
        Packet8F54PlaneIdentity A.trajectory.native g
          r
          (packet9ChiralityTransport A.trajectory.native (Classical.choice hd).c)
          (((ell : ℂ)^2)⁻¹)
          ((hi ▸ X.routeBScale ell) : Item5PrescribedExpansion
            (physicalKernelChart (movingNativeChart A.trajectory.outer) false))

/-- Assemble the common-scale rows using the supplied identity. -/
private theorem shortLagRouteBRows_of_commonScale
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
      packet8_shortLagSelected_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    (hRouteBH3 : ShortLagRouteBH3On (I F hF) L r) →
    ShortLagRouteBRows (I F hF) L r := by
  intro ε hε hsmall hSelected I hRouteBH3
  obtain ⟨C, hCommon⟩ :=
    packet8RouteBReferenceNativeDifferenceCommonScaleOn_selectedShortLag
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

private theorem shortLagMarkedBudget_of_rows
    {F : Family} {hF : Admissible F}
    {P : Packet10SectorLawStoppedProducerInputsForP8On F hF} {C r : ℝ}
    (hr : 0 < r) (h : ShortLagRouteBRows P C r)
    (hBandRead : Packet8AtomicEventuallyOn P fun A _ =>
      ∀ ell : ℝ, 0 < ell → Packet8RouteBProjectedBandReadAt A.trajectory ell r) :
    Packet8AtomicMarkedBudgetOn P C r := by
  obtain ⟨c₁, cΓ, κ₀, ρ, Cend, Cz, Cs, εB,
    hc₁, hcΓ, hκ, hρ, hEnd, hCz, hCs, hεB, hRowsAt⟩ := h
  refine packet8AtomicMarkedBudgetOn_of_routeBLeafInputs
    (packet8RouteBLeafInputsOn_of_selectedRows
      hr hc₁ hcΓ hκ hρ hEnd hCz hCs hεB ?_)
  unfold Packet8AtomicEventuallyOn at hRowsAt hBandRead ⊢
  filter_upwards [hRowsAt, hBandRead] with β₀ hAt hRead
  intro hbase β hβ hb x y hx hd
  obtain ⟨k, b, X, ell, δ, K, hEll, hδ, hδε, hCost, hRef, hH3, hNative, hDiff⟩ :=
    hAt hbase β hβ hb x y hx hd
  exact ⟨k, b, X, ell, δ, K, hEll, hδ, hδε, hCost, hRef, hH3, hNative, hDiff,
    hRead hbase β hβ hb x y hx ell hEll⟩

/-- The two density hypotheses of the canonical ShortLag leaf follow from the KSW16 Theorem 1 input and the GMT17 Proposition 10 input. -/
theorem shortLagProbe_densityRowsAndClosed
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
      packet8_shortLagSelected_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    (∀ F hF, ∃ K C θ E : ℝ, 1 ≤ C ∧ 0 < θ ∧ θ < (2 : ℝ) ^ (-(3 / 4 : ℝ)) ∧
      Packet8AtomicPhysicalShortLagOn (I F hF) K C θ E) ∧
    (∀ F hF, let P := I F hF
      ∃ r rho, Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P.hRun.selection.P) r rho ∧
        ∀ i w, EqOn (rho i w) (fun _ => 1) (ball 0 r)) := by
  intro hBulk hL ε hε hsmall hSelected I
  exact packet8_shortLagLeaf_rows_and_closed_of_checklist hksw hPrinted
      (fun F hF => packet8_shortLagPrimitiveComparison_on_canonicalSelection
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds
        hksw hPrinted ε hε hsmall)
      (packet8_shortLagLeaf_wardClauses_of_approvedInputs hksw hPrinted)

/-- The calibrated low-shell and recurrence outputs on one stopped response and
reference torus. Both consume the tested telescope at that torus. -/
@[expose] def ShortLagProbeReferenceCalibrationOn
    {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) (C : ℝ) : Prop :=
  Packet8AtomicEventuallyOn P fun A J =>
    let D := A.trajectory.native
    let R := packet7C3ReferenceDensityHistory D J.inverse _
      (packet8_stoppedReference_of_packet5On P).radius_pos J.field_pos
    let u := R.coupling A.trajectory.quarticLimit
    ∀ hd : Nonempty (Packet8NativeSelectedDensityAt A.matched R C),
      let c := packet9ChiralityTransport D (Classical.choice hd).c
      ∃ (B₀ : HmsosCanonicalAnalyticBulkResponse)
        (hUV : ∀ E, (B₀.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E))
        (hShell : ∀ E j,
          (B₀.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j),
        ∃ (G : GMT20WardTorusParameters) (w δ : ℝ) (_χ : ReferenceLatticeProfile)
          (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
          (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (V₀ : ℝ),
          ReferenceLatticeWardHasGaussianWidth G w ∧ 0 < δ ∧ δ ≤ w ∧
          IsCompact K ∧ (∀ S ∈ K, referenceLatticeVolume S = 1) ∧
          S₀ ∈ K ∧ 1 ≤ V₀ ∧
          ∃ hB₀ : (Real.sqrt V₀ • S₀).det ≠ 0,
            let B := packet8_traced_bulk_of_nativeResponseOn A B₀ hUV hShell
            ∀ g, Packet9ReferenceTestedTelescope D u G _χ
              (fun _ : ℕ => Real.sqrt V₀ • S₀) (fun _ => hB₀) c g →
              Packet9RouteBLowShellBound B D u c ∧ Packet9RouteBUniformSubwordRecurrence B D u c

private theorem shortLagProbe_referenceComponents_of_calibration
    (hBulk : WeightedBulkLocalStatisticsInput) (hL : FreeLiquidLawExistenceInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input)
    (F : Family) (hF : Admissible F) (C : ℝ) :
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let P := (packet8_shortLagSelected_of_approvedInputs hF hL
      honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds
      hksw hPrinted ε hε hsmall).choose
    Packet9SelectedScaleBelowTerminalShellCapOn P hPrinted ε hε hsmall →
    ShortLagProbeReferenceCalibrationOn P C → Packet9AtomicMatchedReferenceComponentsNear P C := by
  intro ε hε hsmall P hCap hCalibration
  have hNative : Packet9SelectedNativeSourceShellByEdgeSetOn P :=
    (packet8_shortLagSelected_of_approvedInputs hF hL honeycombTorusParitySignInput_holds
      hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall).choose_spec.2.2.2.2.2.2.2.1
  have hReferenceUV := packet9RouteBReferenceUVBound_on_selected P C ε hε hsmall
  have hShell := packet9StagedTransportedShellLimits_on_canonicalLeaf hBulk hL hksw hPrinted C F hF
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
        packet9StagedTelescopeBinders_on_shortLag hBulk hL hksw hPrinted F hF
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

/-- Conditional probe on the promoted ShortLag selection. The Route B rows share one pair
of expansions, and the reference telescope and majorant share one matched response. -/
theorem coefficientRgTheorem_of_shortLag_endToEnd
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
      packet8_shortLagSelected_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    let hCaps (F : Family) (hF : Admissible F) := (hSelected F hF).choose_spec.2.2.1
    let densityRows := shortLagProbe_densityRowsAndClosed hksw hPrinted
    let hClosed := densityRows.2
    let hRows := densityRows.1
    let hDensity := packet8_atomicDensitySupply_on_shortLagCappedSelection
      hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds
      hksw hPrinted ε hε hsmall hClosed hRows
    let hAnchoredShell : ∀ F hF, ∃ R : ℝ≥0, 0 < R ∧ ∃ cap : ℝ, 0 < cap ∧
      ∀ i (g : ℝ), ‖(g : ℂ)‖₊ < R →
        let D := packet7C3SelectedChart (I F hF).hRun.selection.P i
        ∃ μ f, ∀ r : ℝ, 0 < r → r ≤ cap → Packet8AtomicAnchored D g r μ f :=
      PlaneContract.packet8_selectedShortLagFamily_anchoredShell hBulk hL hksw hPrinted
    let hS : ∀ F hF, SelectedTwoSourcePlane (I F hF) :=
      fun F hF => selectedTwoSourcePlane_of_anchoredShell (I F hF) (hAnchoredShell F hF)
    let hTerminalBound := fun F hF =>
      let caps := (hSelected F hF).choose_spec.2.2
      packet8Ward_selectedTerminalBound_of_remergeAndReceivingCaps (I F hF) hPrinted caps.1 caps.2.1
    let hQuartic : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicQuarticOn P) :=
      fun F hF _ _ => (hSelected F hF).choose_spec.2.2.2.2.1
    let hWard := wardSupply_onSelectedFamily_of_terminalBound hPrinted I hCaps
      (fun F hF => (hSelected F hF).choose_spec.2.2.2.1) hQuartic hS hTerminalBound
    let hUV : Packet8AtomicSupplyOn I hCaps (fun P =>
      ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧ Packet8AtomicRadius (fun r => Packet8AtomicUVCommonDiscOn P r γ δ)) :=
      fun F hF _ _ => uvCommonDisc_of_twoSourcePlane (hS F hF)
    let hSignedVolumeLimits : ∀ F hF, Packet8AtomicMemberAnchoredLimitsOn (I F hF) :=
      fun F hF => (selectedLimits_of_twoSourcePlane (hS F hF)).1
    let hPlane : ∀ F hF, Packet8DerivativeFirstPlaneLimitsOn (I F hF) :=
      fun F hF =>
        let ⟨R, hR, cap, hc, hLimits⟩ := (selectedLimits_of_twoSourcePlane (hS F hF)).2
        ⟨R, hR, cap, hc, fun i g hg => (hLimits i g hg).1⟩
    let hUVRadius : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicUVRadiusOn P)) :=
      fun F hF hCap hAt => packet8_atomicUVRadiusOn_of_derivativeFirstPlaneLimits (I F hF)
        (hQuartic F hF hCap hAt) (hPlane F hF)
    let hShell := packet8_atomicShellSupply_of_quartic_and_vacuumCapOn
      hQuartic (fun F hF => (hSelected F hF).choose_spec.2.2.2.1)
    let hPlaneShell := packet8_atomicPlaneSupply_of_quartic_and_memberAnchoredLimitsOn
      hQuartic hSignedVolumeLimits
    let density (F : Family) (hF : Admissible F) := packet8AtomicSupply_atOn hDensity F hF
    let uv (F : Family) (hF : Admissible F) := packet8AtomicSupply_atOn hUV F hF
    let radiusBeforeBand (F : Family) (hF : Admissible F) :=
      min (min (packet8AtomicSupply_atOn hUVRadius F hF).choose
        (packet8AtomicSupply_atOn hShell F hF).choose)
        (min (min (packet8AtomicSupply_atOn hWard F hF).choose
          (uv F hF).choose_spec.choose_spec.2.2.choose)
          (min (packet8AtomicSupply_atOn hPlaneShell F hF).choose 1))
    let bandCap (F : Family) (hF : Admissible F) :=
      min Real.pi ((I F hF).hRun.selection.s.val / (I F hF).hRun.support.val)
    (hRouteBH3 : ∀ F hF, ShortLagRouteBH3On (I F hF) (density F hF).choose
      (min (radiusBeforeBand F hF) (min 1 (bandCap F hF)))) →
    (hContacts : ∀ F hF,
      let sp := (I F hF).hRun.support
      (fun {P : Prop} (_ : P → PlaneContract.Packet9RouteBSelectedLocalizedIncoming sp.val) => P)
        (PlaneContract.packet9RouteB_selectedLocalizedIncoming_of_proposition10
          sp.val sp.property hPrinted)) →
    (hCalibration : ∀ F hF,
      PlaneContract.Packet9RouteBSelectedLocalizedIncoming (I F hF).hRun.support.val →
      ShortLagProbeReferenceCalibrationOn (I F hF) (density F hF).choose) →
    CoefficientRgTheorem := by
  intro hBulk hL ε hε hsmall hSelected I hCaps densityRows hClosed hRows hDensity
    hAnchoredShell hS hTerminalBound hQuartic hWard hUV hSignedVolumeLimits hPlane
    hUVRadius hShell hPlaneShell density uv radiusBeforeBand bandCap hRouteBH3 hContacts hCalibration
  have hMarkedBudget : ∀ F hF, Packet8C3OrdinaryHistoryMarkOn (I F hF) →
      ∃ band : ℝ, 0 < band ∧ Packet8AtomicMarkedBudgetOn (I F hF)
        (density F hF).choose (min (radiusBeforeBand F hF) band) := by
    intro F hF _
    let band : ℝ := 1
    have hband : 0 < band := zero_lt_one
    have hRowsAt : ShortLagRouteBRows (I F hF) (density F hF).choose
        (min (radiusBeforeBand F hF) (min band (bandCap F hF))) := by
      exact shortLagRouteBRows_of_commonScale hBulk hL hksw hPrinted F hF
        (density F hF).choose _ (hRouteBH3 F hF)
    have hRadius : 0 < radiusBeforeBand F hF := by
      exact lt_min
        (lt_min (packet8AtomicSupply_atOn hUVRadius F hF).choose_spec.1
          (packet8AtomicSupply_atOn hShell F hF).choose_spec.1)
        (lt_min
          (lt_min (packet8AtomicSupply_atOn hWard F hF).choose_spec.1
            (uv F hF).choose_spec.choose_spec.2.2.choose_spec.1)
          (lt_min (packet8AtomicSupply_atOn hPlaneShell F hF).choose_spec.1 zero_lt_one))
    have hcap : 0 < bandCap F hF :=
      lt_min Real.pi_pos (div_pos (I F hF).hRun.selection.s.property (I F hF).hRun.support.property)
    let b := min band (bandCap F hF)
    let r := min (radiusBeforeBand F hF) b
    have hrCap : r ≤ bandCap F hF := (min_le_right _ _).trans (min_le_right _ _)
    have hBandRead := packet8RouteBProjectedBandReadOn_of_shortLag
      hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds
      hksw hPrinted ε hε hsmall (r := r)
      (hrCap.trans (min_le_left _ _)) (hrCap.trans (min_le_right _ _))
    exact ⟨b, lt_min hband hcap,
      shortLagMarkedBudget_of_rows (lt_min hRadius (lt_min hband hcap)) hRowsAt hBandRead⟩
  exact coefficientRgTheorem_of_tracedWorkerProducers_remerged_atomicOn_p216_of_terminalCappedSelection_and_referenceComponentsNear_on
    hBulk hL hksw hPrinted ε hε hsmall I hCaps
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.2.2.2.2.2.2.1)
    (fun F hF => (hSelected F hF).choose_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    hDensity hAnchoredShell hTerminalBound hMarkedBudget
    (fun F hF hTerminal => by
      let sp := (I F hF).hRun.support
      have hIncoming := PlaneContract.packet9RouteB_selectedLocalizedIncoming_of_proposition10
        sp.val sp.property hPrinted (hContacts F hF)
      exact (shortLagProbe_referenceComponents_of_calibration hBulk hL hksw hPrinted F hF
        (density F hF).choose hTerminal (hCalibration F hF hIncoming)).toReferenceComponentsNear
        (density F hF).choose_spec.2)

end TiltedIsing.Impl.RG.Weak51
