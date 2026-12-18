-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8BalancedRestartPrice
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8ProjectedOrigin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8ReadInputs
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalShellGram
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVRestartBalance
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarBalance
import Mathlib.Tactic.Positivity

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8CommonDiscMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8CommonRestart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedS8Prefix

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped ENNReal NNReal Topology

local instance stoppedS8CommonDiscRestartOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- On a single selected source disc, retain the running planar charts and
the balanced physical restart formed from their shell-zero chart. -/
theorem s8Stopped_commonDiscChartsAndRestart_of_scaleCaps_and_runningBudget
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (hW : Nonempty W.weights)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    {a : ℝ} {pressure : {x : ℝ // 0 < x}}
    (hShort : S8SelectedShortCaps S a pressure.val) (hG : S8SelectedReceiverGuards S pressure)
    (hChartScale : S.s.val ≤ (vacuumPlanarAbsorbedChartMass_of_supportBound
      S.support.val pressure.val S.support.property hShort.pressure_pos).choose)
    (hBareScale : S.s.val ≤ (physicalFieldBarePlanar_summable_of_memberCaps_at_positive_degree
      F W hL hP S.support.property).choose)
    (hProductionScale : S.s.val ≤ (physicalT3_uvBulkSource_eq_bareImage_of_memberCaps
      F W hL hP S.support.property).choose)
    {rad : NNReal} (hrad : 0 < rad) {budget : ℝ≥0∞} (hBudget : budget < ⊤)
    (hMarked : ∀ᶠ β : ℝ in atTop, ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β),
      firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree rad ≤ budget)
    (runningRadius : Finset CoefficientRgEdge → NNReal) (hRunningRadius : ∀ E, 0 < runningRadius E)
    {κ κWide κStock ρ R B BwMax BMax C : ℝ} (hκ : 0 ≤ κ) (hw : κ ≤ κWide)
    (hStock : κWide ≤ κStock) (hρ : 0 < ρ)
    (hR : 0 < R) (hB : 0 ≤ B) (hBwMax : 0 ≤ BwMax) (hBMax : 0 ≤ BMax)
    (hC : 0 < C) :
    ∃ L > 0, ∃ ready : Set ℝ, (∀ᶠ β : ℝ in atTop, β ∈ ready) ∧
    ∀ {M : ℝ}, 0 < M → ∀ E : Finset CoefficientRgEdge, ∃ θ r : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < r ∧ r ≤ (↑(min rad (runningRadius E)) : ℝ) / 2 ∧
    r ≤ θ * (1 / (2 * ((E.card : ℝ) + 1) * C)) ∧ r ≤ 1 / (2 * L * ((E.card : ℝ) + 1)) ∧
    ∀ {β : ℝ}, β ∈ ready → ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β)
      (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤ ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
      (critical : SourceCriticalCoordinates),
    let T := p.toNativeTrajectory hm critical
    let O := S.P.O p.i p.y
    let s := infraredScale T.native.shell
    (∀ j, (∀ n a z, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun X : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference T.native T.shells
        T.prescription T.compensated T.sourceField j X n a z) p 0 (runningRadius E)) ∧
      ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
        Summable (T.runningSourceWordRow j κStock ρ e) ∧
        (∑' z, T.runningSourceWordRow j κStock ρ e z) * R ^ m ≤ (7 / 6 : ℝ) ^ j * B) →
    ∀ (rUV : ℝ) (o : (HexCoord ⧸ rgPeriodLattice p.T.basis) → HexCoord)
      {c Bw BUV : ℝ}, 0 ≤ BUV → 0 ≤ Bw → Bw ≤ BwMax → BUV ≤ BMax →
    physicalT3_uvSmoothAlternatingWindingAt (F.D.slice β) β p.ξ.val p.hT p.G p.frame O
      (S.P.cut p.i) rUV o E κ ρ O.shell.dStar.val c C Bw hκ hρ O.shell.dStar.property →
    ∀ (X : CoefficientRgFiniteSource E), ‖X‖ ≤ r →
    let χ := canonicalLegCharacter (p.G.flavorTwist T.native)
    let Γ := torusFirstStepModePeriodLattice p.T
    let e := stoppedSourceSites p.T E
    let K j n := sourceRGSourceFieldDifference T.native T.shells T.prescription
      T.compensated T.sourceField j X (n + 2)
    let row (j : ℕ) : SourcedJetRows Γ := fun n a z =>
      (∏ i, χ (a i) (infraredTorusImageEquiv Γ (z i, 0))) *
        planarSourcedPeriodization Γ (fun _ a i => (χ (a i)).compAddMonoidHom Γ.subtype) (K j) n a z
    let A := movingNativeChart O
    let project := ExteriorAlgebra.map (p.G.projection T.native 0)
    let read := project.toLinearMap.comp (sourcedJetChartPolynomial Γ[p.T] (stoppedSourceSites p.T E)
      κ ρ (s 0) (2 * p.G.modes) (fun a z => physicalT3SiteGenerator p.G A (a,z)))
    let u := PhysicalT2BulkHistory.state A T.compensated
    let UV := physicalTorusCompensatedUVPolynomial (F.D.slice β) β p.ξ.val p.hT p.G p.frame
      O (S.P.cut p.i) rUV p.G.sites E
    let seed := (physicalT3_uvSmoothAlternatingRestartCharts (F.D.slice β) β p.ξ.val
      p.hT p.G p.frame O (S.P.cut p.i) rUV o X κ ρ hκ hρ).1
    let Z := p.stoppedZeroImageChart X κ ρ hκ hρ
    ∀ {Bvac rate σ τ : ℝ}, 0 ≤ Bvac →
    (∀ q, (o q : HexCoord ⧸ rgPeriodLattice p.T.basis) = q) →
    (s8Stopped_initialError_of_commonDisc_and_lengthMass S E).choose ≤ p.T.scale →
    0 ≤ σ → 0 ≤ τ →
    0 ≤ rate → rate ≤ c →
    rate ≤ min (τ * Real.sqrt (1 / (48 * S.H.val))) (σ / (96 * S.H.val)) → O.shell.dStar.val ≤ 1 →
    (∀ i, physicalTorusUVJetFactor p.G p.frame O 0 i ≠ 0) →
    (∀ Y : CoefficientRgFiniteSource E, ‖Y‖ ≤ 1 / (2 * ((E.card : ℝ) + 1) * C) →
      let vac := physicalTorusUVSiteLogOrder (F.D.slice β) β p.ξ.val p.hT p.G p.frame O
        (S.P.cut p.i) rUV p.G.sites Y 0
      Summable (fun k => ‖vac k‖) ∧ (∑' k, ‖vac k‖) ≤ Bvac) →
    (∀ m (e : Fin (m+1) → E), physicalFieldBarePlanarSmoothLengthBound
      (F.D.slice β) β p.ξ.val (S.P.cut p.i).cutoff.weights p.G p.frame O (Subtype.val ∘ e)
      κ ρ O.shell.dStar.val σ τ hρ O.shell.dStar.property (BUV * C^(m+1))) →
    (∀ j, planarSourcedJetRowNorm
      (fun i : Fin (Fintype.card E) => selectedPatchFourierCoord ((Fintype.equivFin E).symm i).val.1)
      (K j) 2 κWide ρ (s j) ≤ ENNReal.ofReal ((7 / 3 : ℝ) ^ j * M)) ∧
    ∃ P Pwide : ℕ → SourcedJetChart Γ, (∀ j,
      sourcedJetChartDecode Γ e 2 κ ρ (s j) (P j) = row j ∧
      sourcedJetChartDecode Γ e 2 κWide ρ (s j) (Pwide j) = row j ∧
      ‖P j‖ ≤ (7 / 3 : ℝ) ^ j * M) ∧
    let replacement := P 0 + (seed - Z)
    GrassmannEven (UV 0) ∧ GrassmannEven (UV X) ∧
    grassmannScalarPart p.G.modes (physicalT3RegularMoment p.G A u (UV 0) 0) ≠ 0 ∧
    grassmannScalarPart p.G.modes (physicalT3RegularMoment p.G A u (UV X) 0) ≠ 0 ∧
    stoppedS8ChartSupport Γ e κ ρ (s 0) replacement ∧
    project (physicalT3NativeRegularPrepared p.G A u (UV X) 0 -
      physicalT3NativeRegularPrepared p.G A u (UV 0) 0) = read replacement ∧
    ‖replacement - P 0‖ ≤ M * Real.exp (-rate * Real.sqrt ((p.T.scale : ℝ) * s 0)) := by
  obtain ⟨L, hLPos, hRestart⟩ :=
    s8Stopped_balancedSourcedRestart_of_scaleCaps_and_commonDiscPrice
      S hW hL hP hShort hG hChartScale hBareScale hProductionScale hrad hBudget hMarked
  refine ⟨L, hLPos, _, hRestart, ?_⟩
  intro M hM E
  obtain ⟨θ, r, hθ, hθ₁, hr, hrad', hUV, hWord, hCharts⟩ :=
    s8Stopped_commonDisc_pinnedMass_and_UVWinding_of_runningBudget S
      hκ hw hStock hρ hR hB hM hBwMax hBMax hC hLPos E (lt_min hrad (hRunningRadius E))
  refine ⟨θ, r, hθ, hθ₁, hr, hrad', hUV, hWord, ?_⟩
  intro β hRestart Nseed p hm critical T O s hRunning rUV o c Bw BUV hBUV hBw hBwMax' hBUVMax
    hWind X hX χ Γ e K row A project read u UV seed Z Bvac rate σ τ hBvac ho hN
    hσ hτ hRate hRateWind hRateTail hScale hFactors hVac hLength
  obtain ⟨hPrice, _, hMass, P, Pwide, hPCharts⟩ :=
    hCharts p hm critical (fun j => ⟨fun n a z => by
      obtain ⟨q, hq⟩ := (hRunning j).1 n a z
      exact ⟨q, hq.mono (ENNReal.coe_pos.mpr (lt_min hrad (hRunningRadius E)))
        (ENNReal.coe_le_coe.mpr (min_le_right ..))⟩, (hRunning j).2⟩)
      rUV o hBUV hBwMax' hBUVMax hWind X hX
  have hDecode := s8Stopped_commonDisc_initialDecode p hm critical X κ ρ P
    (fun j => (hPCharts j).1)
  obtain ⟨hEven₀, hEvenX, hAug₀, hAugX, hOdd, hCharge, hRead, hError⟩ :=
    hRestart p hm critical X (hX.trans hWord) rUV o ho hκ hρ hC hBvac hN (P 0)
      hσ hτ hBw hBUV hθ hθ₁ hRate hRateWind hRateTail hScale (hX.trans hUV) hFactors
      hVac hWind hDecode hLength hPrice
  exact ⟨hMass, P, Pwide, hPCharts, hEven₀, hEvenX, hAug₀, hAugX,
    ⟨hOdd, hCharge⟩, hRead, hError⟩

end TiltedIsing.Impl.RG.Packet3

end
