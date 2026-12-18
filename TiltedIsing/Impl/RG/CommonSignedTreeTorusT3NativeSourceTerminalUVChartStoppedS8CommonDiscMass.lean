-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartS8Trajectory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWindingStatement
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedSeedCharts
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningEvolution
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedPlanar
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedPlanarDisc
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedRadiusCap
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedCommonWinding
import TiltedIsing.Impl.RG.CriticalFlowNativeOuterCaps
import Mathlib.Tactic.Positivity

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridPhase
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeCommonLift

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped ENNReal NNReal

local instance stoppedS8CommonDiscMassOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The selected UV winding and the regular planar comparison share a disc
and a forcing allowance. Retain the pinned mass at the wide comparison rate alongside
both periodized chart encodings, using the stock at the sampled rate. -/
theorem s8Stopped_commonDisc_pinnedMass_and_UVWinding_of_runningBudget
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    {κ κWide κStock ρ R B M BwMax BMax C L : ℝ} (hκ : 0 ≤ κ) (hw : κ ≤ κWide)
    (hStock : κWide ≤ κStock) (hρ : 0 < ρ)
    (hR : 0 < R) (hB : 0 ≤ B) (hM : 0 < M) (hBwMax : 0 ≤ BwMax) (hBMax : 0 ≤ BMax)
    (hC : 0 < C) (hL : 0 < L) (E : Finset CoefficientRgEdge) {rad : NNReal} (hrad : 0 < rad) :
    ∃ θ r : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < r ∧ r ≤ (rad : ℝ) / 2 ∧
    r ≤ θ * (1 / (2 * ((E.card : ℝ) + 1) * C)) ∧ r ≤ 1 / (2 * L * ((E.card : ℝ) + 1)) ∧
    ∀ {β : ℝ} {Nseed : ℕ} (p : S8SelectorPoint S Nseed β) {d : ℝ}
      (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤ ENNReal.ofReal d)
      (critical : SourceCriticalCoordinates),
    let T := p.toNativeTrajectory hm critical
    let O := S.P.O p.i p.y
    let s := infraredScale T.native.shell
    (∀ j, (∀ n a z, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun X : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference T.native T.shells
        T.prescription T.compensated T.sourceField j X n a z) p 0 rad) ∧
      ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
        Summable (T.runningSourceWordRow j κStock ρ e) ∧
        (∑' z, T.runningSourceWordRow j κStock ρ e z) * R ^ m ≤ (7 / 6 : ℝ) ^ j * B) →
    ∀ (rUV : ℝ) (o : (HexCoord ⧸ rgPeriodLattice p.T.basis) → HexCoord)
      {c Bw BUV : ℝ}, 0 ≤ BUV → Bw ≤ BwMax → BUV ≤ BMax →
    physicalT3_uvSmoothAlternatingWindingAt (F.D.slice β) β p.ξ.val p.hT p.G p.frame O
      (S.P.cut p.i) rUV o E κ ρ O.shell.dStar.val c C Bw hκ hρ O.shell.dStar.property →
    ∀ (X : CoefficientRgFiniteSource E), ‖X‖ ≤ r →
    let χ := canonicalLegCharacter (p.G.flavorTwist T.native)
    let Γ := torusFirstStepModePeriodLattice p.T
    let e := (fun e : E => torusFirstStepModeQuotientEquiv p.T
      (rgPlanarEdgeOrbit p.T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
    let K j n := sourceRGSourceFieldDifference T.native T.shells T.prescription
      T.compensated T.sourceField j X (n + 2)
    let row (j : ℕ) : SourcedJetRows Γ := fun n a z =>
      (∏ i, χ (a i) (infraredTorusImageEquiv Γ (z i, 0))) *
        planarSourcedPeriodization Γ (fun _ a i => (χ (a i)).compAddMonoidHom Γ.subtype) (K j) n a z
    let price := θ * (Bw * Real.exp (κ * Real.sqrt (O.shell.dStar.val * planarTupleDiameter
      (fun f : E => torusFirstStepModeCoordinates f.val.1)))) +
      (2 * θ) * Real.exp (κ * Real.sqrt (O.shell.dStar.val * quotientTupleDiameter Γ e)) * BUV
    let seeds := physicalT3_uvSmoothAlternatingRestartCharts (F.D.slice β) β p.ξ.val p.hT p.G p.frame O
      (S.P.cut p.i) rUV o X κ ρ hκ hρ
    price ≤ M ∧
    ‖seeds.1 - seeds.2‖ ≤ M * Real.exp (-c * Real.sqrt ((p.T.scale : ℝ) * (O.shell.dStar.val / 2))) ∧
    (∀ j, planarSourcedJetRowNorm
      (fun i : Fin (Fintype.card E) => selectedPatchFourierCoord ((Fintype.equivFin E).symm i).val.1)
      (K j) 2 κWide ρ (s j) ≤ ENNReal.ofReal ((7 / 3 : ℝ) ^ j * M)) ∧
    ∃ P Pwide : ℕ → SourcedJetChart Γ, ∀ j,
      sourcedJetChartDecode Γ e 2 κ ρ (s j) (P j) = row j ∧
      sourcedJetChartDecode Γ e 2 κWide ρ (s j) (Pwide j) = row j ∧
      ‖P j‖ ≤ (7 / 3 : ℝ) ^ j * M := by
  obtain ⟨θ, hθ, hθ₁, hPriceCap⟩ :=
    physicalT3_uvRestart_priceCap_of_scaleCaps E hκ S.s.property.le hBwMax hBMax hM
  obtain ⟨rP, hrP, hRadP, hPlanar⟩ :=
    Packet8NativeTrajectoryAt.runningSource_widePlanarMass_on_smallDisc_of_wordBudgets
      (Shi := S.s.val / 2) ((hκ.trans hw).trans hStock) hρ (half_pos S.s.property) hR hB hM E hrad
  let rUV := θ * (1 / (2 * ((E.card : ℝ) + 1) * C))
  let rWord := 1 / (2 * L * ((E.card : ℝ) + 1))
  let r := min rP (min rUV rWord)
  have hrUV : 0 < rUV := by dsimp only [rUV]; positivity
  have hrWord : 0 < rWord := by dsimp only [rWord]; positivity
  have hrPlanar : r ≤ rP := min_le_left _ _
  have hrRest : r ≤ min rUV rWord := min_le_right _ _
  have hUV : r ≤ rUV := hrRest.trans (min_le_left _ _)
  refine ⟨θ, r, hθ, hθ₁, lt_min hrP (lt_min hrUV hrWord), hrPlanar.trans hRadP,
    hUV, hrRest.trans (min_le_right _ _), ?_⟩
  intro β Nseed p d hm critical T O s hBudget rOuter o c Bw BUV hBUV hBw hBUVMax hWind X hX
    χ Γ e K row price seeds
  have hNative : s 0 = S.s.val / 2 := T.nativeScale_zero_eq
  have hStar : T.native.shell.dStar.val = S.s.val / 2 := by
    simpa only [s, infraredScale, pow_zero, div_one] using hNative
  have hOuter : O.shell.dStar.val = S.s.val :=
    congrArg Subtype.val (S.P.chart p.i p.y).1
  have hPrice : price ≤ M :=
    hPriceCap p.T hκ le_rfl O.shell.dStar.property.le hOuter.le hBw hBUVMax
  have hMass j := hPlanar T hNative.ge hStar.le j
    (fun k e => (hBudget j).2 (Nat.succ_ne_zero k) (Subtype.val ∘ e))
    (hBudget j).1 X (hX.trans hrPlanar)
  let sites := fun i : Fin (Fintype.card E) =>
    selectedPatchFourierCoord ((Fintype.equivFin E).symm i).val.1
  have hWideMass (j : ℕ) : planarSourcedJetRowNorm sites (K j) 2 κWide ρ (s j) ≤
      ENNReal.ofReal ((7 / 3 : ℝ) ^ j * M) := by
    have hs : 0 ≤ s j := div_nonneg T.native.shell.dStar.property.le (by positivity)
    exact (planarSourcedJetRowNorm_mono_rate sites (K j) 2 ρ (s j) hρ.le hs hStock).trans (hMass j)
  have hχ (a : JetLeg) (z : ℤ × ℤ) : ‖χ a z‖ = 1 := by
    dsimp only [χ, canonicalLegCharacter]
    split_ifs <;> simp only [AddChar.inv_apply', norm_inv,
      Packet8NativeTrajectoryAt.flavorTwist_norm, inv_one]
  have hCharts :=
    Packet8NativeTrajectoryAt.runningSource_stoppedPlanarCharts_of_wideMass
      T p.T X hκ hw hρ hM.le χ hχ hWideMass
  have hRest : 0 ≤ (2 * θ) * Real.exp (κ * Real.sqrt (O.shell.dStar.val *
      quotientTupleDiameter Γ e)) * BUV := by positivity
  have hWinding := physicalT3_uvRestart_winding_le_of_commonDiscPrice (F.D.slice β) β p.ξ.val
    p.hT p.G p.frame O (S.P.cut p.i) rOuter o X hκ hρ hC hθ hθ₁ hWind (hX.trans hUV)
    ((le_add_of_nonneg_right hRest).trans hPrice)
  exact ⟨hPrice, hWinding, hWideMass, hCharts⟩

end TiltedIsing.Impl.RG.Packet3
