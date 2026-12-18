-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagCurvatureUnitProduction
import TiltedIsing.Impl.RG.DensityShortLagCurvatureBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceAdmissible
public import TiltedIsing.Impl.RG.DensityShortLagProjectedUnitAdmission
public import TiltedIsing.Impl.RG.DensityShortLagPreselectionUnitDegree
public import TiltedIsing.Impl.RG.DensityShortLagStoppedPairing
import TiltedIsing.Impl.RG.RouteBReferenceShortLagDensity
public import TiltedIsing.Impl.RG.StoppedRemergeScaleCap

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Packet3 FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference GMT17Printed Packet7R1

/-- The finite-unit degree reserve admits the physical and linear runs at the
same prices and gives a curvature error proportional to native temperature. -/
theorem packet8_shortLagCurvatureUnit_on_stoppedSelection_of_unitDegree
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Proposition10Input) (hQuartic : Packet8AtomicQuarticOn P)
    (hMark : Packet8C3OrdinaryHistoryMarkOn P) (hWeights : Nonempty P.weights.weights)
    (hRemerge : P.hRun.selection.s.val ≤ (packet10StoppedP188RemergeScaleCap P.hRun.support hPrinted).val)
    {C : JetFlowConstants} (hEnvelope : P.hRun.selection.CorrectedDensityEnvelope C)
    {B M K cPlanar Cp : ℝ} (hB : 0 < B) (hM : 0 < M) (hK : 0 < K)
    (hPlanar : 0 < cPlanar) (hCp : 0 < Cp) (hGram : 50 * Real.sqrt cPlanar ≤ C.ρ)
    (hFlow : P188.Along P.hRun.selection
      (fun _ T => T.IsMatched ∧ Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp))
    (hDegree : packet8ShortLagPreselectionUnitDegree P.hRun.support
      (packet8RouteBEndpointRate P.hRun.support)
      ⟨C.κ, C.κ_pos⟩ ⟨C.c₁, C.c₁_pos⟩ ⟨C.cΓ, C.cΓ_pos⟩ ≤ C.ρ) :
    ∃ Kcurv : ℝ, 0 ≤ Kcurv ∧ Packet8AtomicEventuallyOn P fun {β x y _ hx} A _ =>
      let T := A.trajectory
      let d := P.nativeScale β ⟨(x,y), hx⟩
      let Z := (packet8NativeRunYLinearPairing T).toPrimitive
      let Y := (packet8NativeRunYPhysical T).toPrimitive
      ∀ j k, k ≤ j → 0 < k → ∀ (e : CoefficientRgEdge) (v w v' w' : Fin 2),
        ‖Y.unitMatrix j k e (v',w') (v,w) - Z.unitMatrix j k e (v',w') (v,w)‖ ≤
          Kcurv * d * memory (1/4) j k * decay (1/8)^j := by
  let sp := P.hRun.support
  let u := packet8RouteBEndpointRate sp
  let q : P188.Pos := ⟨C.κ, C.κ_pos⟩
  let iPrice : P188.Pos := ⟨C.c₁, C.c₁_pos⟩
  let gPrice : P188.Pos := ⟨C.cΓ, C.cΓ_pos⟩
  let p := packet8RouteBItem5PricesAt sp u q iPrice gPrice
  let caps : Packet8SelectedCausalFlowCapsAlong P.hRun.selection :=
    ⟨C, B, M, K, cPlanar, Cp, hB, hM, hK, hPlanar, hCp, hGram, hFlow⟩
  have h₁ : C.c₁ ≤ p.1.val / 2 := by
    dsimp only [p, packet8RouteBItem5PricesAt]
    rw [mul_comm (2 : ℝ), mul_div_cancel_right₀ _ two_ne_zero]
    exact le_max_left C.c₁ _
  have hΓ : C.cΓ ≤ p.2.1.val / 2 := by
    dsimp only [p, packet8RouteBItem5PricesAt]
    rw [mul_comm (2 : ℝ), mul_div_cancel_right₀ _ two_ne_zero]
    exact le_max_left C.cΓ _
  obtain ⟨k, κ, τ, b, ε, B₀, W, hdeg, hε, _, hb, hB₀, hW, hκ₀, hκCap, hτ, hWide, hLine,
    hGap, _, hCert⟩ := packet8ShortLagPreselectionUnitDegree_spec sp u q iPrice gPrice
  obtain ⟨i₀⟩ := hWeights
  let y₀ : DressedSourceParameter P.hRun.selection.s.val P.hRun.selection.b := ⟨0, by
    simpa [physicalChartParameterNorm] using
      mul_nonneg P.hRun.selection.P.hb.le P.hRun.selection.s.property.le⟩
  have hNamed := (hCert (movingNativeChart (P.hRun.selection.P.O i₀ y₀))
    (packet8RouteB_unitJetSum_le_of_member P.hRun.selection.P i₀ y₀)).1
  have hk : 0 < k := hNamed.1
  have hkPrice : k ≤ p.2.2.val := hNamed.2.1
  have hRate : 12 * k ≤ C.κ / 8 := by
    have h := hkPrice.trans (show p.2.2.val ≤ C.κ / 96 from min_le_left ..)
    linarith only [h]
  have hbC : 2*b ≤ C.ρ := hdeg ▸ hDegree
  have hb₀ : 0 ≤ 2*b := by linarith
  have hR0 := hRemerge.trans (packet10StoppedP188RemergeScaleCap_le_innerR0 sp hPrinted)
  have hCurv := hRemerge.trans (packet10StoppedP188RemergeScaleCap_le_routeBCurvatureCap sp hPrinted)
  obtain ⟨_, _, hPairing⟩ := packet8_shortLagPairingPrices_on_stoppedSelection P hPrinted hQuartic
    hMark caps hR0 hCurv u q iPrice gPrice
  have hLinear := hPairing.mono fun _ hAt hbase β hβ hbβ x y hx j =>
    sourceRGShellBounds_kappa_mono ((hAt hbase β hβ hbβ x y hx).1 j) hk.le hkPrice
  have hAdmission := packet8_shortLagPhysicalAndLinearUnitAdmission_of_causalShells
    P hEnvelope caps hFlow hk.le hb₀ hRate hbC hε h₁ hΓ hLinear
  obtain ⟨Q, hQ, hEndpoints⟩ := packet8_shortLagOrdinaryEndpointBudget_on_stoppedSelection
    P hEnvelope caps hk.le hb₀ hRate hbC
  let s := P.hRun.selection.s.val
  have hDen : 0 < 1 - decay (1/8) := sub_pos.mpr (decay_lt_one (by norm_num))
  refine ⟨W * s * Q / (1 - decay (1/8)),
    div_nonneg (mul_nonneg (mul_nonneg hW P.hRun.selection.s.property.le) hQ.le) hDen.le, ?_⟩
  filter_upwards [hPairing, hAdmission, hEndpoints,
    routeBSelected_outer_mem_compact_on_stoppedTrace P] with β₀ hPairing hAdmission hEndpoints hChart
  intro hbase β hβ hbβ x y hx T d Z Y j lag hlag hpos e v w v' w'
  obtain ⟨chart, hChart⟩ := hChart hbase β hβ hbβ x y hx
  let A := movingNativeChart T.outer
  have hJet : (∑ wa : Fin 2 × Fin 2, ‖(physicalKernelChart A false).unitJet wa.1 wa.2‖) ≤ 16 * sp.val := by
    change movingNativeChart T.outer = movingNativeChart (P.hRun.selection.P.O chart.1 chart.2) at hChart
    dsimp only [A]
    rw [hChart]
    exact packet8RouteB_unitJetSum_le_of_member P.hRun.selection.P chart.1 chart.2
  obtain ⟨_, hFinite, hPred⟩ := hCert A hJet
  obtain ⟨hd, hEndpoint⟩ := hEndpoints hbase β hβ hbβ x y hx
  obtain ⟨hY, hZ⟩ := hAdmission hbase β hβ hbβ x y hx j
  have hPair := (hPairing hbase β hβ hbβ x y hx).2.1
  choose a ha hRel hUpper using hPair
  have hDiff := Item5PrescribedExpansion.withoutSources_differenceBudget_of_pureCurvature
    (packet8NativeRunYLinearPairing T) (packet8NativeRunYPhysical T)
    (κ := k) (b := 2*b) (ρ := 1) (c₁ := p.1.val) (cΓ := p.2.1.val) (M := 1)
    (J := j) rfl rfl rfl (fun t _ => ⟨ha t, Item5PrescribedExpansion.RelativePairing.lowerRate hkPrice (hRel t)⟩)
  have hTwice₁ : 2 * (p.1.val / 2) = p.1.val := by ring
  have hTwiceΓ : 2 * (p.2.1.val / 2) = p.2.1.val := by ring
  exact Item5PrescribedExpansion.physical_unitMatrix_curvatureBound_of_endpointActivity A
    (packet8NativeRunYLinearPairing T) (packet8NativeRunYPhysical T)
    hκ₀ hκCap hτ hWide hLine hb hB₀ p.1.property p.2.1.property zero_le_one one_pos hε.le le_rfl
    hGap hW hQ.le hd P.hRun.selection.s.property.le
    (by rw [← hdeg]; exact hFinite) hPred
    (by simpa only [hTwice₁, hTwiceΓ] using hZ)
    (by simpa only [hTwice₁, hTwiceΓ] using hY)
    hDiff rfl rfl rfl (hEndpoint j).1 (hEndpoint j).2 (fun t _ => hUpper t)
    lag hlag hpos e v w v' w'

end TiltedIsing.Impl.RG.Weak51
