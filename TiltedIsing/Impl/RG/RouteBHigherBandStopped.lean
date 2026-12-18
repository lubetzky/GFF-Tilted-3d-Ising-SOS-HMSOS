-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import TiltedIsing.Impl.RG.RouteBCalibrationPhysicalRoots
import TiltedIsing.Impl.RG.RouteBCalibrationPreparedAtPrices
import TiltedIsing.Impl.RG.RouteBCalibrationUnscaledSectors
import TiltedIsing.Impl.RG.RouteBProjectedBandReadUnitAdmission
import TiltedIsing.Impl.RG.RouteBUniformItem5SelectedCost
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InputReserveMonotonicity
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn

import all TiltedIsing.Impl.RG.RouteBHigherBandAtMember
import all TiltedIsing.Impl.RG.RouteBHigherBandSectors
import TiltedIsing.Impl.RG.RouteBProjectedMassBand

/-! # Tested scalar cancellation on the stopped Route B trace -/

namespace TiltedIsing.Impl.RG.Weak51

open Packet3 FiniteWindow.TwoRun Filter
open TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal Topology

private theorem higherCancellationOn_of_unitShellPrices
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (C : JetFlowConstants) (hDensity : P.hRun.selection.CorrectedDensityEnvelope C)
    (hCaps : Packet8SelectedCausalFlowCapsAlong P.hRun.selection)
    {B M K cPlanar Cp : ℝ}
    (hM : 0 < M) (hPlanar : 0 < cPlanar)
    (hDegree : 50 * Real.sqrt cPlanar ≤ C.ρ)
    (hGram : cPlanar ≤ C.cΓ)
    (hFlow : P188.Along P.hRun.selection (fun _ T =>
      T.IsMatched ∧ Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp))
    (hDisc : P188.Along P.hRun.selection (fun _ T => Packet8SelectedRunningDisc T C))
    {r : ℝ} (hr₀ : 0 < r) (hr : r ≤ Real.pi)
    (hBand : r ≤ P.hRun.selection.s.val / P.hRun.support.val) :
    let sp := P.hRun.support
    let u := packet8RouteBEndpointRate sp
    let q : P188.Pos := ⟨C.κ, C.κ_pos⟩
    let i : P188.Pos := ⟨C.c₁, C.c₁_pos⟩
    let g : P188.Pos := ⟨C.cΓ, C.cΓ_pos⟩
    let p := packet8RouteBItem5PricesAt sp u q i g
    let b := packet8ShortLagPreselectionUnitDegree sp u q i g
    (hUnitDegree : b ≤ C.ρ) →
    (Packet8AtomicEventuallyOn P fun A _ =>
      let T := A.trajectory
      let X := packet8NativeRunYPhysical T
      T.IsMatched ∧ ∀ j,
        (physicalKernelChart (movingNativeChart T.outer) false).item5ShellControl
          j (X.oldPair j) p.2.2.val p.1.val p.2.1.val 1 ∧
        SourceRGShellBounds T.native j p.2.2.val (p.1.val / 2) (p.2.1.val / 2)
          (criticalComplexShells T.native (fun t => (T.normalization.z t : ℂ)) true j)) →
    Packet8AtomicEventuallyOn P fun A _ =>
      let T := A.trajectory
      let X := packet8NativeRunYPhysical T
      let Y := X.withoutLocalMass
      ∀ (m : ℕ) (A : Fin (m + 1) → CoefficientRgEdge → ℂ),
        (∀ i t, RouteBBandProfile r (fun z => A i (z,t))) → ∀ j : ℕ, 0 < j →
          HasSum (fun e : Fin (m + 1) → CoefficientRgEdge =>
            (X.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 -
              Y.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0) * ∏ i, A i (e i)) 0 := by
  intro sp u q i g p b hUnitDegree hShellPrices
  let H := packet8RouteBItem5CostAndFiniteUnitAt_withDegree_of_uniformUnitJet
    p.1.property p.2.1.property p.2.2.property one_pos one_pos zero_le_one one_pos
    (show 0 ≤ 16 * sp.val by positivity [sp.property])
  let k := H.choose
  let bHalf := H.choose_spec.choose_spec.choose_spec.choose
  let δ := H.choose_spec.choose_spec.choose_spec.choose_spec.choose
  obtain ⟨B₀, C₀, hδ, _, hbHalf, _, _, _, _, _, _, _, _, _, hProduce⟩ :=
    H.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hb : b = 2 * bHalf := rfl
  have hbPos : 0 < b := by rw [hb]; positivity
  have hκ₀ : p.2.2.val ≤ C.κ / 96 := min_le_left _ _
  have hRate : 12 * p.2.2.val ≤ C.κ / 8 := by linarith only [hκ₀]
  have hGramPrice : C.cΓ ≤ p.2.1.val := by
    change C.cΓ ≤ 2 * max C.cΓ _
    exact (le_max_left _ _).trans
      (le_mul_of_one_le_left (C.cΓ_pos.le.trans (le_max_left _ _)) (by norm_num))
  have hShellPrices' : Packet8AtomicEventuallyOn P fun A _ =>
      let T := A.trajectory
      let X := packet8NativeRunYPhysical T
      T.IsMatched ∧ ∀ j,
        (physicalKernelChart (movingNativeChart T.outer) false).item5ShellControl
          j (X.oldPair j) p.2.2.val (2 * (p.1.val / 2)) (2 * (p.2.1.val / 2)) 1 ∧
        SourceRGShellBounds T.native j p.2.2.val (p.1.val / 2) (p.2.1.val / 2)
          (criticalComplexShells T.native (fun t => (T.normalization.z t : ℂ)) true j) := by
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hShellPrices
  have hOrd := packet8_shortLagPhysicalAndLinearUnitAdmission_on_stoppedSelection
    P hDensity hCaps p.2.2.property.le hbPos.le hRate hUnitDegree hδ hShellPrices'
  obtain ⟨hDegreeAtScale, a, K₀, σ, hσ, ha, hGerm⟩ := hDensity
  obtain ⟨βg, hg⟩ := along_stopped P.hRun hGerm
  obtain ⟨βf, hf⟩ := along_stopped P.hRun hFlow
  have hGeometry : P188.Along P.hRun.selection (fun _ T =>
      (∑ wa : Fin 2 × Fin 2, ‖(physicalKernelChart (movingNativeChart T.outer) false).unitJet
        wa.1 wa.2‖) ≤ 16 * sp.val ∧ infraredScale T.native.shell 0 = P.hRun.selection.s.val / 2) := by
    apply Eventually.of_forall
    intro β hβ ξ j sites
    let T := P188.run P.hRun.selection β hβ ξ j sites
    exact ⟨packet8RouteB_unitJetSum_le_of_member P.hRun.selection.P j T.parameter,
      T.nativeScale_zero_eq⟩
  obtain ⟨βu, hu⟩ := along_stopped P.hRun hGeometry
  obtain ⟨βd, hd⟩ := along_stopped P.hRun hDisc
  let qOrd := cPlanar / (4 * C.c₁)
  have hqOrd : 0 < qOrd := div_pos hPlanar (by positivity [C.c₁_pos])
  have hReserve : 2 * (C.c₁ / cPlanar) * qOrd < 1 := by
    have h : 2 * (C.c₁ / cPlanar) * qOrd = 1 / 2 := by
      dsimp [qOrd]
      field_simp [hPlanar.ne', C.c₁_pos.ne']
      norm_num
    rw [h]
    norm_num
  obtain ⟨Bdecay, qdecay, hqdecay, hScale⟩ := P.nativeScale_decay
  have hCold := (firstBulkRate_tendsto_zero Bdecay qdecay hqdecay).eventually_lt_const
    (div_pos hqOrd hM)
  obtain ⟨βcold,hColdAt⟩ := eventually_atTop.mp (hScale.and hCold)
  have hGeometryGap : P188.Along P.hRun.selection (fun _ T =>
      r ≤ momentumTorusDistance (T.native.shell.p 0) (T.native.shell.p 1) / 8) := by
    apply Eventually.of_forall
    intro β hβ ξ i sites
    let T := P188.run P.hRun.selection β hβ ξ i sites
    exact hBand.trans (routeB_massBand_le_selectedGap P.hRun.selection.P
      P.hRun.support.property i T.parameter)
  obtain ⟨βgap,hGap⟩ := along_stopped P.hRun hGeometryGap
  filter_upwards [hOrd, eventually_ge_atTop βg, eventually_ge_atTop βf, eventually_ge_atTop βu,
    eventually_ge_atTop βd, eventually_ge_atTop βcold, eventually_ge_atTop βgap] with β₀ hOrdAt hβg hβf hβu hβd hβcold hβgap
  intro hbase β hβ hbβ x y hx T X Y m A hA j hj
  obtain ⟨hUnit, hsEq⟩ := hu β₀ hβu β hβ hbβ x y hx
  obtain ⟨hT, hAt⟩ := hf β₀ hβf β hβ hbβ x y hx
  have hCorr := hg β₀ hβg β hβ hbβ x y hx
  have hDiscAt := hd β₀ hβd β hβ hbβ x y hx
  have hCost := (hProduce _ hUnit).1
  have hk : 0 < k := hCost.1
  have hkκ₀ : k ≤ p.2.2.val := hCost.2.1
  have hOrdT j := (hOrdAt hbase β hβ hbβ x y hx j).1
  simp only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hOrdT
  have hOrdT' j := Item5PrescribedExpansion.admissible_of_le_weights
    hk.le hkκ₀ hbPos.le le_rfl (hOrdT j)
  have hSpatial : 12 * k * Real.sqrt (infraredScale T.native.shell 0) ≤ a.val := by
    rw [hsEq]
    exact (mul_le_mul_of_nonneg_right
      (by linarith only [hkκ₀, hRate] : 12 * k ≤ C.κ / 8) (Real.sqrt_nonneg _)).trans ha
  have hWeight : b * Real.sqrt (infraredScale T.native.shell 0) ≤ 1 := by
    rw [hsEq]
    exact (mul_le_mul_of_nonneg_right hUnitDegree (Real.sqrt_nonneg _)).trans hDegreeAtScale
  obtain ⟨hUpper,hLimit⟩ := hColdAt β (hβcold.trans ((le_max_right ..).trans hβ))
  have hSize : M * P.nativeScale β ⟨(x,y),hx⟩ < qOrd := by
    rw [mul_comm]
    exact (lt_div_iff₀ hM).mp ((hUpper ⟨(x,y),hx⟩).trans_lt hLimit)
  have hMd : 0 ≤ M * P.nativeScale β ⟨(x,y),hx⟩ := by
    obtain ⟨_,_,O,_,_,_,hO,_,_⟩ := hAt.1
    exact mul_nonneg hM.le (O.dBeta_pos.le.trans hO)
  obtain ⟨κSrc,bSrc,hκSrc,hbSrc,hSectors⟩ := physicalHigherSectors_of_uniformItem5Admission
    p.1.property p.2.1.property p.2.2.property one_pos one_pos zero_le_one one_pos
    (show 0 ≤ 16 * sp.val by positivity [sp.property]) T hUnit hT hCorr hσ C hPlanar hDegree
    (hGram.trans hGramPrice) hMd hSize hReserve hAt (hAt.2.1 0) hSpatial hWeight
    hδ.le le_rfl hOrdT'

  -- The gap holds at every trajectory on the selected family.
  exact higherScalarCancellation_of_countedSectors T hT hCorr hσ C hPlanar hDegree
    hMd hSize hReserve hAt hDiscAt hr₀ hr (hGap β₀ hβgap β hβ hbβ x y hx)
    hκSrc hbSrc hSectors m A hA j hj

end TiltedIsing.Impl.RG.Weak51
