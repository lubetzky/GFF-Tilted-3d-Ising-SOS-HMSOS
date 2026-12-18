-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedBandReadFromSmearedScalar
public import TiltedIsing.Impl.RG.RouteBProjectedProfilePositionMass
public import TiltedIsing.Impl.RG.SelectedCausalFlowCaps
public import TiltedIsing.Impl.RG.DensitySelectedEnvelopeCaps
import TiltedIsing.Impl.RG.RouteBProjectedSingletonInduction
import TiltedIsing.Impl.RG.RouteBProjectedSelectedSingletonBase
import TiltedIsing.Impl.RG.RouteBProjectedPairInduction
import TiltedIsing.Impl.RG.RouteBProjectedPredecessors
import TiltedIsing.Impl.RG.RouteBProjectedSelectedPairRoots
import TiltedIsing.Impl.RG.RouteBProjectedSelectedVacuumDisplacements
import TiltedIsing.Impl.RG.RouteBProjectedPinnedScalarMass
import TiltedIsing.Impl.RG.RouteBProjectedVacuumAllocationTests
import TiltedIsing.Impl.RG.RouteBProjectedVacuumAllocationSum
import TiltedIsing.Impl.RG.RouteBPhysicalSpatialPrice
import TiltedIsing.Impl.RG.RouteBScaledItem5Read
import TiltedIsing.Impl.RG.RouteBReferenceRawSectorEnvelope

/-! # The projected band read on the selected physical trajectory -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3
open scoped ENNReal NNReal

/-- The selected absolute singleton disc and the counted pair predecessor
envelopes supply the projected read on the small source band. -/
theorem packet8RouteBProjectedBandReadAt_of_causalCaps_and_countedPredecessors
    {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {a c K₀ : P188.Pos} {σ : ℝ≥0} (hCorr : P188.Corrected T a c K₀ σ) (hσ : 0 < σ)
    (C : JetFlowConstants) {B M K cPlanar Cp u : ℝ}
    (hPlanar : 0 < cPlanar) (hCp : 0 < Cp) (hDegree : 50 * Real.sqrt cPlanar ≤ C.ρ)
    (hMd : 0 ≤ M * d) (hSize : M * d < u)
    (hSmall : C.c₁ / C.cΓ * u ≤ 1 / 4)
    (hReserve : 2 * max (Cp / cPlanar) (C.c₁ / cPlanar) * u < 1)
    (hFlow : Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp)
    (hDisc : Packet8SelectedRunningDisc T C)
    (hAnalytic : ∀ j E, AnalyticAt ℂ (T.shellSource (E := E) j) 0) (hPoint : T.ShellPointwise)
    {ell r : ℝ} (hell : 0 < ell) (hr : r ≤ Real.pi)
    (hGap : r ≤ momentumTorusDistance (T.native.shell.p 0) (T.native.shell.p 1) / 8)
    {k b : ℝ} (hk : 0 < k) (hb' : 8 * Real.sqrt cPlanar ≤ b) :
    let X := packet8NativeRunYPhysical T
    let Y := X.withoutLocalMass
    (∀ j, ∀ W ∈ ({X,Y} : Set _), ∃ L : ENNReal, L < ⊤ ∧
      Env (fun u (r : Item5RelativeSourceSlot 1) =>
        let v := r.atAnchor u
        let s := infraredScale T.native.shell j
        r.weight k b s s u * ‖W.toPrimitive.sourcePrepared j v.word v.degree v.legs v.positions‖ₑ) L) →
    Packet8RouteBProjectedBandReadAt T ell r := by
  classical
  intro X Y hEnv
  let P := X.toPrimitive
  let Q := Y.toPrimitive
  have hwX : X ∈ ({X,Y} : Set _) := Set.mem_insert _ _
  have hwY : Y ∈ ({X,Y} : Set _) := Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
  have hbPos : 0 < b := (mul_pos (by norm_num) (Real.sqrt_pos.mpr hPlanar)).trans_le hb'
  have hu : 0 ≤ u := hMd.trans hSize.le
  have hReserve' : 2 * (C.c₁ / cPlanar) * u < 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_max_right (Cp / cPlanar) (C.c₁ / cPlanar)) (by norm_num)) hu).trans_lt hReserve
  have hHalf : C.c₁ / cPlanar * (M * d) ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left hSize.le (div_nonneg C.c₁_pos.le hPlanar.le)
    linarith only [h,hReserve']
  obtain ⟨κ₀,hκ₀,hκ₀C,hPreparedDisc⟩ :=
    packet8RouteBProjected_singletonDisc_both_of_selected T hT hCorr hσ C
      hPlanar hDegree hMd hHalf hFlow hDisc
  obtain ⟨κ₁,hκ₁,hInd⟩ := packet8RouteBProjected_singletonPrepared_tested_eq_of_discMass T hT
  let κ := min κ₀ κ₁
  have hκ : 0 < κ := lt_min hκ₀ hκ₁
  have hκC : κ ≤ C.κ := (min_le_left κ₀ κ₁).trans hκ₀C
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hFlowParts := hFlow
  obtain ⟨_, hScale, hRatio, _, hPlane, _, hOrd⟩ := hFlowParts
  have hS (j : ℕ) : 0 < infraredScale T.native.shell j :=
    div_pos T.native.shell.dStar.property (by positivity)
  have hShell (j : ℕ) : SourceRGShellBounds T.native j κ C.c₁ cPlanar (T.shells j) := by
    obtain ⟨⟨hSupport, ⟨G⟩⟩, hSmooth⟩ := hPlane j
    exact ⟨⟨hSupport, coefficientRgReferenceTreeControl_of_smallerWeight G hκ.le hκC⟩, hSmooth⟩
  have hOrd' (j : ℕ) :
      let O := PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated j
      let s := infraredScale T.native.shell j
      O.FiniteAt κ C.ρ s ∧ C.c₁ / cPlanar * (O.normAt κ C.ρ s).toReal ≤ 1 / 2 := by
    intro O s
    have h := (O.normAt_le_of_spatialWeight_le (ρ := C.ρ) (hS j).le hκC).trans (hOrd j).1
    have hTo := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal hMd] at hTo
    exact ⟨h.trans_lt ENNReal.ofReal_lt_top,
      (mul_le_mul_of_nonneg_left hTo (div_nonneg C.c₁_pos.le hPlanar.le)).trans hHalf⟩
  have hNorm (j : ℕ) :
      let ζ := 1 + KernelChart.z (P.state (j + 1)).1
      ζ ≠ 0 ∧ ‖ζ⁻¹‖ ≤ 17 / 16 := by
    intro ζ
    have hLower := T.prescription_normalization_ge (fun k => (hRatio k).trans (by norm_num)) j
    have hpos : 0 < ‖T.prescription.normalization j‖ := lt_of_lt_of_le (by norm_num) hLower
    change (1 + (P.history (j + 1)).2) ≠ 0 ∧ ‖(1 + (P.history (j + 1)).2)⁻¹‖ ≤ 17/16
    have hDiv : 1 + (P.history (j + 1)).2 = T.prescription.normalization j :=
      T.nativeState_divisor_eq_prescription hT j
    rw [hDiv]
    refine ⟨norm_pos_iff.mp hpos, ?_⟩
    rw [norm_inv, inv_eq_one_div, div_le_iff₀ hpos]
    linarith only [hLower]
  have hSingle (t : Fin 3) (A : Pt → ℂ) (hA : RouteBBandProfile r A) (hMean : (∑' z, A z) ≠ 0)
      (j : ℕ) (hj : 0 < j) (n : ℕ) (hn : 2 ≤ n) :
      RouteBTestedEq Real.pi (jetAdaptedLowRegion T.native j) n
        (routeBSmear₁ A t (P.sourcePrepared j)) (routeBSmear₁ A t (Q.sourcePrepared j)) :=
    hInd κ hκ (min_le_right _ _) hρ hDegree hShell hScale hOrd' t r A hA hMean hGap hNorm
      (fun j Z hZ => hPreparedDisc hκ (min_le_left _ _) Z hZ t j)
      (fun n _ => packet8RouteBProjected_firstSingletonTest_of_selectedDisc T hT hCorr hσ C
        hPlanar hDegree hMd hHalf hFlow hDisc t r Real.pi A hA hGap n) j hj n hn
  have hPairSector (j : ℕ) (Z : _) (hZ : Z ∈ ({X,Y} : Set _)) (c : Fin 2 → Fin 3) :
      Summable (correctionSectorRow (Z.toPrimitive.sourcePrepared j) c k b (infraredScale T.native.shell j)) := by
    obtain ⟨L,hL,h⟩ := hEnv j Z hZ
    exact routeB_correctionSector_summable_of_relativeSourceEnvelope
      _ hk.le hbPos.le (hS j) 1 c hL h
  have hRoots (j : ℕ) (Z : _) (hZ : Z ∈ ({X,Y} : Set _)) :=
    packet8RouteBProjected_pairRoots_of_selectedDisc_and_pairSector T hT hCorr hσ C hPlanar hDegree
      hMd hSize hReserve' hFlow hDisc hk.le hb' j Z hZ (hPairSector j Z hZ)
  have hBBF (j : ℕ) (Z : _) (hZ : Z ∈ ({X,Y} : Set _)) :=
    packet8RouteBProjected_vacuumDisplacements_of_selectedDisc_and_pairSector T hT hCorr hσ C
      hPlanar hCp.le hDegree hMd hSize hReserve hFlow hDisc hk hb' j Z hZ (hPairSector j Z hZ)
  apply packet8RouteBProjectedBandReadAt_of_smearedScalar_nonzeroMean T hell hr hPoint
  · intro j i t p v h
    exact p180Item5Read_routeBScale_of_read X hell
      (p8YPhysical_item5Read_of_selectedDisc T hT hCorr hσ C hCp hu hSize.le hSmall
        hFlow hDisc hAnalytic j i t p v h)
  · intro j _
    exact packet8RouteBProjected_physicalPreparedCovariant T hT j
  · intro j _ i t
    exact (((packet8RouteB_item5Kernel_summable_of_BBFRows X j i t 1 (hBBF j X hwX i t)).add
      (packet8RouteB_item5Kernel_summable_of_BBFRows Y j i t 1 (hBBF j Y hwY i t))).of_nonneg_of_le
        (fun _ => norm_nonneg _) (fun z => norm_sub_le _ _))
  · intro j hj i t A B hA hB hMeanA hMeanB
    let c : Fin 2 → Fin 3 := ![i,t]
    let O := PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated j
    have hPg : P.paired j = sourceRGPairing T.native T.shells j :=
      (p8YPhysical_state_of_isMatched T hT j).2
    have hQg : Q.paired j = sourceRGPairing T.native T.shells j :=
      (X.withoutLocalMass_ordinaryInputs j).1.trans hPg
    have hOP : P.sourcePrepared j [] = O.value :=
      (p8YPhysical_preparedOrdinary_and_divisor_of_isMatched T hT j).1
    have hOQ : Q.sourcePrepared j [] = O.value :=
      (X.withoutLocalMass_ordinaryInputs j).2.trans hOP
    obtain ⟨hCovP,hCovQ⟩ := packet8RouteBProjected_physicalPreparedCovariant T hT j
    have hPair := packet8RouteBProjected_pairPrepared_tested_eq_of_singletonTests T hT hκ.le hρ
      hk.le hbPos hShell hScale (fun j => (hOrd' j).1) A B hA.1 hB.1 c
      (fun j Z hZ t => hPreparedDisc hκ (min_le_left _ _) Z hZ t j) hEnv
      (fun j Z hZ n a => hRoots j Z hZ c n a) (fun j hj l n hn => by
        fin_cases l
        · exact hSingle i A hA hMeanA j hj n hn
        · exact hSingle t B hB hMeanB j hj n hn) j hj
    let g := sourceRGPairing T.native T.shells j
    have hRowsP := (hBBF j X hwX i t).comp_injective
      (Equiv.prodCongr (Equiv.neg Pt) (Equiv.refl (BulkVacuumRowIndex 2))).injective
    have hRowsQ := (hBBF j Y hwY i t).comp_injective
      (Equiv.prodCongr (Equiv.neg Pt) (Equiv.refl (BulkVacuumRowIndex 2))).injective
    have hAP : Summable (fun z : Pt × BulkVacuumRowIndex 2 =>
        ‖bulkVacuumBBFRow g (P.sourcePrepared j) [(0,c 0),(z.1,c 1)] z.2‖) := by
      change Summable (fun z : Pt × BulkVacuumRowIndex 2 =>
        ‖bulkVacuumBBFRow (P.paired j) (P.sourcePrepared j) [(0,i),(-(-z.1),t)] z.2‖) at hRowsP
      rw [hPg] at hRowsP
      refine hRowsP.congr (fun z => ?_)
      exact congrArg (fun x : Pt =>
        ‖bulkVacuumBBFRow g (P.sourcePrepared j) [(0,i),(x,t)] z.2‖) (neg_neg (z.1 : Pt))
    have hAQ : Summable (fun z : Pt × BulkVacuumRowIndex 2 =>
        ‖bulkVacuumBBFRow g (Q.sourcePrepared j) [(0,c 0),(z.1,c 1)] z.2‖) := by
      change Summable (fun z : Pt × BulkVacuumRowIndex 2 =>
        ‖bulkVacuumBBFRow (Q.paired j) (Q.sourcePrepared j) [(0,i),(-(-z.1),t)] z.2‖) at hRowsQ
      rw [hQg] at hRowsQ
      refine hRowsQ.congr (fun z => ?_)
      exact congrArg (fun x : Pt =>
        ‖bulkVacuumBBFRow g (Q.sourcePrepared j) [(0,i),(x,t)] z.2‖) (neg_neg (z.1 : Pt))
    have hCancel := routeB_pairVacuum_smeared_eq_of_allocationTests g
      (P.sourcePrepared j) (Q.sourcePrepared j) hCovP hCovQ A B hA.1 hB.1 c hAP hAQ
    change (∑' z : Pt × Pt, A z.1 * B z.2 *
      (connectedScalar (P.paired j) (P.sourcePrepared j) [(z.1,i),(z.2,t)] -
        connectedScalar (Q.paired j) (Q.sourcePrepared j) [(z.1,i),(z.2,t)])) = 0
    rw [hPg,hQg]
    refine hCancel ?_
    intro r d owner
    have hLen (l : Fin (r + 1)) : 2 ≤ (d.family.words l).length := by rw [d.length]; omega
    refine routeB_pairVacuumAllocation_smeared_eq T.native T.shells j (hShell j)
      (hScale j) hρ d (P.sourcePrepared j) (Q.sourcePrepared j) O (hOrd' j).1 hOP hOQ
      A B c owner ?_ (hSingle i A hA hMeanA j hj _ (hLen _))
      (hSingle t B hB hMeanB j hj _ (hLen _)) (hPair _ (hLen _))
    intro W hW
    let n₀ := (d.family.words (owner 0)).length
    let n₁ := (d.family.words (owner 1)).length
    have hPos (Z : _) (hZ : Z ∈ ({X,Y} : Set _))
        (hCov : PhysicalT2SourceCovariant T.native.shell.p (Z.toPrimitive.sourcePrepared j)) :
        let U := Z.toPrimitive.sourcePrepared j
        (Summable (fun z : Pt × (Fin n₀ → JetLeg × Pt) =>
          ‖A z.1 * U [(z.1,i)] n₀ (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖)) ∧
        (Summable (fun z : Pt × (Fin n₁ → JetLeg × Pt) =>
          ‖B z.1 * U [(z.1,t)] n₁ (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖)) ∧
        (Summable (fun z : (Pt × Pt) × (Fin n₀ → JetLeg × Pt) =>
          ‖(A z.1.1 * B z.1.2) * U [(z.1.1,c 0),(z.1.2,c 1)] n₀
            (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖)) := by
      obtain ⟨L,hL,hE⟩ := hEnv j Z hZ
      have hn : n₀ - 2 + 2 = n₀ := by have := hLen (owner 0); omega
      have hA' := packet8RouteB_singletonProfile_positionMass_of_discMass hCov i
        hκ.le hρ (hS j) (hPreparedDisc hκ (min_le_left _ _) Z hZ i j) A hA.1 n₀
      have hB' := packet8RouteB_singletonProfile_positionMass_of_discMass hCov t
        hκ.le hρ (hS j) (hPreparedDisc hκ (min_le_left _ _) Z hZ t j) B hB.1 n₁
      have hPair' := packet8RouteB_pairProfile_positionMass_of_preparedEnvelope hCov c hk.le hbPos
        (hS j) hL hE A B hA.1 hB.1 (n₀ - 2)
      rw [hn] at hPair'
      exact ⟨hA',hB',hPair'⟩
    rcases Set.mem_insert_iff.mp hW with rfl | h
    · exact hPos X hwX hCovP
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact hPos Y hwY hCovQ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
