-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedVacuumCommonWeights
public import TiltedIsing.Impl.RG.RouteBProjectedSelectedSingletonDisc
import TiltedIsing.Impl.RG.RouteBProjectedPredecessors

/-! # Joint vacuum displacement mass on the selected trajectory -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3
open scoped ENNReal NNReal

/-- On both selected runs the counted pair sector and the causal marked
disc give the absolute vacuum BBF rows over the relative displacement. -/
theorem packet8RouteBProjected_vacuumDisplacements_of_selectedDisc_and_pairSector
    {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {a c K₀ : P188.Pos} {σ : ℝ≥0} (hCorr : P188.Corrected T a c K₀ σ) (hσ : 0 < σ)
    (C : JetFlowConstants) {B M K cPlanar Cp q : ℝ}
    (hPlanar : 0 < cPlanar) (hCp : 0 ≤ Cp) (hDegree : 50 * Real.sqrt cPlanar ≤ C.ρ)
    (hMd : 0 ≤ M * d) (hSize : M * d < q) (hReserve : 2 * max (Cp / cPlanar) (C.c₁ / cPlanar) * q < 1)
    (hFlow : Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp)
    (hDisc : Packet8SelectedRunningDisc T C)
    {κPair bPair : ℝ} (hκPair : 0 < κPair) (hbPair : 8 * Real.sqrt cPlanar ≤ bPair)
    (j : ℕ) :
    let Y := packet8NativeRunYPhysical T
    ∀ X ∈ ({Y, Y.withoutLocalMass} : Set (Item5PrescribedExpansion
        (physicalKernelChart (movingNativeChart T.outer) false))),
      let U := X.toPrimitive.sourcePrepared j
      (∀ c : Fin 2 → Fin 3, Summable (correctionSectorRow U c κPair bPair
        (infraredScale T.native.shell j))) →
      ∀ i t : Fin 3, Summable (fun z : Pt × BulkVacuumRowIndex 2 =>
        ‖bulkVacuumBBFRow (X.toPrimitive.paired j) U [(0,i),(-z.1,t)] z.2‖) := by
  intro Y X hX U hPair i t
  let A := movingNativeChart T.outer
  let W := PhysicalT2BulkHistory.input A T.compensated j
  let s := infraredScale T.native.shell j
  let g := X.toPrimitive.paired j
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  have hReserve' : 2 * (C.c₁ / cPlanar) * q < 1 := by
    have hq : 0 ≤ q := hMd.trans hSize.le
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right (Cp / cPlanar) (C.c₁ / cPlanar)) (by norm_num)) hq).trans_lt
      hReserve
  have hSmall : C.c₁ / cPlanar * (M * d) ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_left hSize.le (div_nonneg C.c₁_pos.le hPlanar.le)
    linarith only [h, hReserve']
  obtain ⟨κ, hκ, hκC, hOne⟩ := packet8RouteBProjected_singletonDisc_both_of_selected T hT hCorr hσ
    C hPlanar hDegree hMd hSmall hFlow hDisc
  have hOne' := fun t => hOne hκ le_rfl X hX t j
  obtain ⟨_, _, _, _, hShell, hPoint, hOrd⟩ := hFlow
  have hNorm : W.normAt κ C.ρ s ≤ ENNReal.ofReal (M*d) :=
    (W.normAt_le_of_spatialWeight_le hs.le hκC).trans (hOrd j).1
  have hFinite : W.FiniteAt κ C.ρ s := hNorm.trans_lt ENNReal.ofReal_lt_top
  have hOrd' : (W.normAt κ C.ρ s).toReal < q := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm
    rw [ENNReal.toReal_ofReal hMd] at h
    exact h.trans_lt hSize
  have hPhysicalPair := (p8YPhysical_state_of_isMatched T hT j).2
  have hPhysicalOrd := (p8YPhysical_preparedOrdinary_and_divisor_of_isMatched T hT j).1
  have hBoth : g = sourceRGPairing T.native T.shells j ∧ U [] = W.value ∧
      PhysicalT2SourceCovariant T.native.shell.p U := by
    obtain ⟨hFull,hProjected⟩ := packet8RouteBProjected_physicalPreparedCovariant T hT j
    rcases (show X = Y ∨ X = Y.withoutLocalMass by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hX) with rfl | rfl
    · exact ⟨hPhysicalPair, hPhysicalOrd, hFull⟩
    · exact ⟨(Y.withoutLocalMass_ordinaryInputs j).1.trans hPhysicalPair,
        (Y.withoutLocalMass_ordinaryInputs j).2.trans hPhysicalOrd, hProjected⟩
  let k := min κ κPair
  have hk : 0 ≤ k := le_min hκ.le hκPair.le
  have hkC : k ≤ C.κ := (min_le_left κ κPair).trans hκC
  obtain ⟨G⟩ : Nonempty (JetKernelTreeShellControl g k s C.c₁ cPlanar) := by
    rw [hBoth.1]
    obtain ⟨⟨_, ⟨G⟩⟩, _⟩ := hShell j
    exact coefficientRgReferenceTreeControl_of_smallerWeight G hk hkC
  have hPoint' (l m : JetLeg × Pt) :
      ‖g.value l m‖ * jetKernelOneStepLineWeight k s (l.2 - m.2) ≤
        Cp * s ^ (1 + (l.1.2.order + m.1.2.order)) := by
    have hTrans := g.translate (-m.2) l m
    simp only [add_neg_cancel, ← sub_eq_add_neg] at hTrans
    rw [← hTrans, hBoth.1]
    refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (hPoint j l.1 m.1 (l.2 - m.2))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hkC (Real.sqrt_nonneg _))
  exact packet8RouteB_vacuumDisplacements_of_commonWeights G hPoint' hκ hκPair hCp
    (by linarith only [hDegree, Real.sqrt_nonneg cPlanar]) hbPair hReserve U hBoth.2.2 W hBoth.2.1
    hFinite hOrd' hOne' hPair i t

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
