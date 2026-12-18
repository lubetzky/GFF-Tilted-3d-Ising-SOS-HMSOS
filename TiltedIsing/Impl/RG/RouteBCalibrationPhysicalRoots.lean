-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBCalibrationRootWeights
public import TiltedIsing.Impl.RG.RouteBProjectedSelectedSingletonDisc
import TiltedIsing.Impl.RG.CoefficientRgSourceMergerChannel
import TiltedIsing.Impl.RG.RouteBProjectedPredecessors

/-! # Relative root mass on the selected trajectory -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3
open scoped ENNReal NNReal

/-- On the matched trajectory the causal bounds supply the ordinary and
singleton reserves of both runs. The higher-source sectors can use its
own rate and degree weight, provided it retains the common Gram floor. -/
theorem packet9RouteB_physicalRelativeRoots_of_selectedDisc_and_higherSectors
    {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {a c K₀ : P188.Pos} {σ : ℝ≥0} (hCorr : P188.Corrected T a c K₀ σ) (hσ : 0 < σ)
    (C : JetFlowConstants) {B M K cPlanar Cp q : ℝ}
    (hPlanar : 0 < cPlanar) (hDegree : 50 * Real.sqrt cPlanar ≤ C.ρ)
    (hMd : 0 ≤ M * d) (hSize : M * d < q) (hReserve : 2 * (C.c₁ / cPlanar) * q < 1)
    (hFlow : Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp)
    (hDisc : Packet8SelectedRunningDisc T C)
    {κSrc bSrc : ℝ} (hκSrc : 0 ≤ κSrc) (hbSrc : 8 * Real.sqrt cPlanar ≤ bSrc)
    (j m : ℕ) :
    let Y := packet8NativeRunYPhysical T
    ∀ X ∈ ({Y, Y.withoutLocalMass} : Set (Item5PrescribedExpansion
        (physicalKernelChart (movingNativeChart T.outer) false))),
      let U := X.toPrimitive.sourcePrepared j
      (∀ {l : ℕ}, 2 ≤ l → l ≤ m + 1 → ∀ col : Fin l → Fin 3,
        Summable (correctionSectorRow U col κSrc bSrc (infraredScale T.native.shell j))) →
      ∀ (c : Fin (m + 1) → Fin 3) (n : ℕ) (a : Fin (n + 2) → JetLeg),
        Summable (fun z : (Fin m → Pt) × (OrderedFieldRoot × (Fin (n + 2) → Pt)) =>
          ‖orderedFieldRoot (X.toPrimitive.paired j) U (List.ofFn (fun i => (Fin.cons (α := fun _ => Pt) 0 z.1 i, c i)))
            z.2.1 (n + 2) a z.2.2‖) := by
  intro Y X hX U hHigher cols n α
  let A := movingNativeChart T.outer
  let W := PhysicalT2BulkHistory.input A T.compensated j
  let s := infraredScale T.native.shell j
  let g := X.toPrimitive.paired j
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  have hSmall : C.c₁ / cPlanar * (M * d) ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_left hSize.le (div_nonneg C.c₁_pos.le hPlanar.le)
    linarith only [h, hReserve]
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
  let k := min κ κSrc
  have hk : 0 ≤ k := le_min hκ.le hκSrc
  have hkC : k ≤ C.κ := (min_le_left κ κSrc).trans hκC
  obtain ⟨G⟩ : Nonempty (JetKernelTreeShellControl g k s C.c₁ cPlanar) := by
    rw [hBoth.1]
    obtain ⟨⟨_, ⟨G⟩⟩, _⟩ := hShell j
    exact coefficientRgReferenceTreeControl_of_smallerWeight G hk hkC
  have hG : SourceMergerRowBounds (sourceRGRescaledPairing g s) k s C.c₁ cPlanar Cp := by
    apply SourceMergerRowBounds.ofRescaled G
    intro l m
    have hTrans := g.translate (-m.2) l m
    simp only [add_neg_cancel, ← sub_eq_add_neg] at hTrans
    rw [← hTrans, hBoth.1]
    refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (hPoint j l.1 m.1 (l.2 - m.2))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hkC (Real.sqrt_nonneg _))
  exact packet9RouteB_orderedRelativeRoots_of_commonWeights hG hκ.le hκSrc C.c₁_pos.le hPlanar
    (by linarith only [hDegree, Real.sqrt_nonneg cPlanar]) hbSrc hReserve U hBoth.2.2 W hBoth.2.1
    hFinite hOrd' hOne' hHigher cols n α

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
