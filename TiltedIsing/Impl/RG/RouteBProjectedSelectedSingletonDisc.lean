-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedSingletonDiscPropagation
public import TiltedIsing.Impl.RG.RouteBProjectedSelectedSingletonBase
import TiltedIsing.Impl.RG.RouteBProjectedPreparedRecursion
import TiltedIsing.Impl.RG.DensitySelectedUnitDiscStep
import TiltedIsing.Impl.RG.DensitySelectedOrdinaryAction
import all TiltedIsing.Impl.RG.RouteBPhysicalSpatialPrice

/-! # The selected singleton disc on both Route B runs -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3
open scoped ENNReal NNReal

/-- The corrected seed and the causal ordinary bounds control the full
singleton discs of both prepared runs at every visited depth. The smaller
spatial rate is chosen using the uniform cap. -/
theorem packet8RouteBProjected_singletonDisc_both_of_selected
    {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {a c K₀ : P188.Pos} {σ : ℝ≥0} (hCorr : P188.Corrected T a c K₀ σ) (hσ : 0 < σ)
    (C : JetFlowConstants) {B M K cPlanar Cp : ℝ}
    (hPlanar : 0 < cPlanar) (hDegree : 50 * Real.sqrt cPlanar ≤ C.ρ)
    (hMd : 0 ≤ M * d) (hSmall : C.c₁ / cPlanar * (M * d) ≤ 1 / 2)
    (hFlow : Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp)
    (hDisc : Packet8SelectedRunningDisc T C) :
    ∃ κ₀ > (0 : ℝ), κ₀ ≤ C.κ ∧ ∀ {κ : ℝ}, 0 < κ → κ ≤ κ₀ →
      let Y := packet8NativeRunYPhysical T
      ∀ X ∈ ({Y, Y.withoutLocalMass} : Set (Item5PrescribedExpansion
        (physicalKernelChart (movingNativeChart T.outer) false))),
      ∀ (t : Fin 3) (j : ℕ), Summable (fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ C.ρ (infraredScale T.native.shell j) 0 z *
          ‖X.toPrimitive.sourcePrepared j [(0,t)] z.1 z.2.1 z.2.2‖) := by
  obtain ⟨cap, hcap, hProduce⟩ := physicalPrefix_singletonDiscMass_of_seed_and_ordinary
  refine ⟨min cap C.κ, lt_min hcap C.κ_pos, min_le_right _ _, ?_⟩
  intro κ hκ hκ₀ Y X hX t j
  let A := movingNativeChart T.outer
  let D := physicalKernelChart A false
  let Z := Y.toPrimitive
  let J := PhysicalT2BulkHistory.input A T.compensated
  let s := infraredScale T.native.shell
  have hκC : κ ≤ C.κ := hκ₀.trans (min_le_right _ _)
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  obtain ⟨_, _, hRatio, _, hShell, _, hOrd⟩ := hFlow
  have hs (l : ℕ) : 0 < s l := div_pos T.native.shell.dStar.property (by positivity)
  have hBound (l : ℕ) : (J l).normAt κ C.ρ (s l) ≤ ENNReal.ofReal (M*d) :=
    ((J l).normAt_le_of_spatialWeight_le (hs l).le hκC).trans (hOrd l).1
  have hFinite (l : ℕ) : (J l).FiniteAt κ C.ρ (s l) :=
    (hBound l).trans_lt ENNReal.ofReal_lt_top
  have hSmall' (l : ℕ) : C.c₁ / cPlanar * ((J l).normAt κ C.ρ (s l)).toReal ≤ 1/2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hBound l)
    rw [ENNReal.toReal_ofReal hMd] at h
    exact (mul_le_mul_of_nonneg_left h (div_nonneg C.c₁_pos.le hPlanar.le)).trans hSmall
  have hShared (l : ℕ) : X.toPrimitive.paired l = Z.paired l ∧
      X.toPrimitive.sourcePrepared l [] = Z.sourcePrepared l [] ∧
      X.toPrimitive.history = Z.history := by
    rcases (show X = Y ∨ X = Y.withoutLocalMass by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hX) with rfl | rfl
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨(Y.withoutLocalMass_ordinaryInputs l).1, (Y.withoutLocalMass_ordinaryInputs l).2, rfl⟩
  have hRows (l : ℕ) :
      Nonempty (JetKernelTreeShellControl (X.toPrimitive.paired l) κ (s l) C.c₁ cPlanar) ∧
      X.toPrimitive.sourcePrepared l [] = (J l).value ∧
      ‖(1 + KernelChart.z (X.toPrimitive.state (l+1)).1)⁻¹‖ ≤ 17/16 ∧
      (J l).FiniteAt κ C.ρ (s l) ∧ C.c₁ / cPlanar * ((J l).normAt κ C.ρ (s l)).toReal ≤ 1/2 := by
    obtain ⟨hPair, hEmpty, hHist⟩ := hShared l
    have hG : Nonempty (JetKernelTreeShellControl (Z.paired l) κ (s l) C.c₁ cPlanar) := by
      rw [(p8YPhysical_state_of_isMatched T hT l).2]
      obtain ⟨⟨_,⟨G⟩⟩,_⟩ := hShell l
      exact coefficientRgReferenceTreeControl_of_smallerWeight G hκ.le hκC
    have hZ : 1 + KernelChart.z (X.toPrimitive.state (l+1)).1 = T.prescription.normalization l := by
      change 1 + (X.toPrimitive.history (l+1)).2 = _
      rw [hHist]
      exact T.nativeState_divisor_eq_prescription hT l
    have hLower := T.prescription_normalization_ge (fun k => (hRatio k).trans (by norm_num)) l
    have hInv : ‖(T.prescription.normalization l)⁻¹‖ ≤ 17/16 := by
      rw [norm_inv, inv_eq_one_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hLower)]
      linarith only [hLower]
    refine ⟨?_, hEmpty.trans (p8YPhysical_preparedOrdinary_and_divisor_of_isMatched T hT l).1,
      ?_, hFinite l, hSmall' l⟩
    · rw [hPair]
      exact hG
    · rw [hZ]
      exact hInv
  obtain ⟨R₀, B₀, radii, hRunning, _⟩ := hDisc
  have hRunning' := runningDisc_with_smaller_spatialWeight hκC hρ hRunning
  have hAnalytic := T.runningSourceInput_analyticAt_of_series 0 radii (hRunning'.2.2.2.2 0).1
  let e : Fin 1 → CoefficientRgEdge := fun _ => (0,t)
  have hWord : List.ofFn e = [(0,t)] := by simp [e, List.ofFn_succ]
  have hExterior := (p8YIncoming_exteriorFields_of_isMatched_and_analytic T hT 0 hAnalytic (List.ofFn e)).1
  have hSeed := p8YDiscMass_of_runningWordMass T 0 hκ.le hρ (by norm_num : 0 < (1 : ℕ))
    e (Z.sourcePrepared 0 (List.ofFn e)) hExterior
    (fun n hn α x => packet8NativeRunYPhysical_initial_readout_eq_native_of_P188 T hT hCorr hσ
      (by norm_num : 0 < (1 : ℕ)) e (by omega : 0 < n) α x)
    (((hRunning'.2.2.2.2 0).2 (by norm_num : (1 : ℕ) ≠ 0) e).1)
  have hSame : X.toPrimitive.sourcePrepared 0 [(0,t)] = Z.sourcePrepared 0 [(0,t)] := by
    rcases (show X = Y ∨ X = Y.withoutLocalMass by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hX) with rfl | rfl
    · rfl
    · simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput,
        ne_eq, not_true_eq_false, false_and, ite_false]
      rfl
  have hInitial : SourceRGRawExteriorField (X.toPrimitive.sourcePrepared 0 [(0,t)]) := by
    rw [hSame]
    simpa only [hWord] using hExterior
  have hInitialMass : Summable (fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ C.ρ (s 0) 0 z *
        ‖X.toPrimitive.sourcePrepared 0 [(0,t)] z.1 z.2.1 z.2.2‖) := by
    simpa only [hWord, hSame] using hSeed
  exact (hProduce A X.toPrimitive hκ (hκ₀.trans (min_le_left _ _)) hρ hDegree
    J hRows t hInitial hInitialMass j).2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
