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

import all TiltedIsing.Impl.RG.RouteBHigherFieldRoots
import all TiltedIsing.Impl.RG.RouteBHigherVacuumExchange
import all TiltedIsing.Impl.RG.RouteBHigherVacuumMass
import all TiltedIsing.Impl.RG.RouteBSingletonZeroMean
import all TiltedIsing.Impl.RG.RouteBProjectedProfilePositionMass
import TiltedIsing.Impl.RG.RouteBCalibrationPhysicalRoots

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3
open scoped ENNReal NNReal

private theorem singletonSmearedPositionMass
    (Z : SourceWord → Raw) (n : ℕ) (A : Fin 1 → Pt → ℂ) (c : Fin 1 → Fin 3)
    (h : Summable (fun z : Pt × (Fin n → JetLeg × Pt) =>
      ‖A 0 z.1 * Z [(z.1,c 0)] n (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖)) :
    Summable (fun z : (Fin 1 → Pt) × (Fin n → JetLeg × Pt) =>
      ‖(∏ t, A t (z.1 t)) * Z (List.ofFn (fun t => (z.1 t,c t))) n
        (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖) := by
  let pack (z : (Fin 1 → Pt) × (Fin n → JetLeg × Pt)) :
      Pt × (Fin n → JetLeg × Pt) := (z.1 0,z.2)
  have hPack : Function.Injective pack := by
    intro z w h
    have hfst : z.1 0 = w.1 0 := congrArg Prod.fst h
    have hsnd : z.2 = w.2 := congrArg (fun v : Pt × (Fin n → JetLeg × Pt) => v.2) h
    refine Prod.ext (funext fun i => ?_) hsnd
    rw [show i = 0 from Subsingleton.elim _ _]
    exact hfst
  simp only [Fin.prod_univ_one, List.ofFn_succ, List.ofFn_zero]
  exact h.comp_injective hPack

private theorem higherSmearedPositionMass_of_sector
    {p : Fin 2 → ℝ × ℝ} (Z : SourceWord → Raw) (hCov : PhysicalT2SourceCovariant p Z)
    {k b s : ℝ} (hk : 0 ≤ k) (hb : 0 < b) (hs : 0 < s)
    (m n : ℕ) (A : Fin (m + 1) → Pt → ℂ) (c : Fin (m + 1) → Fin 3)
    (hA : ∀ i, Summable (fun x => ‖A i x‖))
    (hSector : Summable (correctionSectorRow Z c k b s)) :
    Summable (fun z : (Fin (m + 1) → Pt) × (Fin (n + 2) → JetLeg × Pt) =>
      ‖(∏ t, A t (z.1 t)) * Z (List.ofFn (fun t => (z.1 t,c t))) (n + 2)
        (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖) := by
  let U : (Fin (m + 1) → Pt) → Raw :=
    fun x q a y => (∏ i, A i (x i)) * Z (List.ofFn (fun i => (x i,c i))) q a y
  have hU (a : Fin (n + 2) → JetLeg) :
      Summable (fun z : (Fin (m + 1) → Pt) × (Fin (n + 2) → Pt) =>
        ‖U z.1 (n + 2) a z.2‖) :=
    packet9RouteB_profile_positionMass_of_relative hCov c a A (hA 0)
      (M := fun i => ∑' x, ‖A i.succ x‖)
      (fun i => tsum_nonneg fun _ => norm_nonneg _) (fun i x => (hA i.succ).le_tsum x
        (fun _ _ => norm_nonneg _))
      (sourcePinned_positionMass_of_sector Z hCov hk hb hs c hSector n a)
  exact profilePositionMass_of_jetSlices (n := n + 2) U hU

private theorem higherSingletonBandTests_of_selectedDisc
    {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {a c K₀ : P188.Pos} {σ : ℝ≥0} (hCorr : P188.Corrected T a c K₀ σ) (hσ : 0 < σ)
    (C : JetFlowConstants) {B M K cPlanar Cp q : ℝ}
    (hPlanar : 0 < cPlanar) (hDegree : 50 * Real.sqrt cPlanar ≤ C.ρ)
    (hMd : 0 ≤ M * d) (hSize : M * d < q)
    (hReserve : 2 * (C.c₁ / cPlanar) * q < 1)
    (hFlow : Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp)
    (hDisc : Packet8SelectedRunningDisc T C)
    {r : ℝ} (hr₀ : 0 < r) (hr : r ≤ Real.pi)
    (hGap : r ≤ momentumTorusDistance (T.native.shell.p 0) (T.native.shell.p 1) / 8) :
    let X := packet8NativeRunYPhysical T
    let Y := X.withoutLocalMass
    ∀ (j : ℕ) (t : Fin 3) (A : Pt → ℂ), RouteBBandProfile r A →
      ∀ n : ℕ, 0 < j → 2 ≤ n →
        RouteBTestedEq Real.pi (jetAdaptedLowRegion T.native j) n
          (routeBSmear₁ A t (X.toPrimitive.sourcePrepared j))
          (routeBSmear₁ A t (Y.toPrimitive.sourcePrepared j)) ∧
        (∀ Z ∈ ({X.toPrimitive.sourcePrepared j,Y.toPrimitive.sourcePrepared j} : Set _),
          Summable (fun z : Pt × (Fin n → JetLeg × Pt) =>
            ‖A z.1 * Z [(z.1,t)] n (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖)) := by
  intro X Y
  let P := X.toPrimitive
  let Q := Y.toPrimitive
  have hwX : X ∈ ({X,Y} : Set _) := Set.mem_insert _ _
  have hwY : Y ∈ ({X,Y} : Set _) := Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
  have hHalf : C.c₁ / cPlanar * (M * d) ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left hSize.le (div_nonneg C.c₁_pos.le hPlanar.le)
    linarith only [h,hReserve]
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
  have hSingleMean (t : Fin 3) (A : Pt → ℂ) (hA : RouteBBandProfile r A) (hMean : (∑' z, A z) ≠ 0)
      (j : ℕ) (hj : 0 < j) (n : ℕ) (hn : 2 ≤ n) :
      RouteBTestedEq Real.pi (jetAdaptedLowRegion T.native j) n
        (routeBSmear₁ A t (P.sourcePrepared j)) (routeBSmear₁ A t (Q.sourcePrepared j)) :=
    hInd κ hκ (min_le_right _ _) hρ hDegree hShell hScale hOrd' t r A hA hMean hGap hNorm
      (fun j Z hZ => hPreparedDisc hκ (min_le_left _ _) Z hZ t j)
      (fun n _ => packet8RouteBProjected_firstSingletonTest_of_selectedDisc T hT hCorr hσ C
        hPlanar hDegree hMd hHalf hFlow hDisc t r Real.pi A hA hGap n) j hj n hn
  let O := PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated
  have hCov (j : ℕ) (Z : _) (hZ : Z ∈ ({P.sourcePrepared j,Q.sourcePrepared j} : Set _)) :
      PhysicalT2SourceCovariant T.native.shell.p Z := by
    obtain ⟨hP,hQ⟩ := packet8RouteBProjected_physicalPreparedCovariant T hT j
    rcases Set.mem_insert_iff.mp hZ with rfl | hZ
    · exact hP
    · obtain rfl := Set.mem_singleton_iff.mp hZ
      exact hQ
  have hOneMass (j : ℕ) (t : Fin 3) (A : Pt → ℂ) (hA : RouteBBandProfile r A)
      (n : ℕ) (Z : _) (hZ : Z ∈ ({P.sourcePrepared j,Q.sourcePrepared j} : Set _)) :
      Summable (fun z : Pt × (Fin n → JetLeg × Pt) =>
        ‖A z.1 * Z [(z.1,t)] n (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖) := by
    have h := hCov j Z hZ
    rcases Set.mem_insert_iff.mp hZ with rfl | hZ
    · exact packet8RouteB_singletonProfile_positionMass_of_discMass h t hκ.le hρ (hS j)
        (hPreparedDisc hκ (min_le_left _ _) X hwX t j) A hA.1 n
    · obtain rfl := Set.mem_singleton_iff.mp hZ
      exact packet8RouteB_singletonProfile_positionMass_of_discMass h t hκ.le hρ (hS j)
        (hPreparedDisc hκ (min_le_left _ _) Y hwY t j) A hA.1 n
  have hSingle (j : ℕ) (hj : 0 < j) (t : Fin 3) (A : Pt → ℂ) (hA : RouteBBandProfile r A)
      (n : ℕ) (hn : 2 ≤ n) :
      RouteBTestedEq Real.pi (jetAdaptedLowRegion T.native j) n
        (routeBSmear₁ A t (P.sourcePrepared j)) (routeBSmear₁ A t (Q.sourcePrepared j)) := by
    refine singletonTest_of_nonzeroMean hr₀ hr _ n _ _ t ?_
      (fun B hB hMean => hSingleMean t B hB hMean j hj n hn) A hA
    intro B hB Z hZ a x
    apply Summable.of_norm
    let f (z : Pt) : Pt × (Fin n → JetLeg × Pt) := (z, fun i => (a i,x i))
    have hf : Function.Injective f := fun z w h => congrArg Prod.fst h
    exact (hOneMass j t B hB n Z hZ).comp_injective hf
  exact fun j t A hA n hj hn => ⟨hSingle j hj t A hA n hn, hOneMass j t A hA n⟩

private theorem higherScalarCancellation_of_countedSectors
    {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {a c K₀ : P188.Pos} {σ : ℝ≥0} (hCorr : P188.Corrected T a c K₀ σ) (hσ : 0 < σ)
    (C : JetFlowConstants) {B M K cPlanar Cp q : ℝ}
    (hPlanar : 0 < cPlanar) (hDegree : 50 * Real.sqrt cPlanar ≤ C.ρ)
    (hMd : 0 ≤ M * d) (hSize : M * d < q)
    (hReserve : 2 * (C.c₁ / cPlanar) * q < 1)
    (hFlow : Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp)
    (hDisc : Packet8SelectedRunningDisc T C)
    {r k b : ℝ} (hr₀ : 0 < r) (hr : r ≤ Real.pi)
    (hGap : r ≤ momentumTorusDistance (T.native.shell.p 0) (T.native.shell.p 1) / 8)
    (hk : 0 ≤ k) (hb' : 8 * Real.sqrt cPlanar ≤ b) :
    let X := packet8NativeRunYPhysical T
    let Y := X.withoutLocalMass
    (∀ j, ∀ W ∈ ({X,Y} : Set _), ∀ l : ℕ, 2 ≤ l → ∀ col : Fin l → Fin 3,
      Summable (correctionSectorRow (W.toPrimitive.sourcePrepared j) col k b
        (infraredScale T.native.shell j))) →
    ∀ (m : ℕ) (A : Fin (m + 1) → CoefficientRgEdge → ℂ),
      (∀ i t, RouteBBandProfile r (fun z => A i (z,t))) → ∀ j : ℕ, 0 < j →
        HasSum (fun e : Fin (m + 1) → CoefficientRgEdge =>
          (X.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0 -
            Y.connectedOutput j (List.ofFn e) 0 Fin.elim0 Fin.elim0) * ∏ i, A i (e i)) 0 := by
  intro X Y hSector
  let P := X.toPrimitive
  let Q := Y.toPrimitive
  have hwX : X ∈ ({X,Y} : Set _) := Set.mem_insert _ _
  have hwY : Y ∈ ({X,Y} : Set _) := Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
  have hbPos : 0 < b := (mul_pos (by norm_num) (Real.sqrt_pos.mpr hPlanar)).trans_le hb'
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hFlowParts := hFlow
  obtain ⟨_, hScale, _, _, hPlane, _, hOrd⟩ := hFlowParts
  have hS (j : ℕ) : 0 < infraredScale T.native.shell j :=
    div_pos T.native.shell.dStar.property (by positivity)
  let κ := C.κ
  have hShell (j : ℕ) : SourceRGShellBounds T.native j κ C.c₁ cPlanar (T.shells j) := hPlane j
  let O := PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated
  have hPair (j : ℕ) : P.paired j = sourceRGPairing T.native T.shells j :=
    (p8YPhysical_state_of_isMatched T hT j).2
  have hOP (j : ℕ) : P.sourcePrepared j [] = (O j).value :=
    (p8YPhysical_preparedOrdinary_and_divisor_of_isMatched T hT j).1
  have hCov (j : ℕ) (Z : _) (hZ : Z ∈ ({P.sourcePrepared j,Q.sourcePrepared j} : Set _)) :
      PhysicalT2SourceCovariant T.native.shell.p Z := by
    obtain ⟨hP,hQ⟩ := packet8RouteBProjected_physicalPreparedCovariant T hT j
    rcases Set.mem_insert_iff.mp hZ with rfl | hZ
    · exact hP
    · obtain rfl := Set.mem_singleton_iff.mp hZ
      exact hQ
  have hSingleton := higherSingletonBandTests_of_selectedDisc T hT hCorr hσ C
    hPlanar hDegree hMd hSize hReserve hFlow hDisc hr₀ hr hGap
  have hPos (j : ℕ) (hj : 0 < j) (Z : _) (hZ : Z ∈ ({P.sourcePrepared j,Q.sourcePrepared j} : Set _))
      (l n : ℕ) (hl : 0 < l) (hn : 2 ≤ n)
      (A : Fin l → Pt → ℂ) (c : Fin l → Fin 3) (hA : ∀ i, RouteBBandProfile r (A i)) :
      Summable (fun z : (Fin l → Pt) × (Fin n → JetLeg × Pt) =>
        ‖(∏ t, A t (z.1 t)) * Z (List.ofFn (fun t => (z.1 t,c t))) n
          (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖) := by
    obtain ⟨l,rfl⟩ : ∃ m, l = m + 1 := ⟨l-1,by omega⟩
    by_cases hzero : l = 0
    · subst l
      exact singletonSmearedPositionMass Z n A c ((hSingleton j (c 0) (A 0) (hA 0) n hj hn).2 Z hZ)
    obtain ⟨v,rfl⟩ : ∃ v, n = v + 2 := ⟨n-2,by omega⟩
    refine higherSmearedPositionMass_of_sector Z (hCov j Z hZ) hk hbPos (hS j) l v A c
      (fun i => (hA i).1) ?_
    rcases Set.mem_insert_iff.mp hZ with rfl | hZ
    · exact hSector j X hwX _ (by omega) c
    · obtain rfl := Set.mem_singleton_iff.mp hZ
      exact hSector j Y hwY _ (by omega) c
  have hRoot (j : ℕ) (Z : _) (hZ : Z ∈ ({P.sourcePrepared j,Q.sourcePrepared j} : Set _))
      (m n : ℕ) (hn : 2 ≤ n) (c : Fin (m + 1) → Fin 3) (a : Fin n → JetLeg) :
      Summable (fun q : (Fin m → Pt) × (OrderedFieldRoot × (Fin n → Pt)) =>
        ‖orderedFieldRoot (sourceRGPairing T.native T.shells j) Z
          (List.ofFn (fun i => (Fin.cons (α := fun _ => Pt) 0 q.1 i,c i))) q.2.1 n a q.2.2‖) := by
    obtain ⟨v,rfl⟩ : ∃ v, n = v + 2 := ⟨n-2,by omega⟩
    rcases Set.mem_insert_iff.mp hZ with rfl | hZ
    · rw [← hPair j]
      exact packet9RouteB_physicalRelativeRoots_of_selectedDisc_and_higherSectors
        T hT hCorr hσ C hPlanar hDegree hMd hSize hReserve hFlow hDisc hk hb' j m X hwX
          (fun {l} hl _ => hSector j X hwX l hl) c v a
    · obtain rfl := Set.mem_singleton_iff.mp hZ
      rw [← (X.withoutLocalMass_ordinaryInputs j).1.trans (hPair j)]
      exact packet9RouteB_physicalRelativeRoots_of_selectedDisc_and_higherSectors
        T hT hCorr hσ C hPlanar hDegree hMd hSize hReserve hFlow hDisc hk hb' j m Y hwY
          (fun {l} hl _ => hSector j Y hwY l hl) c v a
  have hTest := preparedWord_tested_eq_of_singletonTests T.native T.shells hρ hShell hScale X O
    (fun j => ((hOrd j).1).trans_lt ENNReal.ofReal_lt_top)
      (fun j U => congrArg (fun g => orderedField g U) (hPair j)) hOP
      (fun j hj t A hA n hn => (hSingleton j t A hA n hj hn).1) (fun j _ => hCov j)
      hPos (fun j _ => hRoot j)
  intro m A hA j hj
  refine testedVacuumCancellation_of_preparedTests T.native T.shells j (hShell j) (hScale j)
    hρ X (O j) ((hOrd j).1.trans_lt ENNReal.ofReal_lt_top)
      (fun W w b => congrArg (fun g => bulkVacuumBBFRow g W w b) (hPair j))
      (fun k d U => congrArg (fun g => sourceRGVacuumContraction g k d U) (hPair j))
      (hOP j) A hA ?_ (hPos j hj) (hTest j hj)
  intro Z hZ
  rcases Set.mem_insert_iff.mp hZ with rfl | hZ
  · obtain ⟨C₀,h⟩ := physicalVacuumBBFMass_of_selectedDisc_and_higherSectors
      T hT hCorr hσ C hPlanar hDegree hMd hSize hReserve hFlow hDisc hk hb' j m X hwX
        (fun hl _ => hSector j X hwX _ hl)
    rw [hPair j] at h
    exact ⟨C₀,h⟩
  · obtain rfl := Set.mem_singleton_iff.mp hZ
    obtain ⟨C₀,h⟩ := physicalVacuumBBFMass_of_selectedDisc_and_higherSectors
      T hT hCorr hσ C hPlanar hDegree hMd hSize hReserve hFlow hDisc hk hb' j m Y hwY
        (fun hl _ => hSector j Y hwY _ hl)
    rw [(X.withoutLocalMass_ordinaryInputs j).1.trans (hPair j)] at h
    exact ⟨C₀,h⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
