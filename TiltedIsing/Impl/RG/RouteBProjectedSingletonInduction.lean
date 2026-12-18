-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedSingletonTrimTest
public import TiltedIsing.Impl.RG.RouteBProjectedSingletonOutgoingTest
public import TiltedIsing.Impl.RG.RouteBProjectedProfilePositionMass
import TiltedIsing.Impl.RG.RouteBProjectedPreparedExterior
import TiltedIsing.Impl.RG.RouteBProjectedPredecessors
import TiltedIsing.Impl.RG.RouteBProjectedSingletonSuccessorMass
import TiltedIsing.Impl.RG.RouteBProjectedSingletonHigherStep
import TiltedIsing.Impl.RG.DensitySelectedUnitDiscStep
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYOrderedExterior
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDatumMajorant

/-! # The prepared singleton test along the physical recursion -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3
open scoped ENNReal

/-- Starting from the first positive shell, the physical singleton test
propagates on the selected pair of runs under their absolute discs. The
same nonzero profile mean is used at every degree-two preparation. -/
theorem packet8RouteBProjected_singletonPrepared_tested_eq_of_discMass
    {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched) :
    ∃ cap > (0 : ℝ), ∀ κ, 0 < κ → κ ≤ cap →
      ∀ {ρ c₁ cΓ : ℝ}, 0 < ρ → 50 * Real.sqrt cΓ ≤ ρ →
      (∀ j, SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j)) →
      (∀ j, infraredScale T.native.shell j ≤ 1) →
      (∀ j,
        let K := PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated j
        let s := infraredScale T.native.shell j
        K.FiniteAt κ ρ s ∧ c₁ / cΓ * (K.normAt κ ρ s).toReal ≤ 1 / 2) →
      ∀ (c : Fin 3) (r : ℝ) (A : Pt → ℂ), RouteBBandProfile r A →
      (∑' z, A z) ≠ 0 → r ≤ momentumTorusDistance (T.native.shell.p 0) (T.native.shell.p 1) / 8 →
      let X := packet8NativeRunYPhysical T
      let Y := X.withoutLocalMass
      let P := X.toPrimitive
      let Q := Y.toPrimitive
      (∀ j, let ζ := 1 + KernelChart.z (P.state (j + 1)).1; ζ ≠ 0 ∧ ‖ζ⁻¹‖ ≤ 17 / 16) →
      (∀ j, ∀ W ∈ ({X,Y} : Set _), Summable (fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ (infraredScale T.native.shell j) 0 z *
          ‖W.toPrimitive.sourcePrepared j [(0,c)] z.1 z.2.1 z.2.2‖)) →
      (∀ n, 2 ≤ n → RouteBTestedEq Real.pi (jetAdaptedLowRegion T.native 1) n
        (routeBSmear₁ A c (P.sourcePrepared 1)) (routeBSmear₁ A c (Q.sourcePrepared 1))) →
      ∀ j, 0 < j → ∀ n, 2 ≤ n → RouteBTestedEq Real.pi (jetAdaptedLowRegion T.native j) n
        (routeBSmear₁ A c (P.sourcePrepared j)) (routeBSmear₁ A c (Q.sourcePrepared j)) := by
  obtain ⟨cap,hCap,hTrim⟩ := packet8RouteBProjected_singletonPrepared_two_of_outgoingTest T.outer
  refine ⟨cap,hCap,?_⟩
  intro κ hκ hκCap ρ c₁ cΓ hρ hDegree hShell hScale hOrd c r A hA hMean hGap X Y P Q hNorm hDisc
    hBase j hj
  have hx : X ∈ ({X,Y} : Set _) := Set.mem_insert _ _
  have hy : Y ∈ ({X,Y} : Set _) := Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
  have hSpos (j : ℕ) : 0 < infraredScale T.native.shell j :=
    div_pos T.native.shell.dStar.property (by positivity)
  have hOrigin (i : ℕ) (W : _) (hW : W ∈ ({X,Y} : Set _)) (a : Fin 2 → JetLeg) :
      Summable (fun x => ‖W.toPrimitive.sourcePrepared i [(0,c)] 2 a x‖) := by
    let s := infraredScale T.native.shell i
    let U := W.toPrimitive.sourcePrepared i [(0,c)]
    let pack (x : Fin 2 → Pt) : Fin 2 → JetLeg × Pt := fun l => (a l, x l)
    have hp : Function.Injective pack := fun _ _ h => funext fun l => congrArg Prod.snd (congrFun h l)
    have h := sourceRGRawFixedDegree_anchoredMass_of_discMass hρ (hSpos i) (hScale i) U (hDisc i W hW) 2
    apply (summable_mul_left_iff (inv_ne_zero (pow_ne_zero 2 (hSpos i).ne'))).mp
    refine (h.comp_injective hp).of_nonneg_of_le (fun _ => by positivity) fun x => ?_
    change (s ^ 2)⁻¹ * ‖U 2 a x‖ ≤ sourceAnchoredAreaWeight κ s 0 x * ‖U 2 a x‖
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold sourceAnchoredAreaWeight jetPositionWeight
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg hκ.le (Real.sqrt_nonneg _)))
  induction j, hj using Nat.le_induction with
  | base => exact hBase
  | succ j hj ih =>
    intro n hn
    let K := PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated j
    let ζ := 1 + KernelChart.z (P.state (j + 1)).1
    have hPairing : P.paired j = sourceRGPairing T.native T.shells j :=
      (p8YPhysical_state_of_isMatched T hT j).2
    have hPairingQ : Q.paired j = sourceRGPairing T.native T.shells j :=
      (X.withoutLocalMass_ordinaryInputs j).1.trans hPairing
    have hOP : P.sourcePrepared j [] = K.value :=
      (p8YPhysical_preparedOrdinary_and_divisor_of_isMatched T hT j).1
    have hOQ : Q.sourcePrepared j [] = K.value :=
      (X.withoutLocalMass_ordinaryInputs j).2.trans hOP
    obtain ⟨hCovP,hCovQ⟩ := packet8RouteBProjected_physicalPreparedCovariant T hT j
    obtain ⟨_, ⟨G⟩⟩ := (hShell j).1
    have hGP : JetKernelTreeShellControl (P.paired j) κ (infraredScale T.native.shell j) c₁ cΓ :=
      hPairing.symm ▸ G
    have hGQ : JetKernelTreeShellControl (Q.paired j) κ (infraredScale T.native.shell j) c₁ cΓ :=
      hPairingQ.symm ▸ G
    obtain ⟨hRootP,hPosP,hBilP⟩ := P.orderedSingleton_successorMass_of_discMass j c hGP (hScale j)
      hρ hDegree ζ (hNorm j).1 (hNorm j).2 K (hOrd j).1 hOP (hOrd j).2 (hDisc j X hx)
    obtain ⟨hRootQ,hPosQ,hBilQ⟩ := Q.orderedSingleton_successorMass_of_discMass j c hGQ (hScale j)
      hρ hDegree ζ (hNorm j).1 (hNorm j).2 K (hOrd j).1 hOQ (hOrd j).2 (hDisc j Y hy)
    let S := jetAdaptedLowRegion T.native (j + 1)
    have hOut (m : ℕ) (hm : 2 ≤ m) : RouteBTestedEq Real.pi S m
        (routeBSmear₁ A c (orderedField (P.paired j) (P.sourcePrepared j)))
        (routeBSmear₁ A c (orderedField (Q.paired j) (Q.sourcePrepared j))) := by
      rw [hPairing,hPairingQ]
      refine packet8RouteB_orderedSingleton_outgoing_tested_eq T.native T.shells j (hShell j)
        (hScale j) hρ (P.sourcePrepared j) (Q.sourcePrepared j) K (hOrd j).1 hOP hOQ hCovP hCovQ
        A hA.1 c m hm ?_ ih ?_
      · intro Z hZ k hk
        rcases Set.mem_insert_iff.mp hZ with rfl | h
        · exact packet8RouteB_singletonProfile_positionMass_of_discMass hCovP c hκ.le hρ
            (hSpos j) (hDisc j X hx) A hA.1 k
        · obtain rfl := Set.mem_singleton_iff.mp h
          exact packet8RouteB_singletonProfile_positionMass_of_discMass hCovQ c hκ.le hρ
            (hSpos j) (hDisc j Y hy) A hA.1 k
      · intro Z hZ a
        rcases Set.mem_insert_iff.mp hZ with rfl | h
        · rw [← hPairing]
          exact (hRootP m a).prod_symm.congr (fun _ => rfl)
        · obtain rfl := Set.mem_singleton_iff.mp h
          rw [← hPairingQ]
          exact (hRootQ m a).prod_symm.congr (fun _ => rfl)
    by_cases he : n = 2
    · subst n
      refine hTrim κ hκ hκCap X j c r A hA hMean hGap ?_ (hOut 2 le_rfl)
      intro Z hZ
      obtain ⟨hEP,hEQ⟩ := packet8RouteBProjected_preparedExterior_of_isMatched T hT j
      obtain ⟨hEP',hEQ'⟩ := packet8RouteBProjected_preparedExterior_of_isMatched T hT (j + 1)
      obtain ⟨hCP',hCQ'⟩ := packet8RouteBProjected_physicalPreparedCovariant T hT (j + 1)
      have hPre (W : _) (hW : W ∈ ({X,Y} : Set _))
          (hCW : PhysicalT2SourceCovariant T.native.shell.p (W.toPrimitive.sourcePrepared (j + 1)))
          (a : Fin 2 → JetLeg) :
          Summable (fun x => ‖routeBSmear₁ A c (W.toPrimitive.sourcePrepared (j + 1)) 2 a x‖) := by
        let pack (z : (Fin 2 → Pt) × Pt) := (z.2, fun l => (a l, z.1 l))
        have hp : Function.Injective pack := by
          intro u v h
          exact Prod.ext (funext fun l => congrArg Prod.snd (congrFun (congrArg Prod.snd h) l))
            (congrArg Prod.fst h)
        have h := (packet8RouteB_singletonProfile_positionMass_of_discMass hCW c hκ.le hρ (hSpos (j + 1))
          (hDisc (j + 1) W hW) A hA.1 2).comp_injective hp
        have hS := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp h
        exact hS.2.of_nonneg_of_le (fun _ => norm_nonneg _) fun x => norm_tsum_le_tsum_norm (hS.1 x)
      have hNormOne (W : Raw) : sourceRGRawNormalize 1 W = W := by
        funext n a x
        simp [sourceRGRawNormalize]
      rcases Set.mem_insert_iff.mp hZ with rfl | h
      · refine ⟨hCovP.orderedField (P.paired j), hCP', ?_, fun z => hEP' [(z,c)],
          hBilP, hPosP 2, hOrigin (j + 1) X hx, hPre X hx hCP'⟩
        simpa only [hNormOne] using
          orderedField_normalize_exteriorField_of_incoming (P.paired j) (P.sourcePrepared j) hEP [(0,c)] 1
      · obtain rfl := Set.mem_singleton_iff.mp h
        refine ⟨hCovQ.orderedField (Q.paired j), hCQ', ?_, fun z => hEQ' [(z,c)],
          hBilQ, hPosQ 2, hOrigin (j + 1) Y hy, hPre Y hy hCQ'⟩
        simpa only [hNormOne] using
          orderedField_normalize_exteriorField_of_incoming (Q.paired j) (Q.sourcePrepared j) hEQ [(0,c)] 1
    · apply packet8RouteBProjected_singletonPrepared_succ_of_orderedFieldTest_of_ne_two X j A c _ _ n he
      have h := hOut n hn
      have heq : Q.paired j = P.paired j := hPairingQ.trans hPairing.symm
      rw [heq] at h
      exact h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
