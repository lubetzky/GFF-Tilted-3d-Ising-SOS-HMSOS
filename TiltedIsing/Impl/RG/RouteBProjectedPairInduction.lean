-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedPairOutgoingTest
public import TiltedIsing.Impl.RG.RouteBProjectedProfilePositionMass
public import TiltedIsing.Impl.RG.SelectedCausalFlowCaps
import TiltedIsing.Impl.RG.DensitySelectedUnitDiscStep
import TiltedIsing.Impl.RG.RouteBProjectedPairPreparedStep
import TiltedIsing.Impl.RG.RouteBProjectedPredecessors

/-! # The prepared pair test along the selected physical recursion -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3
open scoped ENNReal

/-- Propagate the prepared pair equality from the first shell given the
singleton tests and the counted predecessor masses on the same two runs. -/
theorem packet8RouteBProjected_pairPrepared_tested_eq_of_singletonTests
    {F : Family} {β x y d : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {κ ρ c₁ cΓ k b : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hk : 0 ≤ k) (hb' : 0 < b)
    (hShell : ∀ j, SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j))
    (hScale : ∀ j, infraredScale T.native.shell j ≤ 1)
    (hOrd : ∀ j, (PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    (A B : Pt → ℂ) (hA : Summable (fun z => ‖A z‖)) (hB : Summable (fun z => ‖B z‖))
    (c : Fin 2 → Fin 3) :
    let X := packet8NativeRunYPhysical T
    let Y := X.withoutLocalMass
    let P := X.toPrimitive
    let Q := Y.toPrimitive
    (∀ j, ∀ W ∈ ({X,Y} : Set _),
      ∀ t : Fin 3, Summable (fun z : HmsosSampledSourceCoefficient =>
        hmsosSampledSourceDiscWeight κ ρ (infraredScale T.native.shell j) 0 z *
          ‖W.toPrimitive.sourcePrepared j [(0,t)] z.1 z.2.1 z.2.2‖)) →
    (∀ j, ∀ W ∈ ({X,Y} : Set _),
      ∃ L : ENNReal, L < ⊤ ∧ Env (fun u (r : Item5RelativeSourceSlot 1) =>
        let v := r.atAnchor u
        let s := infraredScale T.native.shell j
        r.weight k b s s u * ‖W.toPrimitive.sourcePrepared j v.word v.degree v.legs v.positions‖ₑ) L) →
    (∀ j, ∀ W ∈ ({X,Y} : Set _), ∀ n : ℕ, ∀ a : Fin (n + 2) → JetLeg,
      Summable (fun q : Pt × (OrderedFieldRoot × (Fin (n + 2) → Pt)) =>
        ‖orderedFieldRoot (W.toPrimitive.paired j) (W.toPrimitive.sourcePrepared j)
          [(0,c 0),(q.1,c 1)] q.2.1 (n + 2) a q.2.2‖)) →
    (∀ j, 0 < j → ∀ ε : Fin 2, ∀ n, 2 ≤ n →
      RouteBTestedEq Real.pi (jetAdaptedLowRegion T.native j) n
        (routeBSmear₁ (![A,B] ε) (c ε) (P.sourcePrepared j))
        (routeBSmear₁ (![A,B] ε) (c ε) (Q.sourcePrepared j))) →
    ∀ j, 0 < j → ∀ n, 2 ≤ n →
      RouteBTestedEq Real.pi (jetAdaptedLowRegion T.native j) n
        (routeBSmear₂ A B c (P.sourcePrepared j)) (routeBSmear₂ A B c (Q.sourcePrepared j)) := by
  classical
  intro X Y P Q hDisc hEnv hRoot hOne j hj
  have hx : X ∈ ({X,Y} : Set _) := Set.mem_insert _ _
  have hy : Y ∈ ({X,Y} : Set _) := Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
  have hSpos (j : ℕ) : 0 < infraredScale T.native.shell j :=
    div_pos T.native.shell.dStar.property (by positivity)
  induction j, hj using Nat.le_induction with
  | base =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    obtain ⟨L,hL,hE⟩ := hEnv 1 X hx
    exact packet8RouteBProjected_firstPairTest_of_preparedEnvelope T hT hk hb' (hSpos 1) hL
      c A B hA hB Real.pi (jetAdaptedLowRegion T.native 1) m hE
  | succ j hj ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    let K := PhysicalT2BulkHistory.input (movingNativeChart T.outer) T.compensated j
    have hPairing : P.paired j = sourceRGPairing T.native T.shells j :=
      (p8YPhysical_state_of_isMatched T hT j).2
    have hPairingQ : Q.paired j = sourceRGPairing T.native T.shells j :=
      (X.withoutLocalMass_ordinaryInputs j).1.trans hPairing
    have hOP : P.sourcePrepared j [] = K.value :=
      (p8YPhysical_preparedOrdinary_and_divisor_of_isMatched T hT j).1
    have hOQ : Q.sourcePrepared j [] = K.value :=
      (X.withoutLocalMass_ordinaryInputs j).2.trans hOP
    obtain ⟨hCovP,hCovQ⟩ := packet8RouteBProjected_physicalPreparedCovariant T hT j
    have hMassU := hRoot j X hx m
    have hMassV := hRoot j Y hy m
    change ∀ a : Fin (m + 2) → JetLeg, Summable (fun q : Pt × (OrderedFieldRoot × (Fin (m+2) → Pt)) =>
      ‖orderedFieldRoot (P.paired j) (P.sourcePrepared j) [(0,c 0),(q.1,c 1)] q.2.1 (m + 2) a q.2.2‖)
      at hMassU
    change ∀ a : Fin (m + 2) → JetLeg, Summable (fun q : Pt × (OrderedFieldRoot × (Fin (m+2) → Pt)) =>
      ‖orderedFieldRoot (Q.paired j) (Q.sourcePrepared j) [(0,c 0),(q.1,c 1)] q.2.1 (m + 2) a q.2.2‖)
      at hMassV
    rw [hPairing] at hMassU
    rw [hPairingQ] at hMassV
    apply packet8RouteBProjected_pairPrepared_succ_of_orderedFieldTest X j A B c
    change RouteBTestedEq Real.pi (jetAdaptedLowRegion T.native (j + 1)) (m + 2)
      (routeBSmear₂ A B c (orderedField (P.paired j) (P.sourcePrepared j)))
      (routeBSmear₂ A B c (orderedField (P.paired j) (Q.sourcePrepared j)))
    rw [hPairing]
    refine packet8RouteB_orderedPair_outgoing_tested_eq T.native T.shells j (hShell j)
      (hScale j) hρ (P.sourcePrepared j) (Q.sourcePrepared j) K (hOrd j) hOP hOQ hCovP hCovQ
      A B hA hB c (m + 2) (by omega) ?_ ?_ ?_ ih ?_
    · intro W hW q hq
      have hProfile (Z : Item5PrescribedExpansion (physicalKernelChart (movingNativeChart T.outer) false))
          (hZ : Z ∈ ({X,Y} : Set _))
          (hCov : PhysicalT2SourceCovariant T.native.shell.p (Z.toPrimitive.sourcePrepared j)) :
          let S := Z.toPrimitive.sourcePrepared j
          (Summable (fun z : Pt × (Fin q → JetLeg × Pt) =>
            ‖A z.1 * S [(z.1,c 0)] q (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖)) ∧
          (Summable (fun z : Pt × (Fin q → JetLeg × Pt) =>
            ‖B z.1 * S [(z.1,c 1)] q (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖)) ∧
          (Summable (fun z : (Pt × Pt) × (Fin q → JetLeg × Pt) =>
            ‖(A z.1.1 * B z.1.2) * S [(z.1.1,c 0),(z.1.2,c 1)] q
              (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖)) := by
        obtain ⟨L,hL,hE⟩ := hEnv j Z hZ
        obtain ⟨l,rfl⟩ : ∃ l, q = l + 2 := ⟨q - 2, by omega⟩
        exact ⟨packet8RouteB_singletonProfile_positionMass_of_discMass hCov (c 0)
            hκ hρ (hSpos j) (hDisc j Z hZ (c 0)) A hA (l + 2),
          packet8RouteB_singletonProfile_positionMass_of_discMass hCov (c 1)
            hκ hρ (hSpos j) (hDisc j Z hZ (c 1)) B hB (l + 2),
          packet8RouteB_pairProfile_positionMass_of_preparedEnvelope hCov c hk hb'
            (hSpos j) hL hE A B hA hB l⟩
      rcases Set.mem_insert_iff.mp hW with rfl | h
      · exact hProfile X hx hCovP
      · obtain rfl := Set.mem_singleton_iff.mp h
        exact hProfile Y hy hCovQ
    · exact hOne j hj 0
    · exact hOne j hj 1
    · intro W hW
      rcases Set.mem_insert_iff.mp hW with rfl | h
      · exact hMassU
      · obtain rfl := Set.mem_singleton_iff.mp h
        exact hMassV

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
