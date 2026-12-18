-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYRunningDiscSuccessor
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYInitialDiscWeight
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYColorPrefix
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridOddDegree
import Mathlib.Tactic

/-! # The colour invariant on the corrected physical seed -/

public section

namespace TiltedIsing.Impl.RG

open Packet3 Weak51 Weak51.FiniteWindow.TwoRun
open scoped NNReal

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}

/-- The running word bound controls the origin disc mass of a field with
the same positive-degree rows and the exterior charge support. -/
theorem p8YDiscMass_of_runningWordMass
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    {m : ℕ} (hm : 0 < m) (e : Fin m → CoefficientRgEdge) (U : Raw)
    (hExt : SourceRGRawExteriorField U)
    (hRead : ∀ n, 2 ≤ n → ∀ a x, U n a x = T.signedLatticeReadout j n a x e)
    (hWord : Summable (T.runningSourceWordRow j κ ρ e)) :
    Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale T.native.shell j) 0 z * ‖U z.1 z.2.1 z.2.2‖ := by
  classical
  let s := infraredScale T.native.shell j
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  let L : Set HmsosSampledSourceCoefficient := {z | 2 ≤ z.1}
  let f (z : HmsosSampledSourceCoefficient) := hmsosSampledSourceDiscWeight κ ρ s 0 z *
    ‖U z.1 z.2.1 z.2.2‖
  let reindex : SourceRGFixedMarkWord ≃ L :=
    { toFun := fun z => ⟨⟨z.1.val, fun i => (z.2 i).1, fun i => (z.2 i).2⟩, z.1.property⟩
      invFun := fun z => ⟨⟨z.val.1, z.property⟩, fun i => (z.val.2.1 i, z.val.2.2 i)⟩
      left_inv := by intro z; cases z; rfl
      right_inv := by intro z; cases z; rfl }
  obtain ⟨C, hC, hWeight⟩ := hmsosSampledSourceDiscWeight_le_nativeWordWeight hm e hκ hρ.le hs
  have hHigh : Summable (L.indicator f) := by
    apply summable_subtype_iff_indicator.mp
    apply reindex.summable_iff.mp
    refine (hWord.mul_left C).of_nonneg_of_le (fun z => by
      change 0 ≤ f (reindex z).val
      dsimp only [f, hmsosSampledSourceDiscWeight, sourceAnchoredAreaWeight, jetPositionWeight]
      positivity) fun z => ?_
    change f (reindex z).val ≤ C * T.runningSourceWordRow j κ ρ e z
    unfold f
    change hmsosSampledSourceDiscWeight κ ρ s 0
      ⟨z.1.val, fun i => (z.2 i).1, fun i => (z.2 i).2⟩ *
      ‖U z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)‖ ≤ _
    rw [hRead z.1.val z.1.property]
    calc
      _ ≤ (C * sourceRGFixedMarkWordWeight κ ρ s e z) *
          ‖T.signedLatticeReadout j z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2) e‖ :=
        mul_le_mul_of_nonneg_right (hWeight z) (norm_nonneg _)
      _ = _ := mul_assoc _ _ _
  have hLow : Summable (Lᶜ.indicator f) := by
    let z₀ : HmsosSampledSourceCoefficient := ⟨0, Fin.elim0, Fin.elim0⟩
    apply summable_of_ne_finset_zero (s := {z₀})
    intro z hz
    by_cases hz' : 2 ≤ z.1
    · exact Set.indicator_of_notMem (show z ∉ Lᶜ from not_not_intro hz') _
    rw [Set.indicator_of_mem (show z ∈ Lᶜ from hz')]
    have hz0 : z.1 ≠ 0 := by
      rintro h
      apply hz
      rw [Finset.mem_singleton]
      rcases z with ⟨n, a, x⟩
      change n = 0 at h
      subst n
      exact congrArg (Sigma.mk 0) (Subsingleton.elim _ _)
    have hz1 : z.1 = 1 := by omega
    have hOdd : ¬ Even z.1 := by rw [hz1]; decide
    simp only [f, hExt.eq_zero_of_odd hOdd z.2.1 z.2.2, norm_zero, mul_zero]
  exact (hHigh.add hLow).congr (congrFun (Set.indicator_self_add_compl L f))

/-- The corrected endpoint initializes both absolute disc masses
and the colour pairing of the physical induction. -/
theorem p8YColorInductionInvariantAt_zero_of_P188_and_runningWordMass
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    {a c K : P188.Pos} {r : NNReal} (hP188 : P188.Corrected T a c K r) (hr : 0 < r)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) :
    let B := (packet8NativeRunYPhysical T).toPrimitive
    let D := physicalKernelChart (movingNativeChart T.outer) false
    let P := D.input (B.state 0).1 (B.state 0).2
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated 0
    (sourceRGActionSetoid T.native 0).r P U →
    (∀ E n α x, AnalyticAt ℂ (fun A => T.runningSourceInput 0 E A n α x) 0) →
    (∀ E : Finset CoefficientRgEdge, AnalyticAt ℂ (T.shellSource (E := E) 0) 0) →
    (∀ {m : ℕ}, 0 < m → ∀ e : Fin m → CoefficientRgEdge, Summable (T.runningSourceWordRow 0 κ ρ e)) →
    P8YColorInductionInvariantAt T 0 κ ρ := by
  classical
  intro B D P U hAction hA hShell hWord
  have hExt := p8YIncoming_exteriorFields_of_isMatched_and_analytic T hT 0 hA
  have hMass {m : ℕ} (hm : 0 < m) (e : Fin m → CoefficientRgEdge) :=
    And.intro (p8YDiscMass_of_runningWordMass T 0 hκ hρ hm e (B.sourcePrepared 0 (List.ofFn e))
      (hExt (List.ofFn e)).1 (fun n hn a x =>
        packet8NativeRunYPhysical_initial_readout_eq_native_of_P188 T hT hP188 hr hm e
          (by omega : 0 < n) a x) (hWord hm e))
      (p8YDiscMass_of_runningWordMass T 0 hκ hρ hm e (fun n a x => T.signedLatticeReadout 0 n a x e)
        (T.signedLatticeReadout_exteriorField_of_analytic 0 hA e) (fun _ _ _ _ => rfl) (hWord hm e))
  have hColor : P8YColorAdaptedPairingAt T 0 := by
    intro m hm e n hn he mask φ hφ
    apply Finset.sum_congr rfl
    intro a _
    apply tsum_congr
    intro x
    exact congrArg (fun u : ℂ => u * ∏ k, φ.jetValue k (a k) (x k))
      (packet8YPhysical_initial_markedChild_eq_runningVacuumChild_of_P188
        T hT hP188 hr hm e (by omega : 0 < n) a x (fun a => mask (fun i => (a i).1)))
  refine ⟨p8YPrefix_of_colorPairing_and_discMass T hT 0 hκ hρ hColor hAction hA hShell ?_,
    @hMass, hColor⟩
  intro m hm _ e
  exact ⟨(hMass hm e).1, (hMass hm e).2, (hExt (List.ofFn e)).1,
    T.signedLatticeReadout_exteriorField_of_analytic 0 hA e⟩

end TiltedIsing.Impl.RG
