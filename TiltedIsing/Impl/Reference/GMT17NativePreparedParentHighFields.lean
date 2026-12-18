-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartSecondHighDegree
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSecondShell
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLeafSupport
import TiltedIsing.Impl.RG.JetKernelCarry
import Mathlib.Tactic

/-! # Transport of the high-field part of a prepared predecessor -/

public section

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem preparedParent_embed_value_eq_zero_of_four_lt
    (D : KernelChart) (j : ℕ) (c : JetLocalCoefficients) {n : ℕ} (hn : 4 < n)
    (a : Fin n → JetLeg) (x : Fin n → Position) :
    (D.embed j c).value n a x = 0 := by
  have hn₂ : n ≠ 2 := by omega
  unfold KernelChart.embed
  cases D.loc <;>
    simp only [JetKernel.add, JetKernel.finSum, JetKernel.smul,
      JetKernel.localize_value_eq_zero_of_four_lt _ _ _ _ hn,
      fun w k => sineSlope_value_eq_zero_of_ne_two D.p w k hn₂ a x, mul_zero,
      Finset.sum_const_zero, add_zero]

private theorem preparedParent_rem_value_eq_of_four_lt
    (D : KernelChart) (j : ℕ) (K : JetKernel D.p) {n : ℕ} (hn : 4 < n)
    (a : Fin n → JetLeg) (x : Fin n → Position) :
    (D.rem j K).value n a x = K.value n a x := by
  cases hD : D.loc
  · let sampler : JetSamplingKernel := D.sampler
    unfold KernelChart.rem
    rw [hD]
    exact JetKernel.trim_value_of_degree_ne K D.shell j n (by omega) (by omega) a x
  · exact D.sineRem_value_eq_of_four_lt hD j K n hn a x

/-- At any positive-depth restart the kinetic insertion cancels the
copy in the previous carry. The prescribed quartic is inserted once,
after the inherited remainder and residual local terms have been normalized. -/
theorem preparedParentRestart_input_eq (D : KernelChart) {j : ℕ}
    (h : Hist (j + 1)) (B : JetKernel D.p) :
    let c := (h (Fin.last (j + 1))).1
    D.input h (D.next (j := j) h B) =
      (((D.embed (j + 1) ⟨c.1, c.2.1, 0⟩).add (D.rem (j + 1) B)).normalize
        (1 + KernelChart.z h)).add (jetLocalQuartic D.p c.2.2) := by
  intro c
  apply JetKernel.ext_value
  funext n a x
  simp only [KernelChart.input, KernelChart.next, KernelChart.oldLocal, Nat.succ_ne_zero,
    ite_false, JetKernel.add, JetKernel.normalize, JetKernel.smul, c]
  ring

/-- Above four fields an arbitrary positive-depth restart is exactly the
normalized high-field predecessor. This holds for both localizers on their
actual charts and does not require the prescribed quartic to be measured. -/
theorem preparedParentRestart_higherDegree (D : KernelChart) {j : ℕ}
    (h : Hist (j + 1)) (B : JetKernel D.p) :
    chartHigherDegree (D.input h (D.next (j := j) h B)) =
      (chartHigherDegree B).normalize (1 + KernelChart.z h) := by
  apply JetKernel.ext_value
  funext n a x
  by_cases hn : 4 < n
  · have hq : (jetLocalQuartic D.p (h (Fin.last (j + 1))).1.2.2).value n a x = 0 := by
      simp [jetLocalQuartic, JetKernel.onsite, show n ≠ 4 by omega]
    rw [preparedParentRestart_input_eq D h B]
    simp only [chartHigherDegree, ite_eq_left hn, JetKernel.add, JetKernel.normalize, hq,
      preparedParent_embed_value_eq_zero_of_four_lt D _ _ hn a x,
      preparedParent_rem_value_eq_of_four_lt D _ B hn a x, zero_add, add_zero]
  · simp only [chartHigherDegree, ite_eq_right hn, JetKernel.normalize, mul_zero]

private theorem preparedParent_higherDegree_carry_le {p : Fin 2 → ℝ × ℝ}
    (B : JetKernel p) (ζ : ℂ) (hz : ‖ζ - 1‖ ≤ 1 / 96)
    (κ b s : ℝ) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hs : 0 < s) :
    ((chartHigherDegree B).normalize ζ).normAt κ b (s / 2) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * (chartHigherDegree B).normAt κ b s := by
  have hI : (chartHigherDegree B).IsIrrelevant := by
    refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp [JetKernel.IsReduced, chartHigherDegree]
  exact hI.carry_bound ζ hz κ b s hκ hb hs

/-- The high-field carry alone has the strict irrelevant reserve with
the ordinary norm and with the same radius at every restart. -/
theorem preparedParentRestart_higherDegree_carry_le (D : KernelChart) {j : ℕ}
    (h : Hist (j + 1)) (B : JetKernel D.p)
    (κ b s : ℝ) (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hs : 0 < s)
    (hz : ‖KernelChart.z h‖ ≤ 1 / 96) :
    (chartHigherDegree (D.input h (D.next (j := j) h B))).normAt κ b (s / 2) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) * (chartHigherDegree B).normAt κ b s := by
  rw [preparedParentRestart_higherDegree D h B]
  exact preparedParent_higherDegree_carry_le B (1 + KernelChart.z h)
    (by simpa only [add_sub_cancel_left] using hz) κ b s hκ hb hs

private theorem preparedParent_higherDegree_rem_normalize
    (D : KernelChart) (k : ℕ) (B : JetKernel D.p) (ζ : ℂ) :
    chartHigherDegree ((D.rem k B).normalize ζ) = (chartHigherDegree B).normalize ζ := by
  apply JetKernel.ext_value
  funext n a x
  by_cases hn : 4 < n
  · simp only [chartHigherDegree, ite_eq_left hn, JetKernel.normalize,
      preparedParent_rem_value_eq_of_four_lt D k B hn a x]
  · simp only [chartHigherDegree, ite_eq_right hn, JetKernel.normalize, mul_zero]

/-- Following the actual carry addresses preserves the tag and propagates
the high-field norm with the full irrelevant reserve. The input root
may contain quadratic or quartic terms at the same address. -/
theorem preparedParent_rootOut_highCarryGap_of_small (D : KernelChart)
    (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ) (j d : ℕ) (κ b : ℝ)
    (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hz : ∀ k < d, ‖(h (j + k + 1)).2‖ ≤ 1 / 96) :
    ∃ e : (D.rootOut V h j).Ix ↪ (D.rootOut V h (j + d)).Ix, ∀ i,
      (D.rootOut V h (j + d)).initialR (e i) = (D.rootOut V h j).initialR i ∧
      (chartHigherDegree ((D.rootOut V h (j + d)).term (e i))).normAt
        κ b (infraredScale D.shell (j + d + 1)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ))) ^ d *
          (chartHigherDegree ((D.rootOut V h j).term i)).normAt
            κ b (infraredScale D.shell (j + 1)) := by
  induction d with
  | zero =>
    exact ⟨Function.Embedding.refl _, fun _ => ⟨rfl, by simp⟩⟩
  | succ d ih =>
    obtain ⟨e, he⟩ := ih (fun k hk => hz k (hk.trans (Nat.lt_succ_self d)))
    let H : Hist (j + d + 1) := fun i => h i.val
    obtain ⟨f, hf⟩ := D.successorCarry_address H (D.rootOut V h (j + d))
    refine ⟨e.trans f, fun i => ⟨(hf (e i)).2.trans (he i).1, ?_⟩⟩
    let B := (D.rootOut V h (j + d)).term (e i)
    let s := infraredScale D.shell (j + d + 1)
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    have hterm : (D.rootOut V h (j + (d + 1))).term ((e.trans f) i) =
        (D.rem (j + d + 1) B).normalize (1 + KernelChart.z H) := (hf (e i)).1
    have hr : ‖1 + KernelChart.z H - 1‖ ≤ 1 / 96 := by
      rw [add_sub_cancel_left]
      exact hz d (Nat.lt_succ_self d)
    have hv := (congrArg chartHigherDegree hterm).trans
      (preparedParent_higherDegree_rem_normalize D (j + d + 1) B (1 + KernelChart.z H))
    have hs' : infraredScale D.shell (j + (d + 1) + 1) = s / 2 := by
      rw [show j + (d + 1) + 1 = (j + d + 1) + 1 by omega, infraredScale_succ]
    let c := ENNReal.ofReal ((2 : ℝ) ^ (-(15 / 16 : ℝ)))
    calc
      _ = ((chartHigherDegree B).normalize (1 + KernelChart.z H)).normAt κ b (s / 2) :=
        congrArg₂ (fun K : JetKernel D.p => fun s' : ℝ => K.normAt κ b s') hv hs'
      _ ≤ c * (chartHigherDegree B).normAt κ b s :=
        preparedParent_higherDegree_carry_le B _ hr κ b s hκ hb hs
      _ ≤ c * (c ^ d * (chartHigherDegree ((D.rootOut V h j).term i)).normAt
          κ b (infraredScale D.shell (j + 1))) :=
        mul_le_mul_right (he i).2 _
      _ = _ := by rw [← mul_assoc, ← pow_succ']

end TiltedIsing.Impl.Reference.GMT17NativeShell
