-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineSignedSum
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelPreparation
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineRemainderSeries

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchTuple
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksReadoutChart
import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries
import Mathlib.Tactic

/-! # Signed reconstruction at a positive sine shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private theorem sine_normAt_degree_mono {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (κ s b d : ℝ) (hs : 0 ≤ s) (hb : 0 ≤ b) (hbd : b ≤ d) :
    K.normAt κ b s ≤ K.normAt κ d s := by
  unfold JetKernel.normAt
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hbd _) (Real.rpow_nonneg hs _)

/-- Coefficientwise equality at the preceding fixed remainder propagates
through the actual preparation, contraction and readout at this shell. -/
theorem KernelChart.sineRootOut_series_succ_of_finiteMass (D : KernelChart)
    (hD : D.loc = .sine) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (j : ℕ) {κ b c₁ cΓ : ℝ} (hκ : 0 < κ) (hb : 1 ≤ b) :
    let H : Hist (j + 1) := fun i => h i.val
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let R := (D.rootOut V h j).map (D.rem (j + 1))
    let U := D.rootInput H (D.rootFull V h (j + 1))
    let O := D.rootOut V h (j + 1)
    let B := D.step H (D.prescribed V h (j + 1))
    JetKernelTreeShellControl (D.oldUnitPair H) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ →
    ‖KernelChart.z H‖ ≤ 1 / 96 →
    @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
    (∀ n a x, HasSum (fun i => (R.term i).value n a x)
      ((D.rem (j + 1) (D.step (j := j) (fun i => h i.val) (D.prescribed V h j))).value n a x)) →
    (∑' i, (U.term i).normAt κ (b / 2) s) < ⊤ →
    (∑' i, (O.term i).normAt κ b t) < ⊤ →
    (∑' i, (D.rem (j + 2) (O.term i)).normAt κ b t) < ⊤ →
    (∀ n a x, HasSum (fun i => (O.term i).value n a x) (B.value n a x)) ∧
    (∀ n a x, HasSum (fun i => (D.rem (j + 2) (O.term i)).value n a x)
      ((D.rem (j + 2) B).value n a x)) ∧
    HasSum (fun i => jetFlowLocalEncode ((O.term i).localReadout t))
      (jetFlowLocalEncode (B.localReadout t)) := by
  intro H s t R U O B P hz hv hprev hU hO hR
  let z := KernelChart.z H
  let ζ : ℂ := 1 + z
  have hζ : ζ ≠ 0 := by
    intro he
    have hh : ζ - 1 = z := add_sub_cancel_left 1 z
    rw [he] at hh
    change ‖z‖ ≤ 1 / 96 at hz
    rw [← hh] at hz
    norm_num at hz
  have hζ₂ : ‖ζ‖ ≤ 2 := by
    have hh := norm_add_le (1 : ℂ) z
    rw [norm_one] at hh
    dsimp only [ζ]
    linarith
  have hcontrol : JetKernelTreeShellControl (D.pair H) κ s (2 * c₁) (2 * cΓ) := by
    have S := rescalePairing_shellControl P ζ 2 (by norm_num) hζ₂
    rw [D.rescale_oldUnitPair H hζ] at S
    have hk : κ ≤ κ * Real.sqrt (Real.sqrt 2) :=
      le_mul_of_one_le_right hκ.le (Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by norm_num)))
    exact S.lowerRate hκ.le hk
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hHalf : 0 < b / 2 := by positivity
  have hOsmall : (∑' i, (O.term i).normAt κ (b / 2) t) < ⊤ :=
    (ENNReal.tsum_le_tsum (fun i => sine_normAt_degree_mono _ _ _ _ _ ht.le hHalf.le (by linarith))).trans_lt hO
  have hpres : JetKernel.tsum (D.rootFull V h (j + 1)).term = D.prescribed V h (j + 1) := by
    have hRsum := R.insert_tsum_of_summable (D.oldLocal H) (fun n a x => (hprev n a x).summable)
    have hval : JetKernel.tsum R.term =
        D.rem (j + 1) (D.step (j := j) (fun i => h i.val) (D.prescribed V h j)) := by
      apply JetKernel.ext_value
      funext n a x
      exact (hprev n a x).tsum_eq
    exact hRsum.trans (congrArg (JetKernel.add (D.oldLocal H)) hval)
  have hfull n a x : Summable (fun i => ((D.rootFull V h (j + 1)).term i).value n a x) := by
    change Summable (fun i : Unit ⊕ R.Ix => ((R.insert (D.oldLocal H)).term i).value n a x)
    have he : (fun i : Unit ⊕ R.Ix => ((R.insert (D.oldLocal H)).term i).value n a x) =
        Sum.elim (fun _ : Unit => (D.oldLocal H).value n a x) (fun i => (R.term i).value n a x) := by
      funext i
      cases i <;> rfl
    rw [he]
    exact Summable.sum _ (hasSum_fintype _).summable (hprev n a x).summable
  have hsum : JetKernel.tsum O.term = B := by
    have hh := (U.contract_tsum_of_finiteMass (D.pair H) hcontrol hHalf ht hU hOsmall)
    rw [show JetKernel.tsum U.term = D.input H (D.prescribed V h (j + 1)) from
      (D.rootInput_tsum_of_summable H _ hfull).trans (congrArg (D.input H) hpres)] at hh
    exact hh
  have hrem : JetKernel.tsum (fun i => D.rem (j + 2) (O.term i)) = D.rem (j + 2) B :=
    (D.sineRem_tsum_of_sum_normAt_lt_top hD O.term _ κ b hκ hb hv hO).trans
      (congrArg (D.rem (j + 2)) hsum)
  refine ⟨?_, ?_, ?_⟩
  · intro n a x
    rw [← hsum]
    exact (jetKernelTree_coefficient_summable_all O.term κ b t hb' ht hO n a x).hasSum
  · intro n a x
    rw [← hrem]
    exact (jetKernelTree_coefficient_summable_all (fun i => D.rem (j + 2) (O.term i))
      κ b t hb' ht hR n a x).hasSum
  · let Q : JetKernelTreeNormParameters := ⟨κ, b, t, hb', ht⟩
    let u (i : O.Ix) : JetKernelTreeFullSpace D.p Q :=
      ⟨O.term i, (ENNReal.le_tsum i).trans_lt hO⟩
    have hu : Summable (fun i => ‖u i‖) := ENNReal.summable_toReal hO.ne
    obtain ⟨_, F, _, hF, _⟩ := jetPropagatorMark_readout_clm (p := D.p) Q hκ hb
    rw [← hsum]
    simpa only [hF, jetKernelTreeFullSpace_tsum_val Q u hu] using F.hasSum hu.of_norm.hasSum

end TiltedIsing.Impl.RG.Packet3
