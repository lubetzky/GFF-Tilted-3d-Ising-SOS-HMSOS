-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSelfPretrim

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchActivity
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksNormalSelf
import Mathlib.Tactic

/-! # Canonical marked unary sum in the joined spatial weight -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- The complete unary address sum retains the single ordinary child
activity, one marked activity, and the compulsory pair gain. The
reserve is the branching reserve at the enlarged squared Gram bound. -/
theorem wickMarkedSelf_pretrim_sum_of_shell [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ)
    {p : Fin 2 → ℝ × ℝ} {g dg : JetKernelOneStepPairingData p} {κ b c₁ cΓ R η : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b)
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D k) c₁ cΓ)
    (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D k) (η * c₁) (η * cΓ))
    (hS : S.HasDisplacementBound R) (hT : T.HasDisplacementBound R) (hR : 0 < R) (hη : 0 < η)
    (K : JetKernel p) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ (1 / 96 : ℝ))
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1)
    (hK : wickJoinedNormAt K κ b (infraredScale D k) < ⊤) :
    let s := infraredScale D k
    (∑' z : JetKernelOneStepCanonicalSelfIndex, ∑ i : WickMarkedRootIndex z.datum.family,
      (wickJoinedReweight (wickMarkedRoot g dg s ζ z.datum.family z.datum.mask (fun _ => K) i)
        κ s).pretrimNorm κ b s) ≤
      ENNReal.ofReal (250 * η * (4 * jetKernelOneStepSelfConstant *
        (Real.sqrt ((5 / 4) * cΓ) / b) ^ 2)) * wickJoinedNormAt K κ b s := by
  intro s
  let a := 1 / Real.sqrt (2 * ‖ζ‖)
  let τ := Real.sqrt ((5 / 4) * cΓ) / b
  let lam := 2 * (c₁ / cΓ)
  let U (f : ℕ) := sineBranchDegreeWeight b s (f + 2) *
    ∑ l : Fin (f + 2) → JetLeg, wickChildLabelBudget K κ s l
  have hbweight (f : ℕ) : 0 ≤ sineBranchDegreeWeight b s (f + 2) := by
    unfold sineBranchDegreeWeight
    positivity [S.scale_pos]
  have hU f : 0 ≤ U f := mul_nonneg (hbweight f)
    (Finset.sum_nonneg (fun l _ => wickChildLabelBudget_nonneg K κ s l))
  have hUeq : (∑' f, ENNReal.ofReal (U f)) = wickJoinedNormAt K κ b s :=
    (wickSineLabelActivity_eq_degreeWeights_of_nonneg b s (fun _ => wickChildLabelBudget K κ s)
      hb S.scale_pos (fun _ => wickChildLabelBudget_nonneg K κ s)).symm.trans
      (wickSineLabelActivity_child_eq_joinedNormAt_of_finite K κ b s hb S.scale_pos hK)
  have hUs : Summable U := by
    have hp := ENNReal.summable_toReal (f := fun f => ENNReal.ofReal (U f)) (by rw [hUeq]; exact hK.ne)
    convert hp using 1
    funext f
    exact (ENNReal.toReal_ofReal (hU f)).symm
  let E (f : ℕ) := Finset.range (f + 1)
  let B (f : ℕ) (c : {c // c ∈ E f})
      (P : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val)) :=
    JetKernelOneStepColorFiber (fun _ => f) (fun _ => f - c.val) P
  let mass (f : ℕ) (c : {c // c ∈ E f})
      (P : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val))
      (color : B f c P) :=
    sineBranchDegreeWeight b s (f + 2) *
      ∑ l : Fin (f + 2) → JetLeg,
        if jetKernelOneStepWordColorMask (color.val 0) l then wickChildLabelBudget K κ s l else 0
  have hn f c P color : 0 ≤ mass f c P color :=
    mul_nonneg (hbweight f) (Finset.sum_nonneg (fun l _ => by
      split_ifs
      · exact wickChildLabelBudget_nonneg K κ s l
      · exact le_rfl))
  have hp f c P : (∑ color, mass f c P color) ≤ U f := by
    unfold mass U
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hbweight f)
    simpa only [Fin.prod_univ_one] using
      (sineBranch_color_partition (fun _ : Fin 1 => f) (fun _ => f - c.val) P
        (fun _ => wickChildLabelBudget K κ s) (fun _ => wickChildLabelBudget_nonneg K κ s))
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hτ : 0 ≤ τ := by dsimp only [τ]; positivity [S.gram_pos]
  have hlam : 0 ≤ lam := by dsimp only [lam]; positivity [S.line_pos, S.gram_pos]
  have hres : a + τ ≤ (4 / 5 : ℝ) :=
    jetKernelOneStep_history_self_reserve_of_branching ζ (1 / 96) τ le_rfl hζ hreserve
  have hh := jetPropagatorMarkDatumEnvelope_self_family_le a τ lam ha hτ hlam hres
    U hU hUs E (fun _ => Finset.Subset.refl _) B mass hn hp
  let L (z : JetKernelOneStepCanonicalSelfIndex) :=
    sineBranchWeight z.datum a τ lam * mass z.1 z.2.1 z.2.2.1 z.2.2.2
  have hL (z : JetKernelOneStepCanonicalSelfIndex) : 0 ≤ L z := by
    unfold L sineBranchWeight
    positivity [hn z.1 z.2.1 z.2.2.1 z.2.2.2]
  have hne : ζ ≠ 0 := by
    intro hz
    rw [hz] at hζ
    norm_num at hζ
  have hpoint (z : JetKernelOneStepCanonicalSelfIndex) :
      (∑ i : WickMarkedRootIndex z.datum.family,
        (wickJoinedReweight (wickMarkedRoot g dg s ζ z.datum.family z.datum.mask (fun _ => K) i)
          κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal (250 * η) * ENNReal.ofReal (L z) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact wickMarkedSelf_pretrim_le_of_shell D k hκ hb S T hS hT hR hη z K ζ hne hK
  have henum :
      (∑' z, ENNReal.ofReal (L z)) = ∑' f, ENNReal.ofReal
        (∑ c, ∑ P, ∑ color, jetPropagatorMarkDatumEnvelope (fun _ : Fin 1 => f + 2)
          (fun _ => f - c.val) (fun _ => mass f c P color) a τ lam) := by
    rw [jetPropagatorMarkSelf_reindex L hL]
    apply tsum_congr
    intro f
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro P _
    apply Finset.sum_congr rfl
    intro color _
    simp only [L, sineBranchWeight, jetPropagatorMarkDatumEnvelope, Fin.prod_univ_one]
    rfl
  have hsum : (∑' z, ENNReal.ofReal (L z)) ≤
      ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * τ ^ 2) * wickJoinedNormAt K κ b s := by
    rw [henum, ← ENNReal.ofReal_tsum_of_nonneg (fun f => Finset.sum_nonneg (fun c _ =>
      Finset.sum_nonneg (fun P _ => Finset.sum_nonneg (fun color _ =>
        by
          unfold jetPropagatorMarkDatumEnvelope
          positivity [hn f c P color])))) hh.1]
    apply (ENNReal.ofReal_le_ofReal hh.2).trans_eq
    have hCs : 0 ≤ jetKernelOneStepSelfConstant :=
      (by positivity : 0 ≤ ((0 + 2).choose 2 : ℝ) * (4 / 5 : ℝ) ^ (0 : ℕ)).trans
        (jetKernelOneStep_le_self_constant 0)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_tsum_of_nonneg hU hUs, hUeq]
  refine (ENNReal.tsum_le_tsum hpoint).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right hsum _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end TiltedIsing.Impl.RG.Packet3
