-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveRootEnvelope

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveInputs
import TiltedIsing.Impl.RG.JetKernelOneStepWickCanonicalIntegration

/-! # Raw local carries at the fixed observation scale -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The three prescribed positive-shell carry terms are uniformly
bounded in the raw outgoing chart at that fixed shell. The bound is
allowed to depend on the output scale. -/
theorem KernelChart.item4_localCarry_rawEnvelope (D : KernelChart)
    (j : ℕ) (κ b : ℝ) (hκ : 0 ≤ κ) (hb : 0 < b) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ H : Hist (j + 1),
      ‖(H (Fin.last (j + 1))).1‖ ≤ 1 → ‖KernelChart.z H‖ ≤ 1 / 96 →
      let R : KernelRoots D.p := ⟨Empty, Empty.elim, Empty.elim⟩
      let U := D.rootInput H (R.insert (D.oldLocal H))
      ∀ i, (U.term i).normAt κ b (infraredScale D.shell (j + 2)) ≤ ENNReal.ofReal L := by
  let E := JetFlowLocalVector × ℂ
  let s := infraredScale D.shell (j + 1)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let Q : JetKernelTreeNormParameters := ⟨κ, b * 2, s, by positivity, hs⟩
  letI inputNorm := instNormedAddCommGroupJetKernelFiniteInputSpace D.p Q
  letI inputComplex := instNormedSpaceComplexJetKernelFiniteInputSpace D.p Q
  let U := closedBall (0 : E) 1
  let H₀ (v : E) : Hist (j + 1) := fun _ => v
  have hH : DifferentiableOn ℂ (fun v : E => H₀ v (Fin.last (j + 1))) U :=
    differentiableOn_id
  obtain ⟨A, B, C, hA, hB, hC, hVal⟩ := D.item4LocalPaths_of_history Q j rfl H₀ U hH
  have hU : IsCompact U := isCompact_closedBall _ _
  obtain ⟨a, ha⟩ := hU.bddAbove_image hA.continuousOn.norm
  obtain ⟨d, hd⟩ := hU.bddAbove_image hB.continuousOn.norm
  obtain ⟨e, he⟩ := hU.bddAbove_image hC.continuousOn.norm
  let m : ℝ := max 0 (max a (max d e))
  have hm : 0 ≤ m := le_max_left _ _
  refine ⟨2 * m, mul_nonneg (by norm_num) hm, ?_⟩
  intro H hH hz R V i
  let v : E := H (Fin.last (j + 1))
  have hv : v ∈ U := by
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨hH, hz.trans (by norm_num)⟩
  let ζ := 1 + KernelChart.z H
  have hζ : ‖ζ⁻¹‖ ≤ 2 := by
    have h := norm_sub_norm_le (1 : ℂ) ζ
    rw [norm_one, norm_sub_rev, show ζ - 1 = KernelChart.z H from add_sub_cancel_left _ _] at h
    have hpos : 0 < ‖ζ‖ := by linarith
    rw [norm_inv, inv_le_iff_one_le_mul₀ hpos]
    linarith
  have he' : ζ ≠ 0 := by
    intro h
    have hz' : ‖ζ - 1‖ ≤ 1 / 96 := by simpa only [ζ, add_sub_cancel_left]
    rw [h] at hz'
    norm_num at hz'
  have hweight (Z : JetKernelFiniteInputSpace D.p Q) (hZ : ‖Z‖ ≤ m) :
      (Z.val.normalize ζ).normAt κ b (infraredScale D.shell (j + 2)) ≤ ENNReal.ofReal (2 * m) := by
    rw [infraredScale_succ]
    refine ((Z.val.normalize ζ).normAt_half_le_pretrimNorm κ b s hκ hs.le).trans ?_
    refine ((Z.val.normalize ζ).pretrimNorm_le_twice_normAt κ b s hb hs).trans ?_
    refine (mul_le_mul_right
      (normalize_normAt_le_of_degree_reserve Z.val ζ hb.le hs.le (by norm_num) hζ) _).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    apply mul_le_mul_right
    change Z.val.normAt Q.κ Q.ρ Q.s ≤ ENNReal.ofReal m
    rw [← ENNReal.ofReal_toReal Z.property.ne]
    exact ENNReal.ofReal_le_ofReal hZ
  let W := D.oldUnitRootInput H (R.insert (D.oldLocal H))
  have hV : V = W.map (JetKernel.normalize ζ) :=
    D.rootInput_eq_oldUnitMap H (R.insert (D.oldLocal H)) he'
  let F (U : KernelRoots D.p) := ∀ i, (U.term i).normAt κ b
    (infraredScale D.shell (j + 2)) ≤ ENNReal.ofReal (2 * m)
  have hout : F (W.map (JetKernel.normalize ζ)) := by
    intro i
    rcases i with i | i | i | i
    · have hcv : (C v).val = (W.term (.inl ())) := (hVal v).2.2
      have hC' : ‖C v‖ ≤ m := (he (Set.mem_image_of_mem _ hv)).trans
        ((le_max_right d e).trans ((le_max_right a _).trans (le_max_right 0 _)))
      exact (congrArg (fun Z => (Z.normalize ζ).normAt κ b (infraredScale D.shell (j + 2))) hcv) ▸
        hweight (C v) hC'
    · have hbv : (B v).val = W.term (.inr (.inl ())) := (hVal v).2.1
      have hB' : ‖B v‖ ≤ m := (hd (Set.mem_image_of_mem _ hv)).trans
        ((le_max_left d e).trans ((le_max_right a _).trans (le_max_right 0 _)))
      exact (congrArg (fun Z => (Z.normalize ζ).normAt κ b (infraredScale D.shell (j + 2))) hbv) ▸
        hweight (B v) hB'
    · have hav : (A v).val = W.term (.inr (.inr (.inl ()))) := (hVal v).1
      have hA' : ‖A v‖ ≤ m := (ha (Set.mem_image_of_mem _ hv)).trans ((le_max_left a _).trans (le_max_right 0 _))
      exact (congrArg (fun Z => (Z.normalize ζ).normAt κ b (infraredScale D.shell (j + 2))) hav) ▸
        hweight (A v) hA'
    · exact i.elim
  have hvF : F V := by rw [hV]; exact hout
  exact hvF i

end TiltedIsing.Impl.RG.Packet3
