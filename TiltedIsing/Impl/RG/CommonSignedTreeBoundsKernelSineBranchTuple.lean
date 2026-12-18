-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchCanonical
public import TiltedIsing.Impl.RG.JetKernelFlowBetaBound

import Mathlib.Tactic

/-! # Summing canonical branching data for an actual tuple of children -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

private theorem joinedPretrim_finSum_le {p : Fin 2 → ℝ × ℝ} {I : Type} [Fintype I]
    (K : I → JetKernel p) (κ b s : ℝ) (hs : 0 ≤ s) :
    (wickJoinedReweight (JetKernel.finSum K) κ s).pretrimNorm κ b s ≤
      ∑ i, (wickJoinedReweight (K i) κ s).pretrimNorm κ b s := by
  let J (i : I) := wickJoinedReweight (K i) κ s
  let B := wickJoinedReweight (JetKernel.finSum K) κ s
  let V (n : ℕ) := ENNReal.ofReal (b ^ (n + 2) * (s / 2) ^ ((n + 2 : ℝ) / 2 - 2)) *
    ((n + 2).factorial : ENNReal)⁻¹
  let P (n : ℕ) (a : Fin (n + 2) → JetLeg) (x : RGAnchoredPositionTuple (n + 1))
      (C : JetKernel p) :=
    ENNReal.ofReal (‖C.value (n + 2) a x.val‖ * ((s / 2) ^ jetWordOrder a * jetPositionWeight κ s x.val))
  have hval (C : JetKernel p) :
      C.pretrimNorm κ b s = ∑' n, V n * ∑' a, ∑' x, P n a x C := by
    unfold JetKernel.pretrimNorm JetKernel.pretrimDegreeNorm
    simp only [RenormalizedCovariantKernel.pinnedNorm_eq_anchorMass _ _ 0]
    simp only [RenormalizedCovariantKernel.anchorMass, JetKernel.sector, add_zero, V, P, mul_assoc]
  have hpoint n a x : P n a x B ≤ ∑ i, P n a x (J i) := by
    have hn : 0 ≤ (s / 2) ^ jetWordOrder a * jetPositionWeight κ s x.val :=
      mul_nonneg (pow_nonneg (by positivity) _) (Real.exp_nonneg _)
    unfold P
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (norm_nonneg _) hn), ← Finset.sum_mul]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ hn
    simp only [B, J, wickJoinedReweight, JetKernel.finSum, Finset.mul_sum]
    exact norm_sum_le _ _
  change B.pretrimNorm κ b s ≤ ∑ i, (J i).pretrimNorm κ b s
  simp only [hval]
  calc
    _ ≤ ∑' n, V n * ∑' a, ∑' x, ∑ i, P n a x (J i) :=
      ENNReal.tsum_le_tsum (fun n => mul_le_mul_right
        (ENNReal.tsum_le_tsum (fun a => ENNReal.tsum_le_tsum (fun x => hpoint n a x))) _)
    _ = ∑' n, V n * ∑ i, ∑' a, ∑' x, P n a x (J i) := by
      apply tsum_congr
      intro n
      congr 1
      calc
        _ = ∑' a, ∑' i : I, ∑' x, P n a x (J i) := by
          apply tsum_congr
          intro a
          simpa only [tsum_fintype (f := fun i : I => P n a _ (J i))] using
            (ENNReal.tsum_comm (f := fun x i => P n a x (J i)))
        _ = _ := by
          simpa only [tsum_fintype (f := fun i : I => ∑' a, ∑' x, P n a x (J i))] using
            (ENNReal.tsum_comm (f := fun a i => ∑' x, P n a x (J i)))
    _ = _ := by
      simp only [Finset.mul_sum]
      simpa only [tsum_fintype (f := fun i : I => V _ * ∑' a, ∑' x, P _ a x (J i)),
        tsum_fintype (f := fun i : I => ∑' n, V n * ∑' a, ∑' x, P n a x (J i))] using
        (ENNReal.tsum_comm (f := fun n (i : I) => V n * ∑' a, ∑' x, P n a x (J i)))

/-- Lower the spatial weight in a primitive shell realization. This
also allows the equality of finite signed component expansions to be
applied using finiteness at the incoming joined rate. -/
noncomputable def _root_.TiltedIsing.Impl.RG.JetKernelTreeShellControl.lowerRate {p : Fin 2 → ℝ × ℝ}
    {g : JetKernelOneStepPairingData p} {κ η s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g η s c₁ cΓ) (hk : 0 ≤ κ) (hle : κ ≤ η) :
    JetKernelTreeShellControl g κ s c₁ cΓ := by
  have hp (l m : JetLeg) (x : Pt) :
      ‖g.value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ s x ≤
        ‖g.value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight η s x := by
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold jetKernelOneStepLineWeight
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))
  have hf l m := (S.line_summable l m).of_nonneg_of_le
    (fun x => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) (hp l m)
  exact { S with
    kappa_nonneg := hk
    line_summable := hf
    line_bound := fun l m => ((hf l m).tsum_le_tsum (hp l m) (S.line_summable l m)).trans (S.line_bound l m) }

/-- For a fixed tuple of actual child addresses, sum every canonical
branching datum and every occurrence-level component. The product on
the right is the activity at those same addresses. -/
theorem KernelChart.sinePreparedBranch_tuple_pretrimMass_le_of_joined [JetSamplingKernel] :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ (D : KernelChart) (hD : D.loc = .sine) {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p),
        JetSamplingKernel.Valid D.shell (j + 2) →
        ∀ {s c₁ cΓ radius b : ℝ}
            (S : JetKernelTreeShellControl (D.oldUnitPair H) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            (_hS : S.HasDisplacementBound radius) (_hr : 0 ≤ radius)
            (_hs : s = infraredScale D.shell (j + 1)) (_hb : 0 < b)
            (_hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤),
          (∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let G (x : Pt) := ‖sineWickCovariance (D.oldUnitPair H).value a b (l, x) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
            Summable G ∧ (∑' x, G x) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
        let ζ := 1 + KernelChart.z H
        ζ ≠ 0 →
        1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
        ∀ {r : ℕ} (a : Fin (r + 2) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix),
        let G i := ∑ u : sineAddressComponents (a i), D.sineInputActivity H R (a i) u κ b s radius
        (∀ i, G i < ⊤) →
        let U := D.oldUnitRootInput H (R.insert (D.oldLocal H))
        let o (d : JetKernelOneStepColorDatum (r + 2)) :=
          (JetKernel.oneStepColorContraction (D.pair H) (r + 2) d
            (fun i => (U.term (a i)).normalize ζ)).smul ((r + 2).factorial : ℂ)⁻¹
        (∑' d, (wickJoinedReweight (o d) κ s).pretrimNorm κ b s) ≤
          ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
            (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2)) * ∏ i, G i := by
  obtain ⟨cap, hcap, hbound⟩ := KernelChart.sineComponent_canonicalPretrim_le_of_joined
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  intro D hD j H R hvalid s c₁ cΓ radius b S hS hr hs hb hR hline ζ hζ hreserve r a G hG U o
  let I i := sineAddressComponents (a i)
  let K (u : (i : Fin (r + 2)) → I i) i := D.sineInputComponent H R (a i) (u i)
  let Q (d : JetKernelOneStepColorDatum (r + 2)) (u : (i : Fin (r + 2)) → I i) :=
    ((JetKernel.oneStepColorContraction (D.oldUnitPair H) (r + 2) d (K u)).smul
      ((r + 2).factorial : ℂ)⁻¹).normalize ζ
  let F (i : Fin (r + 2)) (u : I i) := D.sineInputActivity H R (a i) u κ b s radius
  let C := ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
    (c₁ / cΓ) ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2))
  have htuple (u : (i : Fin (r + 2)) → I i) :
      (∑' d, (wickJoinedReweight (Q d u) κ s).pretrimNorm κ b s) ≤ C * ∏ i, F i (u i) := by
    refine (ENNReal.tsum_le_tsum (fun d => hbound κ hκ hκcap D H R hvalid S hS hr hs hb hR
      hline d a u ζ hζ)).trans ?_
    have hu i : F i (u i) < ⊤ :=
      (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ (u i))).trans_lt (hG i)
    have hc := sineBranch_count_le_of_labelActivities (r := r + 2) (by omega)
      (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b) (c₁ / cΓ) b s
      (by positivity) (by positivity) (div_nonneg S.line_pos.le S.gram_pos.le)
      hb S.scale_pos hreserve
      (fun i _ => D.sineInputChargedSlice H R (a i) (u i) κ s radius)
      (fun i _ => D.sineInputChargedSlice_nonneg H R (a i) (u i) κ s radius hr) hu
    have hUF i : wickSineLabelActivity b s (fun _ =>
        D.sineInputChargedSlice H R (a i) (u i) κ s radius) = F i (u i) := rfl
    simpa only [show r + 2 - 1 = r + 1 from by omega, C, hUF] using hc
  have hn (d : JetKernelOneStepColorDatum (r + 2)) :
      (wickJoinedReweight (o d) κ s).pretrimNorm κ b s ≤
        ∑ u : (i : Fin (r + 2)) → I i, (wickJoinedReweight (Q d u) κ s).pretrimNorm κ b s := by
    have hle : κ ≤ κ * Real.sqrt (Real.sqrt 2) :=
      le_mul_of_one_le_right hκ.le (by norm_num : 1 ≤ Real.sqrt (Real.sqrt 2))
    have e := D.sinePreparedBranch_eq_componentSum_of_joined hD H R d a
      (S.lowerRate hκ.le hle) hb hR hζ
    have he : o d = JetKernel.finSum (Q d) := by
      calc
        _ = _ := e
        _ = _ := by
          apply JetKernel.ext_value
          funext n l x
          simp only [JetKernel.finSum, Q, K, JetKernel.smul, JetKernel.normalize]
          apply Finset.sum_congr rfl
          intro u _
          ring
    rw [he]
    exact joinedPretrim_finSum_le (Q d) κ b s S.scale_pos.le
  calc
    _ ≤ ∑' d, ∑ u : (i : Fin (r + 2)) → I i, (wickJoinedReweight (Q d u) κ s).pretrimNorm κ b s :=
      ENNReal.tsum_le_tsum hn
    _ = ∑ u : (i : Fin (r + 2)) → I i, ∑' d, (wickJoinedReweight (Q d u) κ s).pretrimNorm κ b s := by
      simpa only [tsum_fintype (f := fun u : (i : Fin (r + 2)) → I i => _)] using
        (ENNReal.tsum_comm (f := fun d u => (wickJoinedReweight (Q d u) κ s).pretrimNorm κ b s))
    _ ≤ ∑ u : (i : Fin (r + 2)) → I i, C * ∏ i, F i (u i) := Finset.sum_le_sum (fun u _ => htuple u)
    _ = _ := by rw [← Finset.mul_sum, ← Fintype.prod_sum F]

end TiltedIsing.Impl.RG.Packet3
