-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceCovarianceCover
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceLocalCover
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceEndpointCover
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsOrdinaryEndpointCover
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceOrderRestriction
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceExhaustion

import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceCoverRefinement
import all TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceEndpointGeometry
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedSeed
import Mathlib.Tactic

/-! # One finite cover in the prescribed difference budget -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem sourceEndpoint_difference_span (U V W : SourceWord → Raw) (κ : ℝ) {b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) (ρ : ℝ) :
    item5EndpointMass (item5Difference U V) κ b s ρ ≤
      item5EndpointMass (item5Difference U W) κ b s ρ +
        item5EndpointMass (item5Difference V W) κ b s ρ := by
  unfold item5EndpointMass
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro m
  rw [← mul_add, ← ENNReal.tsum_add]
  apply mul_le_mul_right
  apply ENNReal.tsum_le_tsum
  intro n
  unfold jointSectorMass
  apply iSup_le
  intro y
  refine le_trans ?_ (add_le_add (le_iSup _ y) (le_iSup _ y))
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro e
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro a
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro x
  simp only [item5Difference]
  have h := norm_sub_le (U (List.ofFn e.val) n a x - W (List.ofFn e.val) n a x)
    (V (List.ofFn e.val) n a x - W (List.ofFn e.val) n a x)
  rw [sub_sub_sub_cancel_right] at h
  let w := (b ^ n / n.factorial) * (s ^ (-engineeringDimension n (m + 1)) *
    (s ^ jetWordOrder a * Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ e.val)))))
  have hw : 0 ≤ w := by dsimp [w]; positivity
  simp only [mul_assoc]
  change ENNReal.ofReal (‖U _ n a x - V _ n a x‖ * w) ≤
    ENNReal.ofReal (‖U _ n a x - W _ n a x‖ * w) +
      ENNReal.ofReal (‖V _ n a x - W _ n a x‖ * w)
  rw [← ENNReal.ofReal_add (mul_nonneg (norm_nonneg _) hw) (mul_nonneg (norm_nonneg _) hw),
    ← add_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h hw)

private theorem ordinaryEndpoint_difference_span {p : Fin 2 → ℝ × ℝ}
    (U V W : JetKernel p) (κ b s : ℝ) :
    wickJoinedNormAt (U.add (V.smul (-1))) κ b s ≤
      wickJoinedNormAt (U.add (W.smul (-1))) κ b s +
        wickJoinedNormAt (V.add (W.smul (-1))) κ b s := by
  have h : U.add (V.smul (-1)) =
      (U.add (W.smul (-1))).add ((V.add (W.smul (-1))).smul (-1)) := by
    apply JetKernel.ext_value
    funext n a x
    simp only [JetKernel.add, JetKernel.smul]
    ring
  rw [h]
  simpa only [wickJoinedNormAt_neg] using
    wickJoinedNormAt_add_le (U.add (W.smul (-1))) ((V.add (W.smul (-1))).smul (-1)) κ b s

private theorem norm_sub_le_of_center {A : Type*} [SeminormedAddCommGroup A]
    (a b c : A) : ‖a - b‖ ≤ ‖a - c‖ + ‖b - c‖ := by
  have h := norm_sub_le (a - c) (b - c)
  rwa [sub_sub_sub_cancel_right] at h

/-- A finite head of the ordinary and positive endpoints and a finite set
of queried source edges admit a common finite cover in the exact Item 5
difference budget. The stronger rate is used only for the original
covariance line data. The representatives belong to the same family. -/
theorem Item5PrescribedExpansion.exists_finite_differenceBudget_cover_of_reduced
    {D : KernelChart} (U : Set (Item5PrescribedExpansion D))
    (E : Finset CoefficientRgEdge) (N m J : ℕ)
    {κ κStrong b ρ Cend Cz Cs c₁ cΓ M δ η d : ℝ}
    (hκ : 0 ≤ κ) (hκStrong : κ < κStrong) (hb : 0 ≤ b) (hρ : 0 ≤ ρ)
    (hCend : 0 ≤ Cend) (hCs : 0 ≤ Cs) (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hM : 0 < M) (hδ : 0 ≤ δ) (hd : 0 < d)
    (hU : ∀ X ∈ U, X.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hShell : ∀ X ∈ U, ∀ t ≤ J, D.item5ShellControl t (X.oldPair t) κStrong c₁ cΓ M)
    (hOrd : ∀ X ∈ U, X.ordinary.truncate N = X.ordinary)
    (hInit : ∀ X ∈ U, ∀ e : PosWord,
      X.initial e = ((X.truncateEndpoints N).restrictSourceOrder m).initial e)
    (hTable : ∀ X ∈ U, ∀ t ≤ J, ∀ e ∉ E, ∀ v w, X.source t e v w = 0) :
    ∃ T ⊆ U, T.Finite ∧ ∀ X ∈ U, ∃ Y ∈ T,
      X.DifferenceBudget Y κ b ρ c₁ cΓ M η d (fun _ => d) J := by
  classical
  let s := infraredScale D.shell 0
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let G (t : ℕ) := (2 : ℝ) ^ (η * (t : ℝ))
  let ord (q : ℝ) (X Y : Item5PrescribedExpansion D) :=
    wickJoinedNormAt (X.ordinary.add (Y.ordinary.smul (-1))) κ b s ≤ ENNReal.ofReal q
  let mark (q : ℝ) (X Y : Item5PrescribedExpansion D) :=
    item5EndpointMass (item5Difference (Item5Expansion.positiveWords X.initial)
      (Item5Expansion.positiveWords Y.initial)) κ b s ρ ≤ ENNReal.ofReal q
  let localDiff (q : ℝ) (X Y : Item5PrescribedExpansion D) :=
    ∀ t ≤ J, (‖(X.history t).1 - (Y.history t).1‖ + ‖(X.history t).2 - (Y.history t).2‖ +
      ‖X.outgoing t - Y.outgoing t‖ ≤ q) ∧
      ∀ e v w, ‖X.source t e v w - Y.source t e v w‖ ≤ q * G t
  let P (q : ℝ) (i : Fin 3) : Item5PrescribedExpansion D → Item5PrescribedExpansion D → Prop :=
    Fin.cases (motive := fun _ => Item5PrescribedExpansion D → Item5PrescribedExpansion D → Prop)
      (ord q) (Fin.cases (mark q) (fun _ => localDiff q)) i
  have hHead (X : Item5PrescribedExpansion D) (hX : X ∈ U) (k : ℕ) (i : SourceJointIndex k 0)
      (hi : ¬ (k < m ∧ i.1 ≤ N ∧ conditionalRGPositionTreeLength s
        (Fin.append i.2.2.2 (anchor ∘ i.2.1.val)) ≤ (N : ℝ))) :
      sourceJointCoefficient κ b s (Item5Expansion.positiveWords X.initial) i = 0 := by
    rw [sourceJointCoefficient,
      show List.ofFn i.2.1.val = i.2.1.val 0 :: List.ofFn (i.2.1.val ∘ Fin.succ) from List.ofFn_succ]
    simp only [Item5Expansion.positiveWords]
    rw [hInit X hX]
    simp only [restrictSourceOrder, truncateEndpoints, List.length_ofFn]
    by_cases hk : k + 1 ≤ m
    · rw [ite_eq_left hk]
      have hcut : ¬ (i.1 ≤ N ∧ conditionalRGPositionTreeLength (infraredScale D.shell 0)
          (Fin.append i.2.2.2 (anchor ∘ i.2.1.val)) ≤ (N : ℝ)) :=
        fun h => hi ⟨by omega, h⟩
      simp only [sourceEndpointTruncate, posWord_treeLength_ofFn, ite_eq_right hcut, mul_zero]
    · simp only [ite_eq_right hk, Pi.zero_apply, mul_zero]
  have hh : 0 < d / 2 := by positivity
  have hCover (i : Fin 3) :
      ∃ T ⊆ U, T.Finite ∧ ∀ X ∈ U, ∃ Y ∈ T, P (d / 2) i X Y := by
    fin_cases i
    · exact exists_finite_ordinaryEndpoint_cover_of_truncate U (fun X => X.ordinary) N κ
        hb hs.le hδ hh (fun X hX => (hU X hX).2.1) hOrd
    · exact exists_finite_sourceEndpoint_cover_of_finite_head U (fun X => X.initial) D.p m N κ
        hb hs hρ hCend hh (fun X hX => (hU X hX).2.2.2.2.1)
        (fun X hX => (hU X hX).2.2.2.2.2.1) hHead
    · exact exists_finite_local_cover_of_admissible U E J hCs hh hU hTable
  have hDouble : ENNReal.ofReal (d / 2) + ENNReal.ofReal (d / 2) = ENNReal.ofReal d := by
    rw [← ENNReal.ofReal_add hh.le hh.le]
    congr 1
    ring
  have hSpan (i : Fin 3) ⦃X Y Z⦄ : P (d / 2) i X Z → P (d / 2) i Y Z → P d i X Y := by
    fin_cases i
    · intro hX hY
      exact (ordinaryEndpoint_difference_span X.ordinary Y.ordinary Z.ordinary κ b s).trans
        ((add_le_add hX hY).trans_eq hDouble)
    · intro hX hY
      exact (sourceEndpoint_difference_span _ _ _ κ hb hs.le ρ).trans
        ((add_le_add hX hY).trans_eq hDouble)
    · intro hX hY t ht
      obtain ⟨hx, hxt⟩ := hX t ht
      obtain ⟨hy, hyt⟩ := hY t ht
      refine ⟨?_, fun e v w => ?_⟩
      · linarith only [hx, hy, norm_sub_le_of_center (X.history t).1 (Y.history t).1 (Z.history t).1,
          norm_sub_le_of_center (X.history t).2 (Y.history t).2 (Z.history t).2, norm_sub_le_of_center (X.outgoing t) (Y.outgoing t) (Z.outgoing t)]
      · have hsum := add_le_add (hxt e v w) (hyt e v w)
        have hscale : d / 2 * G t + d / 2 * G t = d * G t := by ring
        exact (norm_sub_le_of_center _ _ (Z.source t e v w)).trans (hsum.trans_eq hscale)
  obtain ⟨T, hT, hFin, hClose⟩ :=
    exists_finite_representatives_of_refined_cover hCover hSpan
      (fun V hV => exists_finite_relativePairing_cover_of_shellControl V J hκ hκStrong
        h₁ hΓ hM hd (fun X hX => hShell X (hV hX)))
  refine ⟨T, hT, hFin, fun X hX => ?_⟩
  obtain ⟨Y, hY, hComp, hPair⟩ := hClose X hX
  have hL : localDiff d X Y := hComp 2
  exact ⟨Y, hY, hd.le, hComp 0, hComp 1, fun t ht => ⟨hd.le, (hL t ht).1, (hL t ht).2, hPair t ht⟩⟩

end TiltedIsing.Impl.RG.Packet3
