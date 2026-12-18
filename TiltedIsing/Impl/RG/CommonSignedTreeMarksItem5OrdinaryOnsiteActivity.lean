-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryLocalActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryOnsiteSlice

import Mathlib.Tactic

/-! # Old-unit activities of the actual on-site branch components -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem wickChildLabelBudget_onsite_le {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    {n : ℕ} (l : Fin n → JetLeg) {κ b s : ℝ} (hb : 0 < b) (hs : 0 < s)
    (hn : 2 ≤ n) (hK : wickJoinedNormAt K κ b s < ⊤)
    (hdegree : ∀ d, 4 < d → ∀ a x, K.value d a x = 0) :
    s ^ jetWordOrder l * ‖K.value n l 0‖ ≤ wickChildLabelBudget K κ s l := by
  obtain ⟨m, rfl⟩ := (show ∃ m, n = m + 2 from ⟨n - 2, by omega⟩)
  by_cases h : m + 2 ≤ 4
  · let u : RGAnchoredPositionTuple (m + 1) := ⟨0, rfl⟩
    have hlen := wickSpatialLength_sites_eq_of_degree_le_four h s hs.le (0 : Fin (m + 2) → Pt)
    have hdiam : jetPositionDiameter (0 : Fin (m + 2) → Pt) = 0 := by
      apply le_antisymm _ zero_le
      unfold jetPositionDiameter
      apply Finset.sup_le
      intro _ _
      simp [rgIntegerDisplacement]
    simp only [hdiam, NNReal.coe_zero, mul_zero, Real.sqrt_zero] at hlen
    have hfinite := wickChildLabelSlice_lt_top_of_joinedNormAt_lt_top K κ b s hb hs hK m l
    let f (v : RGAnchoredPositionTuple (m + 1)) :=
      ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s v.val)) *
        ‖(K.rescaleJets s).value (m + 2) l v.val‖)
    have he : wickChildLabelSlice K κ s l = ∑' v, f v := rfl
    have hsum : f u ≤ wickChildLabelSlice K κ s l := he.symm ▸ ENNReal.le_tsum (f := f) u
    have hv : (f u).toReal = s ^ jetWordOrder l * ‖K.value (m + 2) l 0‖ := by
      change (ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s
        (0 : Fin (m + 2) → Pt))) * ‖(K.rescaleJets s).value (m + 2) l 0‖)).toReal = _
      rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))]
      have hm : ‖(s : ℂ) ^ jetWordOrder l‖ = s ^ jetWordOrder l := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
      simp only [hlen, mul_zero, Real.exp_zero, one_mul, JetKernel.rescaleJets, norm_mul, hm]
    change _ ≤ (wickChildLabelSlice K κ s l).toReal
    rw [← hv]
    exact ENNReal.toReal_mono hfinite.ne hsum
  · rw [hdegree _ (by omega) l 0, norm_zero, mul_zero]
    exact wickChildLabelBudget_nonneg K κ s l

namespace Item5PrimitivePrefix

/-- The prepared on-site mass and quartic at their actual cutoff have
the old-unit complete-label bound with their degree normalizer. A
tag restriction tests just the local endpoint at the current shell. -/
theorem ordinaryPinnedBranchInput_onsite_activity
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) (κ τ b R : ℝ) (hb : 0 < b) (keep : List (Option ℕ) → Prop)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1)) (hi : i ≠ k)
    (hc : c i = .quartic ∨ ∃ w, c i = .mass w) (hdegree : 2 ≤ (a.words i).length)
    (p : Fin (a.words i).length) (α : Fin (q + q + n) → JetLeg) :
    let P := if i < k then Y else X
    let H : Hist (j + 1) := fun u => P.history u.val
    let l := α ∘ (a.words i).get
    let ζ := 1 + KernelChart.z H
    let A (y : {y : Fin (a.words i).length → JetLeg × Pt // (y p).2 = 0}) :=
      (if Prod.fst ∘ y.val = l then
        X.ordinaryPinnedBranchInput Y (j + 1) F κ τ keep a mask c k i α y.val else 0).toReal
    ζ ≠ 0 →
      Summable A ∧ (∑' y, A y) ≤ ‖ζ⁻¹ ^ ((a.words i).length / 2)‖ *
        (if mask i l ∧ keep [some (j + 1)] then
          Item5InputComponent.oldUnitLabelSlice D H κ R (c i) l else 0) := by
  intro P H l ζ A hζ
  let s := infraredScale D.shell (j + 1)
  let v := (H (Fin.last (j + 1))).1
  let U := (Item5CenteredState.localState D).component H (P.source (j + 1)) [] (c i)
  let K := match c i with
    | .quartic => jetLocalQuartic D.p (ζ ^ 2 * v.2.2)
    | .mass w => jetLocalQuadratic D.p w JetMultiIndex.zero ((s : ℂ) * v.1 w)
    | _ => JetKernel.zero D.p
  have hU : U.regular = (K.normalize ζ).value := by
    rcases hc with hq | ⟨w, hw⟩
    · have he : K = (jetLocalQuartic D.p v.2.2).normalize ζ⁻¹ := by
        rw [oldUnitQuartic_eq]
        simp only [K, hq]
      rw [he]
      funext d a x
      simp only [U, hq, Item5CenteredState.component, JetKernel.normalize, inv_inv,
        ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hζ, one_pow, one_mul, v]
    · simp only [U, K, hw, Item5CenteredState.component, ζ, s, v]
  have hslice : Item5InputComponent.oldUnitLabelSlice D H κ R (c i) l =
      wickChildLabelBudget K κ s l := by
    rcases hc with hq | ⟨w, hw⟩
    · simp only [hq, Item5InputComponent.oldUnitLabelSlice, K, ζ, v, s]
    · simp only [hw, Item5InputComponent.oldUnitLabelSlice, K, v, s]
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hfin : wickJoinedNormAt K κ b s < ⊤ := by
    rcases hc with hq | ⟨w, hw⟩
    · simp only [K, hq]
      exact (wickJoinedNormAt_jetLocalQuartic_le _ _ _ _ _ hs).trans_lt ENNReal.ofReal_lt_top
    · simp only [K, hw]
      exact (wickJoinedNormAt_jetLocalMass_le _ _ _ _ _ _ hs).trans_lt ENNReal.ofReal_lt_top
  have hdeg (d : ℕ) (hd : 4 < d) (l : Fin d → JetLeg) (x : Fin d → Pt) : K.value d l x = 0 := by
    rcases hc with hq | ⟨w, hw⟩
    · simp [K, hq, jetLocalQuartic, JetKernel.onsite, show d ≠ 4 by omega]
    · simp [K, hw, jetLocalQuadratic, JetKernel.onsite, show d ≠ 2 by omega]
  have ha := X.ordinaryPinnedBranchInput_onsite_hasSum Y (j + 1)
    F κ τ keep a mask c k i hi hc p α
  change HasSum A (if mask i l ∧ keep [some (j + 1)] then
    s ^ jetWordOrder l * ‖U.regular _ l 0‖ else 0) at ha
  refine ⟨ha.summable, ?_⟩
  rw [ha.tsum_eq, hslice]
  split_ifs
  · rw [hU]
    simp only [JetKernel.normalize, norm_mul]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (wickChildLabelBudget_onsite_le K l hb hs hdegree hfin hdeg) (norm_nonneg _)
  · rw [mul_zero]

end Item5PrimitivePrefix
end TiltedIsing.Impl.RG.Packet3
