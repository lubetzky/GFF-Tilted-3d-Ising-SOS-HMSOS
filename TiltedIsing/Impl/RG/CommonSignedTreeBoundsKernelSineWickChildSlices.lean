-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLabelMass
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedExterior

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import Mathlib.Tactic

/-! # Disjoint slice budgets for the fixed-trim component bounds -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- Moving the zero anchor to any original child occurrence preserves
all labels and gives a bijection of the relative configurations. -/
@[expose] def wickChildPinnedLabelsEquiv {n : ℕ} (pivot : Fin (n + 1)) :
    ((Fin (n + 1) → JetLeg) × RGAnchoredPositionTuple n) ≃
      {y : Fin (n + 1) → JetLeg × Pt // (y pivot).2 = 0} where
  toFun u := ⟨fun i => (u.1 i, u.2.val i - u.2.val pivot), sub_self _⟩
  invFun y := (fun i => (y.val i).1, ⟨fun i => (y.val i).2 - (y.val 0).2, sub_self _⟩)
  left_inv u := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      funext i
      change u.2.val i - u.2.val pivot - (u.2.val 0 - u.2.val pivot) = u.2.val i
      rw [u.2.property]
      abel
  right_inv y := by
    apply Subtype.ext
    funext i
    apply Prod.ext
    · rfl
    · change (y.val i).2 - (y.val 0).2 - ((y.val pivot).2 - (y.val 0).2) = (y.val i).2
      rw [y.property]
      abel

/-- The ordinary child slice charges only the labels supplied by its
complete input word. Its spatial weight and jet powers are the ones
used by the joined mass. -/
@[expose] noncomputable def wickChildLabelSlice {p} (K : JetKernel p) (κ s : ℝ) {n : ℕ}
    (a : Fin (n + 1) → JetLeg) : ENNReal :=
  ∑' z : RGAnchoredPositionTuple n, ENNReal.ofReal
    (Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val)) *
      ‖(K.rescaleJets s).value (n + 1) a z.val‖)

/-- For one permitted complete label word, the ordinary child mass
at its original Wick pivot is its anchored label slice. This identity
holds with the mask and before division by the degree factorial. -/
theorem wickChildPinnedLabel_slice_eq {p} (K : JetKernel p) (κ s : ℝ) {n : ℕ}
    (pivot : Fin (n + 1)) (mask : (Fin (n + 1) → JetLeg) → Prop)
    (a : Fin (n + 1) → JetLeg) :
    (∑' y : {y : Fin (n + 1) → JetLeg × Pt // (y pivot).2 = 0},
      ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun k => (y.val k).2))) *
        ‖if mask (fun k => (y.val k).1) ∧ (fun k => (y.val k).1) = a then
          (K.rescaleJets s).value (n + 1) (fun k => (y.val k).1) (fun k => (y.val k).2)
          else 0‖)) = if mask a then wickChildLabelSlice K κ s a else 0 := by
  let e := wickChildPinnedLabelsEquiv pivot
  let f (y : {y : Fin (n + 1) → JetLeg × Pt // (y pivot).2 = 0}) :=
    ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun k => (y.val k).2))) *
      ‖if mask (fun k => (y.val k).1) ∧ (fun k => (y.val k).1) = a then
        (K.rescaleJets s).value (n + 1) (fun k => (y.val k).1) (fun k => (y.val k).2)
        else 0‖)
  change (∑' y, f y) = _
  rw [← e.tsum_eq f, ENNReal.tsum_prod']
  have hpoint (l : Fin (n + 1) → JetLeg) (z : RGAnchoredPositionTuple n) :
      f (e (l, z)) = if l = a ∧ mask l then
        ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s z.val)) *
          ‖(K.rescaleJets s).value (n + 1) l z.val‖) else 0 := by
    dsimp only [e, f, wickChildPinnedLabelsEquiv, Equiv.coe_fn_mk]
    by_cases h : l = a ∧ mask l
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩]
      simp only [sub_eq_add_neg, wickSpatialLength_sites_translate, JetKernel.norm_translate]
    · simp only [if_neg h, if_neg (fun h' : mask l ∧ l = a => h ⟨h'.2, h'.1⟩),
        norm_zero, mul_zero, ENNReal.ofReal_zero]
  simp_rw [hpoint]
  by_cases ha : mask a
  · trans ∑' l : Fin (n + 1) → JetLeg, if l = a then wickChildLabelSlice K κ s a else 0
    · apply tsum_congr
      intro l
      by_cases hl : l = a
      · subst l
        simp [ha, wickChildLabelSlice]
      · simp [hl]
    · simp [ha]
  · have hz (l : Fin (n + 1) → JetLeg) : ¬ (l = a ∧ mask l) :=
      fun h => ha (h.1 ▸ h.2)
    simp [hz, ha]

/-- Summing the actual ordinary input slices reassembles the joined
relative degree mass, without a multiplicity for the pivot or the jets. -/
theorem wickChildLabelSlice_sum {p} (K : JetKernel p) (κ s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    (∑ a : Fin (n + 1) → JetLeg, wickChildLabelSlice K κ s a) =
      wickJoinedRelativeMass (fun n a z => K.value (n + 1) a z.val) κ s n := by
  unfold wickJoinedRelativeMass wickChildLabelSlice
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro a _
  apply tsum_congr
  intro z
  rw [JetKernel.rescaleJets, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hs, ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  congr 1
  ring

/-- Finiteness of an incoming joined norm gives finiteness of each
ordinary complete-label slice with its original jet powers. -/
theorem wickChildLabelSlice_lt_top_of_joinedNormAt_lt_top {p} (K : JetKernel p) (κ b s : ℝ)
    (hb : 0 < b) (hs : 0 < s) (hK : wickJoinedNormAt K κ b s < ⊤)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) :
    wickChildLabelSlice K κ s a < ⊤ := by
  let f (n : ℕ) (l : Fin (n + 1) → JetLeg) (z : RGAnchoredPositionTuple n) := K.value (n + 1) l z.val
  let w := ENNReal.ofReal (b ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
    (Nat.factorial (n + 2) : ENNReal)⁻¹
  have hw : w ≠ 0 := by
    have ha : 0 < b ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) := by positivity
    simp [w, ENNReal.ofReal_ne_zero_iff, ha, ENNReal.inv_eq_zero]
  have hle : wickChildLabelSlice K κ s a ≤ wickJoinedRelativeMass f κ s (n + 1) := by
    rw [← wickChildLabelSlice_sum K κ s hs.le]
    exact Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ a)
  have hfin : w * wickJoinedRelativeMass f κ s (n + 1) < ⊤ := by
    apply lt_of_le_of_lt ?_ hK
    unfold wickJoinedNormAt
    apply (le_of_eq ?_).trans (ENNReal.le_tsum n)
    unfold wickJoinedRelativeMass
    congr 1
    apply tsum_congr
    intro l
    apply tsum_congr
    intro z
    exact mul_comm _ _
  refine hle.trans_lt ?_
  by_contra! hh
  rw [le_antisymm le_top hh, ENNReal.mul_top hw] at hfin
  exact lt_irrefl _ hfin

/-- The ordinary child slice supplies an actual real summability
witness and its budget at every original pivot. -/
theorem wickChildPinnedLabel_summable_of_slice_lt_top {p} (K : JetKernel p) (κ s : ℝ) {n : ℕ}
    (pivot : Fin (n + 1)) (mask : (Fin (n + 1) → JetLeg) → Prop)
    (a : Fin (n + 1) → JetLeg) (hfin : wickChildLabelSlice K κ s a < ⊤) :
    let A (y : {y : Fin (n + 1) → JetLeg × Pt // (y pivot).2 = 0}) :=
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun k => (y.val k).2))) *
        ‖if mask (fun k => (y.val k).1) ∧ (fun k => (y.val k).1) = a then
          (K.rescaleJets s).value (n + 1) (fun k => (y.val k).1) (fun k => (y.val k).2)
          else 0‖
    Summable A ∧ (∑' y, A y) = if mask a then (wickChildLabelSlice K κ s a).toReal else 0 := by
  intro A
  have hA₀ y : 0 ≤ A y := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hsum : (∑' y, ENNReal.ofReal (A y)) =
      if mask a then wickChildLabelSlice K κ s a else 0 :=
    wickChildPinnedLabel_slice_eq K κ s pivot mask a
  have hA : (∑' y, ENNReal.ofReal (A y)) < ⊤ := by
    rw [hsum]
    split_ifs
    · exact hfin
    · exact ENNReal.zero_lt_top
  have hAs : Summable A := (ENNReal.summable_toReal hA.ne).congr
    (fun y => ENNReal.toReal_ofReal (hA₀ y))
  refine ⟨hAs, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg hA₀ hAs] at hsum
  have he := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_ofReal (tsum_nonneg hA₀)] at he
  split_ifs at he ⊢ <;> simpa using he

end TiltedIsing.Impl.RG.Packet3
