-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchColorSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchUnits

import TiltedIsing.Impl.RG.JetKernelOneStepHistorySum
import Mathlib.Tactic

/-! # Canonical weight of the mixed inherited sine branch -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_sineBranch_childColorSum {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (i : Fin r) (A : (n : ℕ) → (Fin n → JetLeg) → ℝ) :
    (∑ l : Fin (d.family.words i).length → JetLeg, if d.mask i l then A _ l else 0) =
      ∑ l : Fin (d.degree i + 2) → JetLeg, if jetKernelOneStepWordColorMask (d.color i) l then
        A _ l else 0 := by
  let e : (Fin (d.degree i + 2) → JetLeg) ≃ (Fin (d.family.words i).length → JetLeg) :=
    Equiv.arrowCongr (finCongr (d.length i)).symm (Equiv.refl _)
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro l _
  change (if d.mask i (fun j => l (Fin.cast (d.length i) j)) then
    A _ (l ∘ Fin.cast (d.length i)) else 0) = _
  rw [d.mask_original i l]
  have he {m n : ℕ} (h : m = n) (l : Fin n → JetLeg) : A m (l ∘ Fin.cast h) = A n l := by
    subst n
    simp
  rw [he]

/-- The mixed inherited sine branch at one canonical datum uses the
old-unit branching weight. History multiplicity and all field
normalizers are included once. The row uses the retained pin, the
original descendant cutoffs and the full signed Wick factor. -/
theorem item5_ordinaryInheritedSineBranch_tagged_color_le_of_regularMass
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) {r j : ℕ}
    (hD : D.loc = .sine) (hh : X.history (j + 1) = Y.history (j + 1))
    (d : JetKernelOneStepColorDatum (r + 2)) (c : Fin (r + 2) → Item5InputComponent)
    (k : Fin (r + 2)) (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ τ c₁ cΓ M b : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b) (hΓ : 0 < cΓ) :
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let H : Hist (j + 1) := fun i => X.history i.val
    let H' : Hist (j + 1) := fun i => Y.history i.val
    let g := (X.paired (j + 1)).value
    let ζ := 1 + KernelChart.z H
    let q := d.pairs
    let n := d.external
    let pin : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) d.nonconstant⟩
    let keep (p i : Fin (r + 2)) (ts : List (Option ℕ)) := i = p → ∃ u ∈ ts, u ∈ tags
    let A p i := X.inheritedOrdinaryRegularRows Y (j + 1) F τ (keep p i) k i
    ∀ (S : SineBranchShellControl (X.paired (j + 1)) (κ + τ) s (‖ζ‖ * c₁) (‖ζ‖ * cΓ) M),
    let B (p i : Fin (r + 2)) := X.inheritedSineLabelSlice Y j F κ τ S.radius (keep p i) k i (c i)
    ζ ≠ 0 →
    (∀ p i, Item5OrdinaryRow.mass (A p i) κ b s s < ⊤) →
      (∑ h : ChannelIx d.family,
        ∑' u : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
          let z := u.val
          let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
          let v := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
          let addr := Item5CenteredAddress.ordinaryInheritedAt h c k z
          ENNReal.ofReal (b ^ n * t ^ ((n : ℝ) / 2 - 2)) * (n.factorial : ENNReal)⁻¹ *
            ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) *
            (addr.addressChildren (D := D) H H' (X.source (j + 1)) (Y.source (j + 1)) d.mask g g l v
              (X.addressRemainder (j + 1)) (Y.addressRemainder (j + 1))
              (X.addressRemainderChange Y (j + 1))).cutoffMass
                F (Item5AddressFamily.allSegmentsWeight D τ (fun ts => ∃ u ∈ ts, u ∈ tags))) ≤
      ∑ p, ENNReal.ofReal (sineBranchWeight d (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b) (c₁ / cΓ) *
        ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
          sineBranchDegreeWeight b s (d.degree i + 2) * B p i (d.degree i + 2) l else 0) := by
  intro s t H H' g ζ q n pin keep A S B hζ hA
  let W := b ^ n * t ^ ((n : ℝ) / 2 - 2) / (n.factorial : ℝ)
  let V := ‖((r + 2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d.family‖ *
    ((‖ζ‖ * cΓ * s) ^ (q - (r + 1)) * (‖ζ‖ * c₁ / s) ^ (r + 1)) *
    ∏ i, ‖ζ⁻¹ ^ ((d.family.words i).length / 2)‖
  let G (p i : Fin (r + 2)) :=
    ∑ l : Fin (d.degree i + 2) → JetLeg, if jetKernelOneStepWordColorMask (d.color i) l then
      B p i (d.degree i + 2) l else 0
  let T := Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d.degree i + 2 - d.retained i))
  let I := ChannelIx d.family
  have hs := S.shell.scale_pos
  have ht : t = s / 2 := infraredScale_succ D.shell (j + 1)
  have hW : 0 ≤ W := by unfold W; rw [ht]; positivity
  have hc₁ : 0 < c₁ := pos_of_mul_pos_right S.shell.line_pos (norm_nonneg ζ)
  have hV : 0 ≤ V := by unfold V; positivity
  have hdeg (i : Fin (r + 2)) : 2 ≤ (d.family.words i).length := by rw [d.length]; omega
  have hG (p i : Fin (r + 2)) : 0 ≤ G p i := by
    unfold G
    apply Finset.sum_nonneg
    intro l _
    split_ifs
    · exact item5_inheritedSineLabelSlice_nonneg X Y j F κ τ S.radius S.radius_nonneg
        (keep p i) k i (c i) _ l
    · exact le_rfl
  by_cases he : Nonempty I
  swap
  · letI : IsEmpty I := not_nonempty_iff.mp he
    exact le_trans (by simp [I]) bot_le
  obtain ⟨hist⟩ := he
  have hpair : r + 2 - 1 ≤ d.pairs :=
    (renormalizedVertexBBF_residual_degree hist.1.property hist.2.val).2.1
  have hcards : Nat.card I ≤ T := by
    have heq : (fun v : Fin (r + 2) => Nat.card {z : Fin q ⊕ Fin q //
          Sum.elim d.family.blackVertex d.family.whiteVertex z = v}) =
        (fun i => d.degree i + 2 - d.retained i) := funext d.capacity
    unfold I ChannelIx T
    rw [← heq]
    exact jetKernelOneStep_wick_histories_card_le d.family.blackVertex d.family.whiteVertex
  obtain ⟨root, pivot, hp⟩ := d.retained_pivot_exists pin
  have hfactor : W * V * (T : ℝ) =
      sineBranchWeight d (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / b) (c₁ / cΓ) *
        ∏ i, sineBranchDegreeWeight b s (d.degree i + 2) := by
    rw [show V = ‖((r + 2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization d.family‖ *
      ((‖ζ‖ * cΓ * s) ^ (q - (r + 1)) * (‖ζ‖ * c₁ / s) ^ (r + 1)) *
        ∏ i, ‖ζ⁻¹ ^ ((d.degree i + 2) / 2)‖ from by simp only [V, d.length]]
    have hweight := item5_ordinaryBranch_paired_engineering d hpair b s c₁ cΓ ζ hb hs hΓ hζ
    dsimp only at hweight
    rw [← hweight]
    dsimp only [W]
    rw [ht, norm_mul]
    simp only [n, q, T, show r + 2 - 1 = r + 1 by omega]
    ring
  let C (p : Fin (r + 2)) := W * V * ∏ i, G p i
  have hC p : 0 ≤ C p := mul_nonneg (mul_nonneg hW hV) (Finset.prod_nonneg fun i _ => hG p i)
  refine le_trans ?_ (show (∑ _ : I, ∑ p, ENNReal.ofReal (C p)) ≤ _ from ?_)
  · apply Finset.sum_le_sum
    intro h _
    have hbound := item5_ordinaryInheritedSineBranch_tagged_labels_le_of_regularMass X Y hD hh d.family h
      d.mask c k root hdeg pivot pin hp F tags hκ hτ hb S hζ hA
    have hweight : ENNReal.ofReal W =
        ENNReal.ofReal (b ^ n * t ^ ((n : ℝ) / 2 - 2)) * (n.factorial : ENNReal)⁻¹ := by
      dsimp only [W]
      rw [div_eq_mul_inv, ENNReal.ofReal_mul]
      · rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
      · rw [ht]; positivity
    simp_rw [← hweight, mul_assoc]
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right hbound _).trans_eq ?_
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [← ENNReal.ofReal_mul hW]
    congr 1
    change W * (V * ∏ i, ∑ l, if d.mask i l then B p i _ l else 0) = C p
    simp_rw [item5_sineBranch_childColorSum]
    exact (mul_assoc ..).symm
  · rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro p _
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hC p), Finset.sum_const]
    simp only [Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (T : ℝ) * C p := mul_le_mul_of_nonneg_right (by exact_mod_cast hcards) (hC p)
      _ = (W * V * (T : ℝ)) * ∏ i, G p i := by unfold C; ring
      _ = _ := by
        rw [hfactor, mul_assoc, ← Finset.prod_mul_distrib]
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        unfold G
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        split_ifs <;> simp

end TiltedIsing.Impl.RG.Packet3
