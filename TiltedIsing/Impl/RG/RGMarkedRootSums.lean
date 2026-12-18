-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RGMarkedFatSupportCount
public import TiltedIsing.Impl.RG.MarkedActivitySize
public import TiltedIsing.Impl.RG.MarkedCollectionBudget

import Mathlib.Tactic

/-!
# Rooted damped sums and the witness count on the RG carrier

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. Two elementary estimates used in the count of the supports of the
fat allocation: the damped root sum of an arbitrary family of patterns whose rooted counts are at
most `729^s` (the thin-labelled constituents) is at most `δ` at damping `θ = log(1458/δ)`, and the
number of witnesses of size at most `m` through a root is at most `exp((E + 2 log B / B) m)` when the
rooted count of each size is at most `exp(E s)` and `e ≤ B ≤ m`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The damped root sum of a family with rooted counts `≤ 729^s`, at damping `log(1458/δ)`. -/
theorem rgThinRootSum_le {T : RGTorusShape}
    (v : QuotientHexVertex (rgPeriodLattice T.basis)) (S : RGTorusPattern T → Prop)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hcount : ∀ s : ℕ,
      (((Finset.univ : Finset (RGTorusPattern T)).filter (fun P =>
        v ∈ rgTorusPatternSupport P ∧ rgTorusPatternSize P = s)).card : ℝ) ≤ 729 ^ s) :
    attachedRootSum rgTorusPatternSupport rgTorusPatternSize S (Real.log (1458 / δ)) v ≤ δ := by
  classical
  unfold attachedRootSum
  have hq : Real.exp (-Real.log (1458 / δ)) = δ / 1458 := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  have hrq : (729 : ℝ) * (δ / 1458) < 1 := by nlinarith
  have hb := markedSize_sum_le_of_fiberBounds
    ((Finset.univ : Finset (RGTorusPattern T)).filter (fun P => S P ∧ v ∈ rgTorusPatternSupport P))
    rgTorusPatternSize
    (fun P => Real.exp (-Real.log (1458 / δ) * (rgTorusPatternSize P : ℝ))) 1 729 (δ / 1458)
    (by norm_num) (by positivity) hrq
    (by
      intro P _ _
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Finset.card_pos.mpr P.2.1)))
    (by
      intro P _
      rw [← hq, ← Real.exp_nat_mul]
      apply le_of_eq
      congr 1
      ring)
    (by
      intro s
      refine le_trans ?_ (hcount s)
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) le_rfl
      intro P hP
      obtain ⟨hP1, hP2⟩ := Finset.mem_filter.mp hP
      obtain ⟨hP3, -⟩ := Finset.mem_filter.mp hP1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hP3).2.2, hP2⟩)
  refine le_trans (le_of_eq ?_) (hb.trans ?_)
  · congr
  · rw [pow_one]
    have hden : 0 < 1 - 729 * (δ / 1458) := by linarith
    rw [div_le_iff₀ hden]
    nlinarith

/-- The number of witnesses of size at most `m` through a root. -/
theorem rgWitnessCard_le {T : RGTorusShape} (marked : Finset (RGTorusPattern T))
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ) (B E : ℝ) (hE : 0 ≤ E)
    (hBexp : Real.exp 1 ≤ B) (hBm : B ≤ (m : ℝ))
    (hcount : ∀ k : ℕ,
      (((Finset.univ : Finset (RGTorusPattern T)).filter (fun W =>
        root ∈ rgTorusPatternSupport W ∧ W ∈ marked ∧ rgTorusPatternSize W = k)).card : ℝ) ≤
        Real.exp (E * k)) :
    (((marked.filter (fun W => root ∈ rgTorusPatternSupport W ∧
      rgTorusPatternSize W ≤ m)).card : ℕ) : ℝ) ≤
      Real.exp ((E + 2 * (Real.log B / B)) * (m : ℝ)) := by
  classical
  let S := marked.filter (fun W => root ∈ rgTorusPatternSupport W ∧ rgTorusPatternSize W ≤ m)
  have hmaps (W : RGTorusPattern T) (hW : W ∈ S) :
      rgTorusPatternSize W ∈ Finset.range (m + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hW).2.2)
  have hgroup : (∑ W ∈ S, (1 : ℝ)) =
      ∑ k ∈ Finset.range (m + 1), ∑ W ∈ S with rgTorusPatternSize W = k, (1 : ℝ) :=
    (Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range (m + 1)) hmaps
      (fun _ => (1 : ℝ))).symm
  have hfiber (k : ℕ) :
      ((S.filter (fun W => rgTorusPatternSize W = k)).card : ℝ) ≤ Real.exp (E * (m : ℝ)) := by
    by_cases hne : (S.filter (fun W => rgTorusPatternSize W = k)).Nonempty
    · obtain ⟨W, hW⟩ := hne
      have hWS := (Finset.mem_filter.mp hW).1
      have hWk := (Finset.mem_filter.mp hW).2
      have hkm : (k : ℝ) ≤ (m : ℝ) := by
        rw [← hWk]; exact_mod_cast (Finset.mem_filter.mp hWS).2.2
      have hsub : S.filter (fun W => rgTorusPatternSize W = k) ⊆
          (Finset.univ : Finset (RGTorusPattern T)).filter (fun W =>
            root ∈ rgTorusPatternSupport W ∧ W ∈ marked ∧ rgTorusPatternSize W = k) := by
        intro P hP
        obtain ⟨hP1, hP2⟩ := Finset.mem_filter.mp hP
        obtain ⟨hP3, hP4⟩ := Finset.mem_filter.mp hP1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP4.1, hP3, hP2⟩
      calc _ ≤ ((Finset.univ.filter (fun W : RGTorusPattern T =>
              root ∈ rgTorusPatternSupport W ∧ W ∈ marked ∧
                rgTorusPatternSize W = k)).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ ≤ Real.exp (E * k) := hcount k
        _ ≤ Real.exp (E * (m : ℝ)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hkm hE)
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      exact Real.exp_nonneg _
  have hBpos : 0 < B := (Real.exp_pos 1).trans_le hBexp
  have hm1 : (1 : ℝ) ≤ m := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hBexp |>.trans hBm
  have hScard : ((S.card : ℕ) : ℝ) ≤ (2 * (m : ℝ)) * Real.exp (E * (m : ℝ)) := by
    calc ((S.card : ℕ) : ℝ) = ∑ W ∈ S, (1 : ℝ) := by simp
      _ = ∑ k ∈ Finset.range (m + 1),
          ∑ W ∈ S with rgTorusPatternSize W = k, (1 : ℝ) := hgroup
      _ ≤ ∑ k ∈ Finset.range (m + 1), Real.exp (E * (m : ℝ)) := by
        apply Finset.sum_le_sum
        intro k _
        simpa using hfiber k
      _ = ((m + 1 : ℕ) : ℝ) * Real.exp (E * (m : ℝ)) := by simp
      _ ≤ (2 * (m : ℝ)) * Real.exp (E * (m : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        push_cast
        linarith
  have hpaidU : (m : ℝ) * Real.exp (E * (m : ℝ)) ≤
      Real.exp ((E + Real.log B / B) * (m : ℝ)) :=
    markedWitnessFactor_le B (m : ℝ) E hBexp hBm
  have hpaid2 : 2 ≤ Real.exp ((Real.log B / B) * (m : ℝ)) := by
    have hBone : 1 ≤ B := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hBexp
    have hlogB : 0 ≤ Real.log B := Real.log_nonneg hBone
    have hfactor : 1 ≤ (m : ℝ) / B := by
      rw [le_div_iff₀ hBpos]; linarith
    have hlog : Real.log B ≤ Real.log B / B * (m : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hfactor hlogB
      simpa only [one_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hh
    calc (2 : ℝ) ≤ B := Real.exp_one_gt_two.le.trans hBexp
      _ = Real.exp (Real.log B) := (Real.exp_log hBpos).symm
      _ ≤ Real.exp ((Real.log B / B) * (m : ℝ)) := Real.exp_le_exp.mpr hlog
  calc ((S.card : ℕ) : ℝ) ≤ 2 * ((m : ℝ) * Real.exp (E * (m : ℝ))) := by linarith
    _ ≤ Real.exp ((Real.log B / B) * (m : ℝ)) * ((m : ℝ) * Real.exp (E * (m : ℝ))) :=
        mul_le_mul_of_nonneg_right hpaid2 (by positivity)
    _ ≤ Real.exp ((Real.log B / B) * (m : ℝ)) *
        Real.exp ((E + Real.log B / B) * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hpaidU (Real.exp_nonneg _)
    _ = Real.exp ((E + 2 * (Real.log B / B)) * (m : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring

end

end TiltedIsing.Impl.RG

end
