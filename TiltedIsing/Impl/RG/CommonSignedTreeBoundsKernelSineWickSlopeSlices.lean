-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickChildSlices

import Mathlib.Tactic

/-! # Counting the actual label slices of a centered sine slope -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

/-- A centered sine slope contributes its coefficient mass only on
the permutations of its original two zero-jet leg labels. -/
@[expose] noncomputable def wickSineSlopeLabelSlice
    {n : ℕ} (w : Fin 2) (c : ℂ) (l : Fin n → JetLeg) : ℝ :=
  if ∃ e : Fin n ≃ Fin 2, l = jetQuadraticWord w JetMultiIndex.zero ∘ e then ‖c‖ else 0

/-- The complete child-label sum costs at most the two exterior
orderings of the actual sine leaf. This factor belongs to the
original degree factorial, not to the displacement bits. -/
theorem wickSineSlopeLabelSlice_sum_le (n : ℕ) (w : Fin 2) (c : ℂ) :
    (∑ l : Fin n → JetLeg, wickSineSlopeLabelSlice w c l) ≤ 2 * ‖c‖ := by
  by_cases hn : n = 2
  · subst n
    let S := Finset.univ.image (fun e : Equiv.Perm (Fin 2) =>
      jetQuadraticWord w JetMultiIndex.zero ∘ e)
    have hmem (l : Fin 2 → JetLeg) :
        l ∈ S ↔ ∃ e : Fin 2 ≃ Fin 2, l = jetQuadraticWord w JetMultiIndex.zero ∘ e := by
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]
    have hcard : S.card ≤ 2 :=
      Finset.card_image_le.trans (by simp [Fintype.card_perm])
    simp_rw [wickSineSlopeLabelSlice, ← hmem]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (norm_nonneg _)
  · have hz (l : Fin n → JetLeg) :
        ¬ ∃ e : Fin n ≃ Fin 2, l = jetQuadraticWord w JetMultiIndex.zero ∘ e := by
      rintro ⟨e, _⟩
      exact hn (by simpa using Fintype.card_congr e)
    simp only [wickSineSlopeLabelSlice, if_neg (hz _), Finset.sum_const_zero]
    positivity

/-- At a valid complete label, the actual centered slope mass is
summable and is bounded by its descriptor's label slice. Position
summation adds no factor. -/
theorem wickSineCenteredInput_slice_bound_of_some {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (s κ : ℝ) (hs : 0 ≤ s)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (i : Fin (r + 1))
    (leaf : WickSineLeaf d i) (pivot : Fin (d.words i).length)
    (l : Fin (d.words i).length → JetLeg)
    (hl : (fun k : Fin 2 => l (Fin.cast leaf.length_eq.symm (leaf.order k))) =
      jetQuadraticWord leaf.flavor JetMultiIndex.zero) :
    let A (y : {y : Fin (d.words i).length → JetLeg × Pt // (y leaf.fixed).2 = 0}) :=
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun k => (y.val k).2))) *
        ‖wickSineCenteredInput s mask K (some leaf) pivot y‖
    Summable A ∧ (∑' y, A y) ≤ wickSineSlopeLabelSlice leaf.flavor leaf.coefficient l := by
  intro A
  have hsum := wickSineCenteredInput_mass_of_some s κ hs mask K leaf pivot
  refine ⟨hsum.summable, ?_⟩
  rw [hsum.tsum_eq]
  have hperm : ∃ e : Fin (d.words i).length ≃ Fin 2,
      l = jetQuadraticWord leaf.flavor JetMultiIndex.zero ∘ e := by
    refine ⟨(finCongr leaf.length_eq).trans leaf.order.symm, ?_⟩
    funext j
    have hj := congrFun hl (leaf.order.symm (Fin.cast leaf.length_eq j))
    simpa only [Equiv.apply_symm_apply, Fin.cast_cast, Fin.cast_eq_self, Function.comp_apply,
      Equiv.trans_apply, finCongr_apply] using hj
  rw [wickSineSlopeLabelSlice, if_pos hperm]
  split_ifs
  · exact le_rfl
  · exact norm_nonneg _

end TiltedIsing.Impl.RG.Packet3
