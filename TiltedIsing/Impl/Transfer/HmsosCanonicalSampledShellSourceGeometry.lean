-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySum
public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveData
import TiltedIsing.Impl.RG.JetKernelOneStepParentLines
import TiltedIsing.Impl.RG.JetKernelOneStepTreeWeights
import Mathlib.Tactic

/-! # Spatial weights with every sampled source child included -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

set_option backward.isDefEq.respectTransparency false in
/-- Charge the whole output diameter to the absolute positions within
each input child and to the actual contracted lines. The input words can
carry several sources each. Fixed source sites are included in their own
child's diameter; they need not be retained fermion positions. Applied
to a pair of distant sites this is the spatial weight available for a
winding mark (the proof of Lemma 5.33 [`lem:source-shell-summability`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_sourcePositionWeight_le
    {r q n N : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → ℤ × ℤ)
    (m : Fin (r + 1) → ℕ) (src : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (output : Fin N → ℤ × ℤ) (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    let child (i : Fin (r + 1)) : Fin (m i + (a.words i).length) → ℤ × ℤ :=
      Fin.addCases (src i) (fun j => z ((a.words i).get j))
    (∀ j, ∃ i k, output j = child i k) →
    jetPositionWeight κ s output ≤
      (∏ i, jetPositionWeight κ s (child i)) *
        ∏ k : Fin h.1.val.toList.length,
          jetKernelOneStepLineWeight κ s
            (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val k))) -
             z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)))) := by
  classical
  intro child hchild
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
    (fun e => e.1.2) h.1.val
  let hc := (wickSpanningTrees_isTree h.1.property).connected
  let I := {v : Fin (r + 1) // v ≠ root}
  let k (v : I) := jetKernelOneStepParentLineIndex h.1.val h.1.property root v
  let b (v : I) := Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val (k v)))
  let w (v : I) := Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val (k v)))
  let X (i : Fin (r + 1)) : Set (ℝ × ℝ) := Set.range (fun j => rgIntegerDisplacement (child i j))
  have hmem {j : Fin (q + q + n)} {i : Fin (r + 1)} (hi : a.owner j = i) :
      rgIntegerDisplacement (z j) ∈ X i := by
    subst i
    refine ⟨Fin.natAdd _ (a.wordSlot j), ?_⟩
    simp only [child, Fin.addCases_right]
    exact congrArg (rgIntegerDisplacement ∘ z) (a.get_wordSlot j)
  have hends (v : I) :
      (a.owner (b v) = v.val ∧ a.owner (w v) = renormalizedAnchorParent G hc root v) ∨
      (a.owner (b v) = renormalizedAnchorParent G hc root v ∧ a.owner (w v) = v.val) :=
    Sym2.eq_iff.mp (jetKernelOneStep_parent_line_endpoints h.1.val h.1.property root
      a.blackVertex a.whiteVertex h.2 v)
  let p (v : I) := if a.owner (b v) = v.val then w v else b v
  let c (v : I) := if a.owner (b v) = v.val then b v else w v
  have howner (v : I) : a.owner (p v) = renormalizedAnchorParent G hc root v ∧
      a.owner (c v) = v.val := by
    rcases hends v with hbw | hbw
    · simpa only [p, c, ite_eq_left hbw.1] using hbw.symm
    · have hv := (renormalizedAnchorParent_adj G hc root v).ne
      have hb : a.owner (b v) ≠ v.val := hbw.1.trans_ne hv.symm
      simpa only [p, c, ite_eq_right hb] using hbw
  have hout : Set.range (fun j => rgIntegerDisplacement (output j)) ⊆ ⋃ i, X i := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨i, k, hk⟩ := hchild j
    exact Set.mem_iUnion.mpr ⟨i, ⟨k, congrArg rgIntegerDisplacement hk.symm⟩⟩
  have hd := Metric.diam_mono hout (Set.finite_iUnion
    (fun i => Set.finite_range (fun j => rgIntegerDisplacement (child i j)))).isBounded
  rw [← jetKernelOneStep_diameter_eq_range] at hd
  have hweight := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hs)) hκ)
  apply hweight.trans
  have ht := jetKernelOneStep_weight_connected_tree G hc root X
    (fun v => rgIntegerDisplacement (z (p v))) (fun v => rgIntegerDisplacement (z (c v)))
    (fun v => hmem (howner v).1) (fun v => hmem (howner v).2) κ s hκ hs
  have hdiff (l t : ℤ × ℤ) :
      rgIntegerDisplacement l - rgIntegerDisplacement t = rgIntegerDisplacement (l - t) := by
    ext <;> simp [rgIntegerDisplacement]
  simp_rw [dist_eq_norm, hdiff] at ht
  have hX (i : Fin (r + 1)) : Metric.diam (X i) = jetPositionDiameter (child i) :=
    (jetKernelOneStep_diameter_eq_range (child i)).symm
  simp_rw [hX] at ht
  refine ht.trans_eq (congrArg (_ * ·) ?_)
  calc
    _ = ∏ v : I, jetKernelOneStepLineWeight κ s (z (b v) - z (w v)) := by
      apply Finset.prod_congr rfl
      intro v _
      change jetKernelOneStepLineWeight κ s (z (p v) - z (c v)) = _
      by_cases hbw : a.owner (b v) = v.val
      · simp only [p, c, ite_eq_left hbw, ← neg_sub (z (b v)) (z (w v)),
          jetKernelOneStepLineWeight_neg]
      · simp only [p, c, ite_eq_right hbw]
    _ = _ := Equiv.prod_comp (jetKernelOneStepParentLineIndex h.1.val h.1.property root)
      (fun j => jetKernelOneStepLineWeight κ s
        (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j))) -
         z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))))

/-- A diameter witnessed by the actual source or field positions buys a
stretched-exponential factor from the joint reserve of the marked
endpoints and selected Gaussian lines (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_longLiftReserve
    {r q n N : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → ℤ × ℤ)
    (m : Fin (r + 1) → ℕ) (src : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (output : Fin N → ℤ × ℤ) {c s L : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    let child (i : Fin (r + 1)) : Fin (m i + (a.words i).length) → ℤ × ℤ :=
      Fin.addCases (src i) (fun j => z ((a.words i).get j))
    (∀ j, ∃ i k, output j = child i k) →
    L ≤ (jetPositionDiameter output : ℝ) →
    1 ≤ Real.exp (-c * Real.sqrt (s * L)) *
      ((∏ i, jetPositionWeight c s (child i)) *
        ∏ k : Fin h.1.val.toList.length,
          jetKernelOneStepLineWeight c s
            (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val k))) -
             z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val k))))) := by
  intro child hchild hL
  have hlong : Real.exp (c * Real.sqrt (s * L)) ≤ jetPositionWeight c s output :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hL hs)) hc)
  have hbound := hlong.trans (hmsosSampledShell_sourcePositionWeight_le
    a h root z m src output c s hc hs hchild)
  have h := mul_le_mul_of_nonneg_left hbound (Real.exp_pos (-c * Real.sqrt (s * L))).le
  rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero] at h
  simpa only [neg_mul] using h

end TiltedIsing.Impl.Transfer

end
