-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellSourceGeometry
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFDatum
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeWeightGluing
import Mathlib.Tactic

/-! # Retained source and field weights in the quotient shell chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The quotient weight of the retained source and field positions
is paid by the same selected tree that carries the signed row.
Taking quotient positions allows the fixed absolute source at each
input to carry a different image. All source sites are kept in the
child diameters (the proof of Lemma 5.33 [`lem:source-shell-summability`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_quotientSourceWeight_le
    (Γ : AddSubgroup (ℤ × ℤ))
    {r q n d : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → Q[Γ])
    (m : Fin (r + 1) → ℕ) (src : (i : Fin (r + 1)) → Fin (m i) → Q[Γ])
    (output : Fin d → Q[Γ]) {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    let child (i : Fin (r + 1)) := Fin.append (src i) (fun j => z ((a.words i).get j))
    (∀ j, ∃ i k, output j = child i k) →
    finiteVolumeJetBBFPositionWeight Γ κ s output ≤
      (∏ i, finiteVolumeJetBBFPositionWeight Γ κ s (child i)) *
        ∏ j : Fin h.1.val.toList.length, finiteVolumeJetBBFLineWeight Γ κ s
          (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j))) -
            z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))) := by
  classical
  letI := finiteVolumeJetPseudoMetric Γ
  intro child hout
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
    (fun e => e.1.2) h.1.val
  let ht := (wickSpanningTrees_isTree h.1.property).connected
  let V := {v : Fin (r + 1) // v ≠ root}
  let j := jetKernelOneStepParentLineIndex h.1.val h.1.property root
  let b (v : V) := jetKernelOneStepParentBlackSlot a h root v
  let w (v : V) := jetKernelOneStepParentWhiteSlot a h root v
  let X (i : Fin (r + 1)) := Set.range (child i)
  have hmem {u : Fin (q + q + n)} {i : Fin (r + 1)} (hi : a.owner u = i) : z u ∈ X i := by
    subst i
    refine ⟨Fin.natAdd _ (a.wordSlot u), ?_⟩
    simp only [child, Fin.append_right, a.get_wordSlot]
  have hends (v : V) :
      (a.owner (b v) = v.val ∧ a.owner (w v) = renormalizedAnchorParent G ht root v) ∨
      (a.owner (b v) = renormalizedAnchorParent G ht root v ∧ a.owner (w v) = v.val) :=
    Sym2.eq_iff.mp (jetKernelOneStep_parent_line_endpoints h.1.val h.1.property root
      a.blackVertex a.whiteVertex h.2 v)
  let p (v : V) := if a.owner (b v) = v.val then w v else b v
  let c (v : V) := if a.owner (b v) = v.val then b v else w v
  have hpair (v : V) :
      a.owner (p v) = renormalizedAnchorParent G ht root v ∧ a.owner (c v) = v.val := by
    rcases hends v with hv | hv
    · simpa only [p, c, ite_eq_left hv.1] using hv.symm
    · have hne := (renormalizedAnchorParent_adj G ht root v).ne
      have hn : a.owner (b v) ≠ v.val := hv.1.trans_ne hne.symm
      simpa only [p, c, ite_eq_right hn] using hv
  have hsubset : Set.range output ⊆ ⋃ i, X i := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨v, t, hv⟩ := hout i
    exact Set.mem_iUnion.mpr ⟨v, t, hv.symm⟩
  have hdiam := Metric.diam_mono hsubset
    (Set.finite_iUnion (fun i => Set.finite_range (child i))).isBounded
  have hweight := jetKernelOneStep_weight_connected_tree G ht root X (z ∘ p) (z ∘ c)
    (fun v => hmem (hpair v).1) (fun v => hmem (hpair v).2) κ s hκ hs
  unfold finiteVolumeJetBBFPositionWeight
  simp_rw [finiteVolumeJetDiameter_eq_diam]
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdiam hs)) hκ)).trans (hweight.trans_eq ?_)
  apply congrArg (_ * ·)
  let cost (i : Fin h.1.val.toList.length) := finiteVolumeJetBBFLineWeight Γ κ s
    (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val i))) -
      z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val i))))
  refine Eq.trans ?_ (Equiv.prod_comp j cost)
  apply Finset.prod_congr rfl
  intro v _
  change Real.exp (κ * Real.sqrt (s * dist (z (p v)) (z (c v)))) =
    Real.exp (κ * Real.sqrt (s * dist (z (b v)) (z (w v))))
  by_cases hv : a.owner (b v) = v.val
  · rw [show p v = w v by simp [p, hv], show c v = b v by simp [c, hv], dist_comm]
  · simp only [p, c, ite_eq_right hv]

/-- Projecting an absolute occurrence tuple cannot increase its diameter. -/
theorem hmsosSampledShell_quotientWeight_le_lift
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ} (x : Fin d → ℤ × ℤ) {κ s : ℝ}
    (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    finiteVolumeJetBBFPositionWeight Γ κ s (fun i => (x i : Q[Γ])) ≤ jetPositionWeight κ s x := by
  unfold finiteVolumeJetBBFPositionWeight jetPositionWeight
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (finiteVolumeJetDiameter_le_lift Γ x) hs)) hκ)

end TiltedIsing.Impl.Transfer

end
