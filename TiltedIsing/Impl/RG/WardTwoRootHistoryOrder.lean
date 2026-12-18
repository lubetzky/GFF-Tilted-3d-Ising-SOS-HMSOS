-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesRankOrder
public import TiltedIsing.Impl.RG.JetKernelOneStepParentLines
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

/-- Enumerate the selected BBF lines so the first is the removed parent
edge, and each subsequent line has its other endpoint among the preceding
vertices. This keeps the indices of the original black and white slots. -/
theorem wardTwoRootHistory_order {n q : ℕ}
    (S : Finset (ForestPair (Fin (n+2)))) (hS : S ∈ wickSpanningTrees)
    (b w : Fin q → Fin (n+2)) (H : JetKernelOneStepCompatibleHistories S.toList b w)
    (v : Fin (n+2)) (hv : v ≠ 0) :
    ∃ (e : Fin (n+2) ≃ Fin (n+2)) (p : ∀ i : Fin n, Fin (i.val+2))
      (order : Fin (n+1) ≃ Fin S.toList.length),
      e 0 = 0 ∧ e 1 = v ∧
      (order 0 = jetKernelOneStepParentLineIndex S hS 0 ⟨v,hv⟩) ∧
      ∀ i : Fin n,
        s(b (jetKernelOneStepHistoryBlackEmbedding H.val (order i.succ)),
          w (jetKernelOneStepHistoryWhiteEmbedding H.val (order i.succ))) =
        s(e i.succ.succ, e ((p i).castLE (by omega))) := by
  let G := firstTreeWickGraph S
  let hG := (wickSpanningTrees_isTree hS).connected
  let parent := renormalizedAnchorParent G hG (0 : Fin (n+2))
  let rank (u : Fin (n+2)) := if u = 0 then 0 else if u = v then 1 else 2 + G.dist u 0
  have hr₀ : rank 0 = 0 := by simp [rank]
  have hrv : rank v = 1 := by simp [rank, hv]
  have hr (u : Fin (n+2)) (hu : u ≠ 0) (huv : u ≠ v) : rank u = 2 + G.dist u 0 := by
    simp [rank, hu, huv]
  obtain ⟨e, he₀, he⟩ := firstTreeRank_rooted_enumeration (n+1) rank hr₀ (by
    intro u hu
    by_cases huv : u = v
    · rw [huv, hrv]; omega
    · rw [hr u hu huv]; omega)
  have he₁ : e 1 = v := by
    by_contra h
    have h₀ : e 1 ≠ 0 := by
      rw [← he₀]
      intro hEq
      have hVal := congrArg Fin.val (e.injective hEq)
      simp only [Fin.val_one, Fin.val_zero] at hVal
      omega
    have hlt : rank (e (e.symm v)) < rank (e 1) := by
      rw [Equiv.apply_symm_apply, hrv, hr _ h₀ h]
      omega
    have hIndex := he (e.symm v) 1 hlt
    have hIndex₀ : e.symm v = 0 := by
      apply Fin.ext
      exact Nat.lt_one_iff.mp (by simpa only [Fin.lt_def, Fin.val_one] using hIndex)
    exact hv (by simpa only [Equiv.apply_symm_apply, he₀] using congrArg e hIndex₀)
  have hne (u : Fin (n+2)) : u ≠ 0 ↔ e u ≠ 0 := by
    constructor
    · intro hu hEq
      exact hu (e.injective (hEq.trans he₀.symm))
    · intro hu hEq
      exact hu ((congrArg e hEq).trans he₀)
  let e' : {i : Fin (n+2) // i ≠ 0} ≃ {i : Fin (n+2) // i ≠ 0} :=
    Equiv.subtypeEquiv e hne
  let order := ((finSuccAboveEquiv (0 : Fin (n+2))).trans e').trans
    (jetKernelOneStepParentLineIndex S hS 0)
  let child (i : Fin n) : {u : Fin (n+2) // u ≠ 0} :=
    ⟨e i.succ.succ, (hne _).mp (Fin.succ_ne_zero _)⟩
  have hBefore (i : Fin n) : (e.symm (parent (child i))).val < i.val + 2 := by
    have hcv : (child i).val ≠ v := by
      change e i.succ.succ ≠ v
      rw [← he₁]
      intro h
      have hh := congrArg Fin.val (e.injective h)
      simp only [Fin.val_succ, Fin.val_one] at hh
      omega
    have hRank := renormalizedAnchorParent_decreases G hG 0 (child i)
    have hlt : rank (parent (child i)) < rank (child i).val := by
      rw [hr _ (child i).property hcv]
      by_cases h₀ : parent (child i) = 0
      · rw [h₀, hr₀]; omega
      · by_cases h₁ : parent (child i) = v
        · rw [h₁, hrv]; omega
        · rw [hr _ h₀ h₁]; exact Nat.add_lt_add_left hRank 2
    have hIndex := he (e.symm (parent (child i))) i.succ.succ (by
      rw [Equiv.apply_symm_apply]
      exact hlt)
    simpa only [Fin.lt_def, Fin.val_succ, Nat.add_assoc] using hIndex
  let p (i : Fin n) : Fin (i.val+2) := ⟨_, hBefore i⟩
  refine ⟨e, p, order, he₀, he₁, ?_, ?_⟩
  · apply congrArg (jetKernelOneStepParentLineIndex S hS 0)
    apply Subtype.ext
    change e ((0 : Fin (n+2)).succAbove 0) = v
    rw [Fin.succAbove_zero]
    exact he₁
  · intro i
    have ho : order i.succ = jetKernelOneStepParentLineIndex S hS 0 (child i) := by
      apply congrArg (jetKernelOneStepParentLineIndex S hS 0)
      apply Subtype.ext
      change e ((0 : Fin (n+2)).succAbove i.succ) = e i.succ.succ
      rw [Fin.succAbove_zero]
    rw [ho]
    have h := jetKernelOneStep_parent_line_endpoints S hS 0 b w H (child i)
    have hp : e ((p i).castLE (by omega : i.val+2 ≤ n+2)) = parent (child i) :=
      e.apply_symm_apply _
    exact h.trans (by rw [hp]; rfl)

end TiltedIsing.Impl.RG.Weak51.WardMerger
