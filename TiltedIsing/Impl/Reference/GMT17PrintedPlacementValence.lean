-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTreeValue
import Mathlib.Tactic

/-! # Fixed-tree valence through contraction and preparation -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem remainderAt_mem_degree {d : ℕ} {c : ℂ}
    {w : Fin (2 * (d + 1)) → Leg} {M : Σ k : ℕ, PlaneGroupedMonomial k}
    (hm : M ∈ remainderAt d c w) : M.1 = d := by
  rcases d with _ | _ | d
  · obtain rfl := List.mem_singleton.mp hm
    rfl
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    rfl
  · obtain rfl := List.mem_singleton.mp hm
    rfl

/-- The exact remainder and scalar rescaling preserve valence at every
term of (6.58), p. 58. -/
theorem prepareWord_mem_degree {z : ℝ} {M N : Σ d : ℕ, PlaneGroupedMonomial d}
    (h : N ∈ prepareWord z M) : N.1 = M.1 := by
  obtain ⟨d, M⟩ := M
  rcases d with _ | _ | d
  · obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp h
    exact remainderAt_mem_degree hw
  · obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp h
    exact remainderAt_mem_degree hw
  · obtain rfl := List.mem_singleton.mp h
    rfl

private theorem contractFastWords_mem_valence_le {s : ℕ} {j : ℕ} {z : ℝ}
    {M : Fin (s + 1) → (Σ d : ℕ, PlaneGroupedMonomial d)}
    {N : Σ d : ℕ, PlaneGroupedMonomial d} (h : N ∈ contractFastWords j z M) :
    N.1 + 1 ≤ ∑ i, ((M i).1 + 1) := by
  classical
  unfold contractFastWords at h
  obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp h
  obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hd
  dsimp only at he
  split at he
  · cases he
  · obtain rfl := Option.some.inj he
    exact d.isLt

private theorem contractChildren_mem_valence_le {s j : ℕ} {z : ℝ}
    {P : Fin (s + 1) → TreeWords} {B : Fin (s + 1) → ℕ}
    (hP : ∀ i M, M ∈ P i → M.1 + 1 ≤ B i)
    {N : Σ d : ℕ, PlaneGroupedMonomial d} (hN : N ∈ contractChildren j z P) :
    N.1 + 1 ≤ ∑ i, B i := by
  classical
  rw [contractChildren, List.mem_append] at hN
  rcases hN with hc | hf
  · by_cases hs : s = 0
    · subst s
      exact (hP 0 N (by simpa only [ite_true] using hc)).trans
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0))
    · simp [hs] at hc
  · unfold contractFastChildren at hf
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hf
    exact (contractFastWords_mem_valence_le hk).trans
      (Finset.sum_le_sum fun i _ => hP i _ (List.get_mem _ _))

/-- Half the number of legs at all bare and local endpoints of a fixed
tree. This bounds the half-valence of every surviving word all the way
to the root of (6.58), p. 58. -/
def ShellTree.valenceCap : (j : ℕ) → ShellTree j → ℕ
  | 0, ⟨_, children⟩ => ∑ i, ((children i).degree + 1)
  | j + 1, .inl τ => valenceCap j τ
  | j + 1, .inr ⟨_, children⟩ => ∑ i,
      match children i with
      | .inl _ => 2
      | .inr τ => valenceCap j τ

theorem ShellTree.words_mem_valence_le (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (τ : ShellTree j) (x : Position) (p : τ.Positions j)
    (M : Σ d : ℕ, PlaneGroupedMonomial d) (h : M ∈ τ.words a j s x p) :
    M.1 + 1 ≤ τ.valenceCap j := by
  induction j generalizing x M with
  | zero =>
    obtain ⟨k, children⟩ := τ
    rw [ShellTree.words] at h
    apply contractChildren_mem_valence_le (B := fun i => (children i).degree + 1) _ h
    intro i
    refine Fin.cases ?_ (fun l => ?_) i <;>
      intro N hN <;> obtain rfl := List.mem_singleton.mp hN <;> exact le_rfl
  | succ j ih =>
    rcases τ with τ | ⟨k, children⟩
    · rw [ShellTree.words] at h
      have hh := contractChildren_mem_valence_le (s := 0) (B := fun _ => τ.valenceCap j)
        (fun i N hN => ?_) h
      · have he : (∑ _i : Fin (0 + 1), τ.valenceCap j) = τ.valenceCap j := by
          change (∑ _i : Fin 1, τ.valenceCap j) = _
          rw [Fin.sum_univ_one]
        rw [he] at hh
        exact hh
      obtain ⟨L, hL, hN⟩ := List.mem_flatMap.mp hN
      rw [prepareWord_mem_degree hN]
      exact ih (s ∘ Fin.castSucc) τ x p L hL
    · simp only [ShellTree.words, placedChildren] at h
      let P := fun c : Unit ⊕ ShellTree j => match c with
        | .inl _ => Unit
        | .inr τ => τ.Positions j
      let cap := fun c : Unit ⊕ ShellTree j => match c with
        | .inl _ => 2
        | .inr τ => τ.valenceCap j
      have hon (c : Unit ⊕ ShellTree j) (y : Position) (p : P c)
          (L : Σ d : ℕ, PlaneGroupedMonomial d)
          (hL : L ∈ ((match (motive := (e : Unit ⊕ ShellTree j) → Position → P e → TreeWords) c with
            | .inl _ => fun y _ => localWord (s (Fin.last _)).1 y
            | .inr τ => fun y v => (τ.words a j (s ∘ Fin.castSucc) y v).flatMap
                (prepareWord (s (Fin.last _)).2)) y p)) : L.1 + 1 ≤ cap c := by
        cases c with
        | inl =>
          obtain rfl := List.mem_singleton.mp hL
          exact le_rfl
        | inr τ =>
          obtain ⟨N, hN, hh⟩ := List.mem_flatMap.mp hL
          rw [prepareWord_mem_degree hh]
          exact ih (s ∘ Fin.castSucc) τ y p N hN
      apply contractChildren_mem_valence_le (B := fun i => cap (children i)) _ h
      intro i
      refine Fin.cases ?_ (fun l => ?_) i
      · exact hon (children 0) x p.1
      · exact hon (children l.succ) (x + (p.2 l).1) (p.2 l).2

end TiltedIsing.Impl.Reference.GMT17Printed
