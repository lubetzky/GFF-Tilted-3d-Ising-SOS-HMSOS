-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparation
import Mathlib.Tactic

/-! # Signed printed words in the folded Fourier coordinates -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native BigOperators

/-- The fast part of a printed vertex, with its line specified separately.
The retained slots are ordered before the partition-masked Pfaffian is
evaluated. This retains both the external sign and the vertex factorial of
GMT17 (6.52), p. 54, and (6.58)–(6.59), pp. 58–59. -/
noncomputable def foldedFastWords (C : Leg → Leg → ℂ) {s : ℕ}
    (M : Fin (s + 1) → (Σ d : ℕ, PlaneGroupedMonomial d)) : TreeWords := by
  classical
  let degree := fun i => (M i).1
  let field := fun b : PlaneSlot degree => (M b.1).2.field b.2
  let bound := ∑ i, (degree i + 1)
  exact (List.finRange bound).flatMap fun (d : Fin bound) =>
    let choices := (Finset.univ : Finset (Fin (2 * (d.val + 1)) ↪ PlaneSlot degree)).filter
      fun e => StrictMono fun i => (planeSlots degree).idxOf (e i)
    choices.toList.filterMap fun e =>
      let D : PlaneWickDatum (s + 1) d.val := ⟨degree, e, fun _ => (0, 0)⟩
      let fast := planeInternalSlots D
      if fast.isEmpty then none else
        some ⟨d.val, ⟨((s + 1).factorial : ℂ)⁻¹ * planeExternalSign D *
          planeGroupedConnectedPfaffian C Sigma.fst fast field *
            (∏ i, (M i).2.weight), field ∘ D.external⟩⟩

/-- The separate line parameter is specialized to the Fourier-folded
line on the incoming ratio. Equality is at the signed word level. -/
theorem foldedFastWords_eq_contractFastWords (j : ℕ) {z : ℝ} (hz : ‖(z : ℂ)‖ < 1)
    {s : ℕ} (M : Fin (s + 1) → (Σ d : ℕ, PlaneGroupedMonomial d)) :
    foldedFastWords (chartNativeFourierLine j (z : ℂ)) M = contractFastWords j z M := by
  rw [chartNativeFourierLine_eq_of_norm_lt_one _ hz]
  rfl

/-- Apply the signed folded vertex to the entire polynomial of each
child, including the unary all-slow contribution when present. -/
noncomputable def foldedChildren (C : Leg → Leg → ℂ) {s : ℕ}
    (P : Fin (s + 1) → TreeWords) : TreeWords := by
  classical
  exact (if s = 0 then P 0 else []) ++
    (Finset.univ : Finset (∀ i, Fin (P i).length)).toList.flatMap fun k =>
      foldedFastWords C (fun i => (P i).get (k i))

theorem foldedChildren_eq_contractChildren (j : ℕ) {z : ℝ} (hz : ‖(z : ℂ)‖ < 1)
    {s : ℕ} (P : Fin (s + 1) → TreeWords) :
    foldedChildren (chartNativeFourierLine j (z : ℂ)) P = contractChildren j z P := by
  simp only [foldedChildren, contractChildren, contractFastChildren,
    foldedFastWords_eq_contractFastWords _ hz]

/-- Place the signed child polynomials at their decoded positions. -/
noncomputable def placedFoldedChildren {s : ℕ} {P : Fin (s + 1) → Type}
    (C : Leg → Leg → ℂ) (x : Position) (p : ChildPositions P)
    (child : ∀ i, Position → P i → TreeWords) : TreeWords :=
  foldedChildren C (Fin.cases (child 0 x p.1)
    (fun i => child i.succ (x + (p.2 i).1) (p.2 i).2))

theorem placedFoldedChildren_eq_placedChildren {s : ℕ} {P : Fin (s + 1) → Type}
    (j : ℕ) {z : ℝ} (hz : ‖(z : ℂ)‖ < 1) (x : Position) (p : ChildPositions P)
    (child : ∀ i, Position → P i → TreeWords) :
    placedFoldedChildren (chartNativeFourierLine j z) x p child = placedChildren j z x p child :=
  foldedChildren_eq_contractChildren j hz _

/-- The signed printed recursion with Fourier-folded lines. An inherited
child undergoes the exact quartic telescope or kinetic remainder and
the incoming field rescaling. Each local child remains at its own
physical position, including the other sublattice. -/
noncomputable def ShellTree.foldedWords (a : ℝ) :
    (j : ℕ) → ShellHistory j → (τ : ShellTree j) → Position → τ.Positions j → TreeWords
  | 0, s, ⟨k, children⟩, x, p =>
    placedFoldedChildren (P := fun _ : Fin (k + 1) => Unit)
      (chartNativeFourierLine 0 (s 0).2) x p (fun i y _ => (children i).words a y)
  | j + 1, s, .inl τ, x, p =>
    foldedChildren (chartNativeFourierLine (j + 1) (s (Fin.last _)).2) (s := 0) fun _ =>
      (foldedWords a j (s ∘ Fin.castSucc) τ x p).flatMap (prepareWord (s (Fin.last _)).2)
  | j + 1, s, .inr ⟨k, children⟩, x, p =>
    let here := s (Fin.last _)
    let P := fun c : Unit ⊕ ShellTree j =>
      match c with
      | .inl _ => Unit
      | .inr τ => Positions j τ
    placedFoldedChildren (P := fun i : Fin (k + 2) => P (children i))
      (chartNativeFourierLine (j + 1) here.2) x p fun i =>
      match (motive := (c : Unit ⊕ ShellTree j) → Position → P c → TreeWords) children i with
      | .inl _ => fun y _ => localWord here.1 y
      | .inr τ => fun y u =>
        (foldedWords a j (s ∘ Fin.castSucc) τ y u).flatMap (prepareWord here.2)

/-- At every joint placement the two signed word lists coincide.
Each shell uses the incoming ratio at its own depth. -/
theorem ShellTree.foldedWords_eq_words (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hs : ∀ i, ‖((s i).2 : ℂ)‖ < 1)
    (τ : ShellTree j) (x : Position) (p : τ.Positions j) :
    τ.foldedWords a j s x p = τ.words a j s x p := by
  induction j generalizing x with
  | zero =>
    obtain ⟨k, children⟩ := τ
    change ChildPositions (fun _ : Fin (k + 1) => Unit) at p
    exact placedFoldedChildren_eq_placedChildren 0 (hs 0) x p
      (fun i y _ => (children i).words a y)
  | succ j ih =>
    have hprev := ih (s ∘ Fin.castSucc) (fun i => hs i.castSucc)
    rcases τ with τ | ⟨k, children⟩
    · change τ.Positions j at p
      let z := (s (Fin.last (j + 1))).2
      let prep := List.flatMap (prepareWord z)
      exact (foldedChildren_eq_contractChildren (j + 1) (hs (Fin.last _))
        (fun _ : Fin 1 => prep (τ.foldedWords a j (s ∘ Fin.castSucc) x p))).trans
        (congrArg (fun T => contractChildren (j + 1) z (fun _ : Fin 1 => prep T))
          (hprev τ x p))
    · change ChildPositions (fun i : Fin (k + 2) =>
          match children i with | .inl _ => Unit | .inr c => c.Positions j) at p
      let z := (s (Fin.last (j + 1))).2
      let w := (s (Fin.last (j + 1))).1
      let P (c : Unit ⊕ ShellTree j) : Type :=
        match c with | .inl _ => Unit | .inr τ => τ.Positions j
      let childrenAt
          (eval : (τ : ShellTree j) → Position → τ.Positions j → TreeWords)
          (i : Fin (k + 2)) : Position → P (children i) → TreeWords :=
        match (motive := (c : Unit ⊕ ShellTree j) → Position → P c → TreeWords) children i with
        | .inl _ => fun y _ => localWord w y
        | .inr τ => fun y u => (eval τ y u).flatMap (prepareWord z)
      let F := childrenAt (fun τ y u => τ.foldedWords a j (s ∘ Fin.castSucc) y u)
      let G := childrenAt (fun τ y u => τ.words a j (s ∘ Fin.castSucc) y u)
      have hFG : F = G :=
        congrArg childrenAt (funext fun τ => funext fun y => funext fun u => hprev τ y u)
      exact (placedFoldedChildren_eq_placedChildren (j + 1) (hs (Fin.last _)) x p F).trans
        (congrArg (placedChildren (j + 1) z x p) hFG)

/-- Both folded lines at the actual indices of the first two steps. -/
noncomputable def secondFoldedWords (a w z : ℝ)
    (τ : ShellTree 1) (x : Position) (p : τ.Positions 1) : TreeWords :=
  τ.foldedWords a 1 ![(bareCoordinate a, 0), (w, z)] x p

theorem secondFoldedWords_eq_words (a w z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (τ : ShellTree 1) (x : Position) (p : τ.Positions 1) :
    secondFoldedWords a w z τ x p = τ.words a 1 ![(bareCoordinate a, 0), (w, z)] x p := by
  apply ShellTree.foldedWords_eq_words
  intro i
  fin_cases i
  · change ‖((0 : ℝ) : ℂ)‖ < 1
    simp
  · exact hz

end TiltedIsing.Impl.Reference.GMT17Printed
