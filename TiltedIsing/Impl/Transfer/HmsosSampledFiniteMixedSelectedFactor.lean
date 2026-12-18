-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedSelections
import Mathlib.Tactic

/-! # The measured order with its common signed Wick factor exposed -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The signed covariance factor and the output fibre of a measured
selection. The endpoint coefficients are outside this factor, so they
can be changed without changing the Wick data (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledShell_selectedWordFactor
    (Γ : AddSubgroup (ℤ × ℤ)) {r n d : ℕ}
    (words : Fin r → List (JetLeg × Q[Γ])) (C : Matrix (Fin n) (Fin n) ℂ)
    (black : JetLeg × Q[Γ] → Bool) (b w : JetLeg × Q[Γ] → Fin n)
    (S : Finset (Fin (Fintype.card (FirstTreeInputSlot words))))
    (q : HmsosSampledShellAbsoluteWord Γ d) : ℂ :=
  let labels := firstTreeInputSlotLabel words
  let role := firstTreeChoiceRole (black ∘ labels) S
  let f := firstTreeRoleCount role .external
  if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
    let output (u : Fin f) := labels (firstTreeRoleExternalSlot role h u)
    if ∃ h' : f = 2 * (q.1.val + 1), output ∘ Fin.cast h'.symm = q.2 then
      let σ := firstTreeBalancedRoleEnum role h
      let k := firstTreeRoleCount role .fastBlack
      let v := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words) σ
      let B (i : Fin k) := b (labels (σ (Fin.castAdd f (Fin.castAdd k i))))
      let W (i : Fin k) := w (labels (σ (Fin.castAdd f (Fin.natAdd k i))))
      gaussianMarkedTreeCoefficient v id id (renormalizedExternalVectors f)
        (C.submatrix B W) (renormalizedExternalMonomial f)
    else 0
  else 0

set_option backward.isDefEq.respectTransparency false in
/-- The measured row is the sum of the same signed Wick factors times
the product of its complete incoming coefficients. The only global
factor is the connected factorial, including at unary order. -/
theorem hmsosSampledShell_orderAbsoluteRow_eq_selectedFactors
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {I : Type*} [Fintype I] {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (word : I → List (JetLeg × Q[Γ])) (c : I → ℂ)
    (black : JetLeg × Q[Γ] → Bool) (b w : JetLeg × Q[Γ] → Fin n)
    (r : ℕ) (q : HmsosSampledShellAbsoluteWord Γ d) :
    hmsosSampledShell_orderAbsoluteRow Γ C word c black b w r q =
      ∑ p : Fin (r + 1) → I, ∑ S : Finset (Fin (Fintype.card (FirstTreeInputSlot (word ∘ p)))),
        ((r + 1).factorial : ℂ)⁻¹ * (∏ i, c (p i)) *
          hmsosSampledShell_selectedWordFactor Γ (word ∘ p) C black b w S q := by
  classical
  unfold hmsosSampledShell_orderAbsoluteRow
  simp only [Finset.sum_filter, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  let P (S : Finset (Fin (Fintype.card (FirstTreeInputSlot (word ∘ p))))) :=
    let role := firstTreeChoiceRole (black ∘ firstTreeInputSlotLabel (word ∘ p)) S
    firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
  let F (S : Finset (Fin (Fintype.card (FirstTreeInputSlot (word ∘ p))))) :=
    ((r + 1).factorial : ℂ)⁻¹ * (∏ i, c (p i)) *
      hmsosSampledShell_selectedWordFactor Γ (word ∘ p) C black b w S q
  have hsum : (∑ S : {S // P S}, F S.val) = ∑ S, F S := by
    rw [← Finset.sum_subtype (p := P) (Finset.univ.filter P) (fun _ => by simp)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro S _ hS
    have hn : ¬ P S := fun h => hS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    dsimp only [P] at hn
    simp only [F, hmsosSampledShell_selectedWordFactor, dite_eq_right hn, mul_zero]
  refine Eq.trans ?_ hsum
  apply Finset.sum_congr rfl
  rintro ⟨S, h⟩ _
  simp only [F, hmsosSampledShell_selectedWordFactor, dite_eq_left h]
  split_ifs <;> simp only [mul_zero]

/-- Compare two incoming endpoint assignments on exactly the same
finite Wick data. The signed difference occurs only in the input
product. This is the finite carried term before regrouping the
absolute positions (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_orderAbsoluteRow_sub_eq_selectedFactors
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {I : Type*} [Fintype I] {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (word : I → List (JetLeg × Q[Γ])) (T P : I → ℂ)
    (black : JetLeg × Q[Γ] → Bool) (b w : JetLeg × Q[Γ] → Fin n)
    (r : ℕ) (q : HmsosSampledShellAbsoluteWord Γ d) :
    hmsosSampledShell_orderAbsoluteRow Γ C word T black b w r q -
      hmsosSampledShell_orderAbsoluteRow Γ C word P black b w r q =
      ∑ p : Fin (r + 1) → I, ∑ S : Finset (Fin (Fintype.card (FirstTreeInputSlot (word ∘ p)))),
        ((r + 1).factorial : ℂ)⁻¹ * ((∏ i, T (p i)) - ∏ i, P (p i)) *
          hmsosSampledShell_selectedWordFactor Γ (word ∘ p) C black b w S q := by
  rw [hmsosSampledShell_orderAbsoluteRow_eq_selectedFactors,
    hmsosSampledShell_orderAbsoluteRow_eq_selectedFactors, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  rw [← sub_mul, ← mul_sub]

set_option backward.isDefEq.respectTransparency false in
/-- At a retained output the measured factor is the signed cumulant
on the same balanced occurrence family. In this form the quotient
Gram rescaling and the short- and long-lift estimates apply to the
actual measured Wick data (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_selectedWordFactor_eq_cumulant_of_output
    (Γ : AddSubgroup (ℤ × ℤ)) {r n d : ℕ}
    (words : Fin (r + 1) → List (JetLeg × Q[Γ])) (C : Matrix (Fin n) (Fin n) ℂ)
    (black : JetLeg × Q[Γ] → Bool) (b w : JetLeg × Q[Γ] → Fin n)
    (S : Finset (Fin (Fintype.card (FirstTreeInputSlot words))))
    (q : HmsosSampledShellAbsoluteWord Γ d)
    (heven : ∀ i, Even (words i).length) :
    let labels := firstTreeInputSlotLabel words
    let role := firstTreeChoiceRole (black ∘ labels) S
    let f := firstTreeRoleCount role .external
    ∀ h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack,
    let output (u : Fin f) := labels (firstTreeRoleExternalSlot role h u)
    (∃ h' : f = 2 * (q.1.val + 1), output ∘ Fin.cast h'.symm = q.2) →
    let σ := firstTreeBalancedRoleEnum role h
    let k := firstTreeRoleCount role .fastBlack
    let a := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words) σ
    let B (i : Fin k) := b (labels (σ (Fin.castAdd f (Fin.castAdd k i))))
    let W (i : Fin k) := w (labels (σ (Fin.castAdd f (Fin.natAdd k i))))
    hmsosSampledShell_selectedWordFactor Γ words C black b w S q =
      renormalizedVertexCumulant a (C.submatrix B W) := by
  intro labels role f h output hout σ k a B W
  have ha (i) : Even (a.words i).length := by
    simp only [a, firstTreeOccurrenceRelabel, List.length_map]
    exact firstTreeInputWordFamily_even words heven i
  dsimp only [role, labels] at h
  dsimp only [output, labels, role, f] at hout
  unfold hmsosSampledShell_selectedWordFactor
  simp only [dite_eq_left h, ite_eq_left hout]
  exact (renormalizedVertexCumulant_eq_forest a ha (C.submatrix B W)).symm

end TiltedIsing.Impl.Transfer

end
