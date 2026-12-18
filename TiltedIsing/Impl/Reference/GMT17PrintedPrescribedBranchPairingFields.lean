-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchPairingIntegral
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchor
import Mathlib.Tactic

/-! # Separate the incoming field phases from the pairing density -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory

private theorem branch_character_neg_position (p : Momentum) (u : Position) :
    positionCharacter p (-u) = positionCharacter (-p) u := by
  simp [positionCharacter]

private theorem branch_product_subtype {m : ℕ} (side : Fin m → Bool) (f : Fin m → ℂ) :
    (∏ e : {e : Fin m // side e}, f e.val) = ∏ e, if side e then f e else 1 := by
  rw [← Finset.prod_filter]
  exact (Finset.prod_subtype (Finset.univ.filter fun e => side e) (fun e => by simp) f).symm

/-- After the receiving translation is summed, the point positions of
the entire incoming child appear only in their individual Fourier
characters. The remaining density, including the sibling positions and
the pairing sign, is independent of every point position of this child.
The distinguished fast leg is the first incoming slot. -/
theorem printedBranchPairingFields_hasSum_on_conservingSupport
    {n m l J : ℕ} (hJ : 1 ≤ J) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (c : Fin (n + 1) → Fin 4) (U : Position)
    (a b : Fin m → Position) (γ : Fin m → Fin 4) (left right : Fin m → Bool)
    (route : Fin n ≃ ({e : Fin m // left e} ⊕ ({e : Fin m // right e} ⊕ Fin l)))
    (slow : Fin l → Momentum) (hSlow : ∀ i, slow i ∈ allowedModes J) (sign : ℂ) :
    let P := printedBranchIncomingMomenta left right route slow
    let K (k : FreeMomenta m) := torusConservingMomenta c (P k)
    let L (u : Fin (n + 1) → Position) (e : Fin m) :=
      if h : left e then u (route.symm (.inl ⟨e, h⟩)).succ else a e
    let R (u : Fin (n + 1) → Position) (e : Fin m) :=
      if h : right e then u (route.symm (.inr (.inl ⟨e, h⟩))).succ else b e
    let S (u : Fin (n + 1) → Position) (i : Fin l) := u (route.symm (.inr (.inr i))).succ
    ∃ F : FreeMomenta m → ℂ, Integrable F ∧
      (∀ k, F k ≠ 0 → ∀ i, K k i ∈ allowedModes J) ∧
      ∀ u : Fin (n + 1) → Position,
        HasSum (fun x : Position =>
          (dressedLine J z (x + u 0, c 0) (U, c 0) *
            (((∏ i, fermiPhase (c i) x) * positionCharacter (-(∑ i, slow i)) x) *
              ∏ e, dressedLine J z (L u e + (if left e then x else 0), γ e)
                (R u e + (if right e then x else 0), γ e))) *
              ((∏ i, positionCharacter (-(slow i)) (S u i)) * sign))
          (∫ k, (∏ i, positionCharacter (-(K k i)) (u i)) * F k) := by
  classical
  intro P K L R S
  let B : ℂ := (((2 * Real.pi : ℝ) : ℂ) ^ 2)⁻¹
  let g (e : Fin m) := printedPreparedFastPacket J hJ z hz (γ e)
  let F (u : Fin (n + 1) → Position) (k : FreeMomenta m) :=
    (positionCharacter (-(K k 0)) (u 0 - U) *
      (printedPreparedFastPacket J hJ z hz (c 0)).density (K k 0) *
        ∏ e, positionCharacter (-(k e)) (L u e - R u e) * (B * (g e).density (k e))) *
      ((∏ i, positionCharacter (-(slow i)) (S u i)) * sign)
  have heart (u : Fin (n + 1) → Position) :=
    printedBranchPairingProduct_hasSum_on_conservingSupport hJ z hz c (u 0) U (L u) (R u) γ
      left right route slow hSlow ((∏ i, positionCharacter (-(slow i)) (S u i)) * sign)
  have h0 := heart 0
  refine ⟨F 0, h0.2.1, h0.2.2, fun u => ?_⟩
  have hPhase (k : FreeMomenta m) :
      (∏ i : Fin n, positionCharacter (-(P k i)) (u i.succ)) =
        ((∏ e, if h : left e then positionCharacter (-(k e))
            (u (route.symm (.inl ⟨e, h⟩)).succ) else 1) *
          ∏ e, if h : right e then positionCharacter (k e)
            (u (route.symm (.inr (.inl ⟨e, h⟩))).succ) else 1) *
          ∏ i, positionCharacter (-(slow i)) (S u i) := by
    let W (i : Fin n) := positionCharacter (-(P k i)) (u i.succ)
    have h : (∏ i, positionCharacter (-(P k i)) (u i.succ)) = ∏ j, W (route.symm j) :=
      Fintype.prod_equiv route W (W ∘ route.symm) (fun i => by simp)
    rw [h, Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [W, P, printedBranchIncomingMomenta,
      Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, neg_neg, S]
    have hh (side : Fin m → Bool) (f : ∀ e, side e → ℂ) :
        (∏ e : {e // side e}, f e.val e.property) = ∏ e, if h : side e then f e h else 1 := by
      calc
        _ = ∏ e : {e // side e}, (if h : side e then f e.val h else 1) :=
          Finset.prod_congr rfl (fun e _ => (dite_eq_left e.property).symm)
        _ = ∏ e, if side e then (if h : side e then f e h else 1) else 1 :=
          branch_product_subtype side (fun e => if h : side e then f e h else 1)
        _ = _ := Finset.prod_congr rfl fun e _ => by by_cases he : side e <;> simp [he]
    rw [hh left (fun e h => positionCharacter (-(k e)) (u (route.symm (.inl ⟨e, h⟩)).succ)),
      hh right (fun e h => positionCharacter (k e) (u (route.symm (.inr (.inl ⟨e, h⟩))).succ))]
    ac_rfl
  have hL (k : FreeMomenta m) (e : Fin m) :
      positionCharacter (-(k e)) (L u e) =
        (if h : left e then positionCharacter (-(k e))
          (u (route.symm (.inl ⟨e, h⟩)).succ) else 1) *
          positionCharacter (-(k e)) (L 0 e) := by
    by_cases h : left e <;> simp [L, h, positionCharacter]
  have hR (k : FreeMomenta m) (e : Fin m) :
      positionCharacter (k e) (R u e) =
        (if h : right e then positionCharacter (k e)
          (u (route.symm (.inr (.inl ⟨e, h⟩))).succ) else 1) *
          positionCharacter (k e) (R 0 e) := by
    by_cases h : right e <;> simp [R, h, positionCharacter]
  have hs (k : FreeMomenta m) :
      F u k = (∏ i, positionCharacter (-(K k i)) (u i)) * F 0 k := by
    rw [Fin.prod_univ_succ]
    change _ = (positionCharacter (-(K k 0)) (u 0) *
      ∏ i : Fin n, positionCharacter (-(P k i)) (u i.succ)) * F 0 k
    rw [hPhase]
    have hzero (p : Momentum) : positionCharacter p (0 : Position) = 1 := by simp [positionCharacter]
    have hS0 (i : Fin l) : S 0 i = 0 := rfl
    simp only [F, sub_eq_add_neg, preparedParent_positionCharacter_add_site, branch_character_neg_position,
      neg_neg, hL, hR, Pi.zero_apply, hS0, hzero, Finset.prod_const_one, one_mul, Finset.prod_mul_distrib]
    ring
  have hi : (∫ k, F u k) = ∫ k, (∏ i, positionCharacter (-(K k i)) (u i)) * F 0 k :=
    integral_congr_ae (ae_of_all _ hs)
  exact hi ▸ (heart u).1

end TiltedIsing.Impl.Reference.GMT17Printed
