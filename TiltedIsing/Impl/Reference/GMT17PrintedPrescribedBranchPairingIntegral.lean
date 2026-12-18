-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchCrossingProduct
import Mathlib.Tactic

/-! # Routed Fourier integral of the point covariance product -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory

private theorem positive_allowedModes_neg {J : ℕ} (hJ : 1 ≤ J) {p : Momentum}
    (hp : p ∈ allowedModes J) : -p ∈ allowedModes J := by
  rcases J with _ | J
  · omega
  · change GMT17NativeShell.cutoff (J + 1) (-p) ≠ 0
    change GMT17NativeShell.cutoff (J + 1) p ≠ 0 at hp
    simpa only [GMT17NativeShell.cutoff, TiltedIsing.Impl.RG.momentumNorm,
      Prod.fst_neg, Prod.snd_neg, neg_sq] using hp

/-- The incoming momenta other than the distinguished crossing line.
A fast line contributes one variable with opposite signs at its two
endpoints. A retained leg inherits its prescribed outgoing momentum. -/
@[expose] def printedBranchIncomingMomenta {n m l : ℕ} (left right : Fin m → Bool)
    (route : Fin n ≃ ({e : Fin m // left e} ⊕ ({e : Fin m // right e} ⊕ Fin l)))
    (slow : Fin l → Momentum) (k : FreeMomenta m) : FreeMomenta n :=
  fun i => Sum.elim (fun e => k e.val) (Sum.elim (fun e => -k e.val) slow) (route i)

private theorem printedBranchIncomingMomenta_sum {n m l : ℕ} (left right : Fin m → Bool)
    (route : Fin n ≃ ({e : Fin m // left e} ⊕ ({e : Fin m // right e} ⊕ Fin l)))
    (slow : Fin l → Momentum) (k : FreeMomenta m) :
    (∑ i, printedBranchIncomingMomenta left right route slow k i) =
      (∑ i, slow i) + ∑ e, ((if left e then k e else 0) - (if right e then k e else 0)) := by
  let f : ({e : Fin m // left e} ⊕ ({e : Fin m // right e} ⊕ Fin l)) → Momentum :=
    Sum.elim (fun e => k e.val) (Sum.elim (fun e => -k e.val) slow)
  change (∑ i, f (route i)) = _
  have he : (∑ i, f (route i)) = ∑ j, f j :=
    Fintype.sum_equiv route (f ∘ route) f (fun _ => rfl)
  rw [he]
  simp only [f, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib]
  have hside (side : Fin m → Bool) :
      (∑ e : {e : Fin m // side e}, k e.val) = ∑ e, if side e then k e else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter fun e => side e)
      (fun e => by simp) k).symm
  rw [hside left, hside right]
  abel

private theorem printedBranchIncomingMomenta_measurable {n m l : ℕ} (left right : Fin m → Bool)
    (route : Fin n ≃ ({e : Fin m // left e} ⊕ ({e : Fin m // right e} ⊕ Fin l)))
    (slow : Fin l → Momentum) :
    Measurable (printedBranchIncomingMomenta left right route slow) := by
  apply Measurable.of_eval
  intro i
  unfold printedBranchIncomingMomenta
  rcases route i with e | (e | t)
  · exact measurable_pi_apply e.val
  · exact (measurable_pi_apply e.val).neg
  · exact measurable_const

/-- The translation sum of one fixed product of actual same-flavour
dressed covariances, with its original signs and retained leg phases
carried by a constant factor. The routing covers every incoming slot
other than the crossing endpoint. Every surviving incoming tuple lies
on the conserving support of the receiving shell. -/
theorem printedBranchPairingProduct_hasSum_on_conservingSupport
    {n m l J : ℕ} (hJ : 1 ≤ J) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (c : Fin (n + 1) → Fin 4) (u U : Position)
    (a b : Fin m → Position) (γ : Fin m → Fin 4)
    (left right : Fin m → Bool)
    (route : Fin n ≃ ({e : Fin m // left e} ⊕ ({e : Fin m // right e} ⊕ Fin l)))
    (slow : Fin l → Momentum) (hSlow : ∀ i, slow i ∈ allowedModes J) (sign : ℂ) :
    let B : ℂ := (((2 * Real.pi : ℝ) : ℂ) ^ 2)⁻¹
    let g (e : Fin m) := printedPreparedFastPacket J hJ z hz (γ e)
    let P := printedBranchIncomingMomenta left right route slow
    let K (k : FreeMomenta m) := torusConservingMomenta c (P k)
    let F (k : FreeMomenta m) :=
      (positionCharacter (-(K k 0)) (u - U) *
        (printedPreparedFastPacket J hJ z hz (c 0)).density (K k 0) *
        ∏ e, (positionCharacter (-(k e)) (a e - b e) * (B * (g e).density (k e)))) * sign
    HasSum (fun x : Position =>
      (dressedLine J z (x + u, c 0) (U, c 0) *
        (((∏ i, fermiPhase (c i) x) * positionCharacter (-(∑ i, slow i)) x) *
          ∏ e, dressedLine J z (a e + (if left e then x else 0), γ e)
            (b e + (if right e then x else 0), γ e))) * sign)
      (∫ k, F k) ∧ Integrable F ∧
      ∀ k, F k ≠ 0 → ∀ i, K k i ∈ allowedModes J := by
  intro B g P K F
  have hs (k : FreeMomenta m) (hk : ∀ e, (g e).density (k e) ≠ 0) :
      ∀ i, P k i ∈ allowedModes J := by
    intro i
    dsimp only [P, printedBranchIncomingMomenta]
    rcases route i with e | (e | t)
    · exact (g e.val).supported (hk e.val)
    · exact positive_allowedModes_neg hJ ((g e.val).supported (hk e.val))
    · exact hSlow t
  obtain ⟨ht, hI, hSupport⟩ := printedBranchCrossingProduct_hasSum_on_conservingSupport hJ z hz c u U
    g (fun e => a e - b e) left right (∑ i, slow i) P
    (printedBranchIncomingMomenta_measurable left right route slow)
    (printedBranchIncomingMomenta_sum left right route slow) hs
  refine ⟨?_, hI.mul_const sign, ?_⟩
  · rw [show (∫ k, F k) = _ from integral_mul_const sign _]
    refine (ht.mul_right sign).congr_fun fun x => ?_
    congr 2
    apply congrArg (((∏ i, fermiPhase (c i) x) * positionCharacter (-(∑ i, slow i)) x) * ·)
    apply Finset.prod_congr rfl
    intro e _
    have he :
        (a e + (if left e then x else 0)) - (b e + (if right e then x else 0)) =
          (a e - b e) + ((if left e then x else 0) - (if right e then x else 0)) := by abel
    rw [show dressedLine J z (a e + (if left e then x else 0), γ e)
        (b e + (if right e then x else 0), γ e) =
        packetAt (g e) ((a e + (if left e then x else 0)) - (b e + (if right e then x else 0)))
      from (printedPreparedFastPacket_at J hJ z hz (γ e) _ _).symm, he]
  · intro k hk
    exact hSupport k (fun h => hk ((congrArg (· * sign) h).trans (zero_mul sign)))

end TiltedIsing.Impl.Reference.GMT17Printed
