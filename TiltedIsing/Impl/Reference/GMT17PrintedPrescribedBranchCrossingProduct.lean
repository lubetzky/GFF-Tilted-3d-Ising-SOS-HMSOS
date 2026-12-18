-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchConservingTest
import all TiltedIsing.Impl.Reference.GMT17PrintedTopAnchoring
import Mathlib.Tactic

/-! # The other lines in the crossed child Fourier integral -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory

/-- The other covariance factors in a pairing may have either, both, or
neither endpoint in the translated child. If both endpoints move, the
two contributions of that momentum to the translation phase cancel. -/
private theorem crossing_character_at_moved_ends (p : Momentum) (u x : Position)
    (left right : Bool) :
    positionCharacter (-p)
        (u + ((if left then x else 0) - (if right then x else 0))) =
      positionCharacter (-p) u *
        positionCharacter (-((if left then p else 0) - (if right then p else 0))) x := by
  cases left <;> cases right <;> simp [positionCharacter, ← Complex.exp_add] <;> congr 1 <;> ring

/-- A fixed-valence product with one distinguished crossing line has a
conserving Fourier integral. For each remaining line, the Boolean flags
record which of its two endpoints move with the translated child. The
retained legs of the child supply the fixed outgoing momentum sum. The
remaining incoming momenta are routed by `P`, allowing a common
integration variable at the two ends of an internal line. -/
theorem printedBranchCrossingProduct_hasSum_on_conservingSupport
    {n m J : ℕ} (hJ : 1 ≤ J) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (c : Fin (n + 1) → Fin 4) (u U : Position)
    (g : Fin m → Packet J) (a : Fin m → Position)
    (left right : Fin m → Bool) (outgoing : Momentum)
    (P : FreeMomenta m → FreeMomenta n) (hP : Measurable P)
    (hMomentum : ∀ k, ∑ i, P k i =
      outgoing + ∑ e, ((if left e then k e else 0) - (if right e then k e else 0)))
    (hSupport : ∀ k, (∀ e, (g e).density (k e) ≠ 0) →
      ∀ i, P k i ∈ allowedModes J) :
    let B : ℂ := (((2 * Real.pi : ℝ) : ℂ) ^ 2)⁻¹
    let K (k : FreeMomenta m) := torusConservingMomenta c (P k)
    let b := printedPreparedFastPacket J hJ z hz (c 0)
    let F (k : FreeMomenta m) :=
      positionCharacter (-(K k 0)) (u - U) * b.density (K k 0) *
        ∏ e, (positionCharacter (-(k e)) (a e) * (B * (g e).density (k e)))
    HasSum (fun x : Position =>
      dressedLine J z (x + u, c 0) (U, c 0) *
        (((∏ i, fermiPhase (c i) x) * positionCharacter (-outgoing) x) *
          ∏ e, packetAt (g e)
            (a e + ((if left e then x else 0) - (if right e then x else 0)))))
      (∫ k, F k) ∧ Integrable F ∧
      ∀ k, F k ≠ 0 → ∀ i, K k i ∈ allowedModes J := by
  intro B K b F
  let G (e : Fin m) (p : Momentum) := positionCharacter (-p) (a e) * (B * (g e).density p)
  let W (k : FreeMomenta m) := ∏ e, G e (k e)
  have hG (e : Fin m) : Integrable (G e) := by
    have hf := (g e).integrable_inverseFourier (a e)
    exact (hf.const_mul B).congr (ae_of_all _ fun p => by dsimp only [G]; ring)
  have hW : Integrable W := Integrable.fintype_prod hG
  have hSupports (k : FreeMomenta m) (hk : W k ≠ 0) :
      ∀ i, P k i ∈ allowedModes J := by
    apply hSupport k
    intro e he
    exact hk (Finset.prod_eq_zero (Finset.mem_univ e) (by simp [G, he]))
  obtain ⟨ht, hI, hs⟩ := printedBranchDistinguishedFast_hasSum_on_conservingSupport
    hJ z hz c u U volume P hP W hW hSupports
  refine ⟨ht.congr_fun fun x => ?_, hI, hs⟩
  apply congrArg (dressedLine J z (x + u, c 0) (U, c 0) * ·)
  let v (e : Fin m) : Position := (if left e then x else 0) - (if right e then x else 0)
  let H (e : Fin m) (p : Momentum) :=
    positionCharacter (-p) (a e + v e) * (B * (g e).density p)
  have hFactor (k : FreeMomenta m) :
      ((∏ i, fermiPhase (c i) x) * ∏ i : Fin n, positionCharacter (-(P k i)) x) * W k =
        ((∏ i, fermiPhase (c i) x) * positionCharacter (-outgoing) x) *
          ∏ e, H e (k e) := by
    have hphase : (∏ i, positionCharacter (-(P k i)) x) =
        positionCharacter (-outgoing) x *
          ∏ e, positionCharacter (-((if left e then k e else 0) - (if right e then k e else 0))) x := by
      have hneg : (∑ i, -(P k i)) = -(∑ i, P k i) := Finset.sum_neg_distrib (P k)
      rw [← positionCharacter_sum_momenta, hneg, hMomentum, neg_add, positionCharacter_add_momentum]
      refine congrArg (positionCharacter (-outgoing) x * ·) ?_
      rw [← positionCharacter_sum_momenta]
      exact congrArg (fun p => positionCharacter p x) ((Finset.sum_neg_distrib _).symm)
    rw [hphase]
    simp only [H, v, crossing_character_at_moved_ends, W, G, Finset.prod_mul_distrib]
    ring
  simp_rw [hFactor, integral_const_mul]
  rw [integral_fintype_prod_volume_eq_prod H]
  apply congrArg (((∏ i, fermiPhase (c i) x) * positionCharacter (-outgoing) x) * ·)
  apply Finset.prod_congr rfl
  intro e _
  simp only [H, packetAt]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun p => by ring

end TiltedIsing.Impl.Reference.GMT17Printed
