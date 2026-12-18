-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopContourAverage
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSignedWords
import Mathlib.Tactic

/-! # Expand the restored anchored bare determinants before averaging

Each vertex picks a contour-site permutation. Its distinguished
occurrence fixes the translation, so the product of determinant
terms is supported precisely on a tuple of translated words.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical

/-- One bare contour kernel with all of its input phases restored,
with the activity factor left outside. -/
noncomputable def planeTopRestoredBareContour {n : ℕ} (offset : Fin n → Position)
    (root : Fin n) (w : Fin n → Leg) : ℂ :=
  (∑ i : Fin n, planeBareWordKernel
    (fun j => (w root).1 - offset i + offset j) w) *
    ∏ j, fermiPhase (w j).2 (w j).1

/-- The determinant expansion for a tuple of fixed contours, on the
actual restored word and the selected output embedding. -/
theorem planeTopContourTerm_eq_determinants {s m : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (offset : PlaneSlot degree → Position)
    (hinj : ∀ i, Function.Injective (fun b => offset ⟨i, b⟩))
    (weight : (Fin (2 * (m + 1)) → Leg) → ℂ)
    (q : PlaneTopContourDatum degree m) :
    let w := planeTopContourOutput q
    let D := planeTopContourWick q
    weight w * (planeExternalSign D * planeConnectedPfaffian C D w) *
      (∏ i, planeTopRestoredBareContour (fun b => offset ⟨i, b⟩) 0 (fun b => q.1 ⟨i, b⟩)) =
    (∏ i, ((2 * (degree i + 1)).factorial : ℂ)⁻¹) *
      ∑ σ, planeTopContourTerm C offset weight σ q := by
  intro w D
  let T (i : Fin (s + 1)) (σ : Equiv.Perm (Fin (2 * (degree i + 1)))) : ℂ :=
    if ∀ j, (q.1 ⟨i, 0⟩).1 - offset ⟨i, σ 0⟩ + offset ⟨i, σ j⟩ = (q.1 ⟨i, j⟩).1 then
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ j, constantSiteVector (q.1 ⟨i, j⟩).1 (q.1 ⟨i, j⟩).2
    else 0
  let A := weight w * (planeExternalSign D * planeConnectedPfaffian C D w)
  have hlocal (i : Fin (s + 1)) :
      planeTopRestoredBareContour (fun b => offset ⟨i, b⟩) 0 (fun b => q.1 ⟨i, b⟩) =
        ((2 * (degree i + 1)).factorial : ℂ)⁻¹ * ∑ σ, T i σ :=
    by
      simpa only [planeTopRestoredBareContour, T] using
        planeTopBareWord_anchored_signed (fun b => offset ⟨i, b⟩) (hinj i)
          (fun b => q.1 ⟨i, b⟩) 0
  have hT (σ : ∀ i, Equiv.Perm (Fin (2 * (degree i + 1)))) :
      A * ∏ i, T i (σ i) = planeTopContourTerm C offset weight σ q := by
    let p := Equiv.sigmaCongrRight σ
    let P (i : Fin (s + 1)) := ∀ j, (q.1 ⟨i, 0⟩).1 - offset ⟨i, σ i 0⟩ +
      offset ⟨i, σ i j⟩ = (q.1 ⟨i, j⟩).1
    have hsupport : (∀ i, P i) ↔
        ∃ a : Fin (s + 1) → Position, ∀ b, (q.1 b).1 = a b.1 + offset (p b) := by
      constructor
      · intro h
        exact ⟨fun i => (q.1 ⟨i, 0⟩).1 - offset ⟨i, σ i 0⟩,
          fun ⟨i, j⟩ => (h i j).symm⟩
      · rintro ⟨a, ha⟩ i j
        have hi := ha ⟨i, 0⟩
        have hj := ha ⟨i, j⟩
        change (q.1 ⟨i, 0⟩).1 = a i + offset ⟨i, σ i 0⟩ at hi
        change (q.1 ⟨i, j⟩).1 = a i + offset ⟨i, σ i j⟩ at hj
        rw [hi, add_sub_cancel_right, hj]
    dsimp only [planeTopContourTerm]
    rw [← hsupport]
    by_cases h : ∀ i, P i
    · have hterm (i : Fin (s + 1)) : T i (σ i) =
          ((Equiv.Perm.sign (σ i) : ℤ) : ℂ) *
            ∏ j, constantSiteVector (q.1 ⟨i, j⟩).1 (q.1 ⟨i, j⟩).2 :=
        ite_eq_left (h i)
      simp only [ite_eq_left h, hterm, Finset.prod_mul_distrib]
      rw [Fintype.prod_sigma]
      dsimp only [A, w, D]
      ring
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ i)]
      · rw [mul_zero]
      · exact ite_eq_right hi
  change A * (∏ i, _) = _
  simp_rw [hlocal]
  rw [Finset.prod_mul_distrib, Fintype.prod_sum, mul_left_comm, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun σ _ => hT σ)

/-- After summing the full restored words, the determinant expansions
reduce to the sum of the terms in the original contour order. -/
theorem planeTopRestoredBareContour_tsum_of_summable {s m : ℕ} {degree : Fin (s + 1) → ℕ}
    (C : Leg → Leg → ℂ) (hskew : ∀ a b, C a b = -C b a)
    (offset : PlaneSlot degree → Position)
    (hinj : ∀ i, Function.Injective (fun b => offset ⟨i, b⟩))
    (weight : (Fin (2 * (m + 1)) → Leg) → ℂ)
    (hs : Summable (fun q : PlaneTopContourDatum degree m =>
      planeTopContourTerm C offset weight (fun _ => 1) q)) :
    (∑' q : PlaneTopContourDatum degree m,
      let w := planeTopContourOutput q
      let D := planeTopContourWick q
      weight w * (planeExternalSign D * planeConnectedPfaffian C D w) *
        (∏ i, planeTopRestoredBareContour (fun b => offset ⟨i, b⟩) 0 (fun b => q.1 ⟨i, b⟩))) =
      ∑' q : PlaneTopContourDatum degree m, planeTopContourTerm C offset weight (fun _ => 1) q := by
  simp_rw [planeTopContourTerm_eq_determinants C offset hinj weight, tsum_mul_left]
  exact planeTopContourAverage_of_summable C hskew offset weight hs

end TiltedIsing.Impl.Reference.GMT17Native
