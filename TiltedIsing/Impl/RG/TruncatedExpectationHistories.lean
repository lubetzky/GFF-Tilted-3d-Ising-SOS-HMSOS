-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationMarked
import Mathlib.Data.Fin.Embedding
import Mathlib.Tactic

/-!
# Distinct occurrence markings and complementary determinants

Source Theorem 5.10 [`thm:truncated_expectation_bound`]; the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. A history chooses a black and a white
occurrence, deletes them, and continues on the remaining occurrences. Thus
the carrier itself enforces distinct markings. After `r` contractions the
remaining covariance has exactly `q - r` rows and columns.
-/

public section

open Classical MvPolynomial
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Ordered distinct black/white occurrence markings. There are no markings
when more than `q` contractions are requested. The ordering is taken from
 a fixed ordering of the forest edges. -/
@[expose] def ContractionHistory : ℕ → ℕ → Type
  | q, r => match r with
    | 0 => Unit
    | r + 1 => match q with
      | 0 => Empty
      | q + 1 => Fin (q + 1) × Fin (q + 1) × ContractionHistory q r
termination_by structural q r => r

noncomputable instance contractionHistoryFintype (q r : ℕ) : Fintype (ContractionHistory q r) := by
  induction r generalizing q with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ r ih =>
    cases q with
    | zero => exact inferInstanceAs (Fintype Empty)
    | succ q =>
      let : Fintype (ContractionHistory q r) := ih q
      exact inferInstanceAs (Fintype (Fin (q + 1) × Fin (q + 1) × ContractionHistory q r))

/-- Original black occurrence labels used by the history, in edge order. -/
@[expose] def contractionHistoryBlack : {r q : ℕ} →
    ContractionHistory q r → List (Fin q)
  | 0, _, _ => []
  | _ + 1, 0, h => nomatch h
  | _ + 1, _ + 1, (i, _, h) => i :: (contractionHistoryBlack h).map i.succAbove

/-- Original white occurrence labels used by the history, in edge order. -/
@[expose] def contractionHistoryWhite : {r q : ℕ} →
    ContractionHistory q r → List (Fin q)
  | 0, _, _ => []
  | _ + 1, 0, h => nomatch h
  | _ + 1, _ + 1, (_, j, h) => j :: (contractionHistoryWhite h).map j.succAbove

theorem contractionHistoryBlack_length {q r : ℕ} (h : ContractionHistory q r) :
    (contractionHistoryBlack h).length = r := by
  induction r generalizing q with
  | zero => rfl
  | succ r ih =>
    cases q with
    | zero => exact h.elim
    | succ q => rcases h with ⟨i, j, h⟩; simp [contractionHistoryBlack, ih]

theorem contractionHistoryWhite_length {q r : ℕ} (h : ContractionHistory q r) :
    (contractionHistoryWhite h).length = r := by
  induction r generalizing q with
  | zero => rfl
  | succ r ih =>
    cases q with
    | zero => exact h.elim
    | succ q => rcases h with ⟨i, j, h⟩; simp [contractionHistoryWhite, ih]

theorem contractionHistoryBlack_nodup {q r : ℕ} (h : ContractionHistory q r) :
    (contractionHistoryBlack h).Nodup := by
  induction r generalizing q with
  | zero => exact List.nodup_nil
  | succ r ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      rcases h with ⟨i, j, h⟩
      simp only [contractionHistoryBlack, List.nodup_cons]
      refine ⟨?_, (ih h).map Fin.succAbove_right_injective⟩
      rintro hi
      rcases List.mem_map.mp hi with ⟨a, _, ha⟩
      exact Fin.succAbove_ne i a ha

theorem contractionHistoryWhite_nodup {q r : ℕ} (h : ContractionHistory q r) :
    (contractionHistoryWhite h).Nodup := by
  induction r generalizing q with
  | zero => exact List.nodup_nil
  | succ r ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      rcases h with ⟨i, j, h⟩
      simp only [contractionHistoryWhite, List.nodup_cons]
      refine ⟨?_, (ih h).map Fin.succAbove_right_injective⟩
      rintro hi
      rcases List.mem_map.mp hi with ⟨a, _, ha⟩
      exact Fin.succAbove_ne j a ha

/-- Enumeration of the original black occurrences left after all deletions. -/
@[expose] def contractionResidualBlack : {r q : ℕ} →
    ContractionHistory q r → (Fin (q - r) ↪ Fin q)
  | 0, _, _ => Function.Embedding.refl _
  | _ + 1, 0, h => nomatch h
  | r + 1, q + 1, (i, _, h) =>
      ⟨fun a => i.succAbove (contractionResidualBlack h
        (Fin.cast (Nat.succ_sub_succ_eq_sub q r) a)),
        Fin.succAbove_right_injective.comp
          ((contractionResidualBlack h).injective.comp (Fin.cast_injective _))⟩

/-- Enumeration of the original white occurrences left after all deletions. -/
@[expose] def contractionResidualWhite : {r q : ℕ} →
    ContractionHistory q r → (Fin (q - r) ↪ Fin q)
  | 0, _, _ => Function.Embedding.refl _
  | _ + 1, 0, h => nomatch h
  | r + 1, q + 1, (_, j, h) =>
      ⟨fun a => j.succAbove (contractionResidualWhite h
        (Fin.cast (Nat.succ_sub_succ_eq_sub q r) a)),
        Fin.succAbove_right_injective.comp
          ((contractionResidualWhite h).injective.comp (Fin.cast_injective _))⟩

theorem contractionResidualBlack_not_mem {q r : ℕ} (h : ContractionHistory q r)
    (a : Fin (q - r)) : contractionResidualBlack h a ∉ contractionHistoryBlack h := by
  induction r generalizing q with
  | zero => simp [contractionHistoryBlack]
  | succ r ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      rcases h with ⟨i, j, h⟩
      simp only [contractionResidualBlack, Function.Embedding.trans_apply,
        Fin.succAboveEmb_apply, contractionHistoryBlack, List.mem_cons, List.mem_map]
      rintro (ha | ⟨b, hb, he⟩)
      · exact Fin.succAbove_ne _ _ ha
      · exact ih h _ (Fin.succAbove_right_injective he ▸ hb)

variable {V R : Type*} [LinearOrder V] [CommRing R]

/-- Signed covariance product of a marking, with each prescribed forest edge
checking the two vertices of its contracted occurrences. -/
@[expose] noncomputable def contractionHistoryWeight :
    (es : List (ForestPair V)) → {q : ℕ} → (Fin q → V) → (Fin q → V) →
      Matrix (Fin q) (Fin q) R → ContractionHistory q es.length → R
  | [], _, _, _, _, _ => 1
  | _ :: _, 0, _, _, _, h => nomatch h
  | e :: es, _ + 1, b, w, C₀, (i, j, h) =>
      ((-1 : R) ^ (i.val + j.val) * markedCovariance e b w C₀ i j) *
        contractionHistoryWeight es (b ∘ i.succAbove) (w ∘ j.succAbove)
          (C₀.submatrix i.succAbove j.succAbove) h

/-- The remaining determinant, on exactly `q - es.length` black and white
occurrences. The entries are the original covariance entries with the same
vertex-pair variables as before contraction (Theorem 5.10 [`thm:truncated_expectation_bound`]). -/
@[expose] noncomputable def contractionHistoryMinor
    (es : List (ForestPair V)) {q : ℕ} (b w : Fin q → V)
    (C₀ : Matrix (Fin q) (Fin q) R) (h : ContractionHistory q es.length) :
    MvPolynomial (ForestPair V) R :=
  ((wickMatrixPolynomial b w C₀).submatrix
    (contractionResidualBlack h) (contractionResidualWhite h)).det

/-- Deleting the first marked pair leaves the same complementary minor,
up to the canonical equality of its two finite dimensions. -/
theorem contractionHistoryMinor_cons (e : ForestPair V) (es : List (ForestPair V))
    {q : ℕ} (b w : Fin (q + 1) → V)
    (C₀ : Matrix (Fin (q + 1)) (Fin (q + 1)) R)
    (i j : Fin (q + 1)) (h : ContractionHistory q es.length) :
    contractionHistoryMinor (e :: es) b w C₀ (i, j, h) =
      contractionHistoryMinor es (b ∘ i.succAbove) (w ∘ j.succAbove)
        (C₀.submatrix i.succAbove j.succAbove) h := by
  let A := (wickMatrixPolynomial (b ∘ i.succAbove) (w ∘ j.succAbove)
    (C₀.submatrix i.succAbove j.succAbove)).submatrix
      (contractionResidualBlack h) (contractionResidualWhite h)
  change (A.submatrix (finCongr (Nat.succ_sub_succ_eq_sub q es.length))
    (finCongr (Nat.succ_sub_succ_eq_sub q es.length))).det = A.det
  exact Matrix.det_submatrix_equiv_self _ A

/-- A flat sum over distinct markings, with a signed covariance product and
the complementary determinant of the source-prescribed size. -/
theorem markedContractionExpansion_eq_history_sum (es : List (ForestPair V))
    {q : ℕ} (b w : Fin q → V) (C₀ : Matrix (Fin q) (Fin q) R) :
    markedContractionExpansion es b w C₀ =
      ∑ h : ContractionHistory q es.length,
        C (contractionHistoryWeight es b w C₀ h) * contractionHistoryMinor es b w C₀ h := by
  induction es generalizing q with
  | nil =>
      change _ = ∑ h : Unit, _
      rw [Fintype.sum_unique]
      simp only [markedContractionExpansion, contractionHistoryWeight, map_one, one_mul]
      rfl
  | cons e es ih =>
    cases q with
    | zero =>
      change 0 = ∑ h : Empty, _
      exact (Finset.sum_eq_zero (fun h _ => h.elim)).symm
    | succ q =>
      simp only [markedContractionExpansion]
      change _ = ∑ h : Fin (q + 1) × Fin (q + 1) × ContractionHistory q es.length, _
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [ih, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      rw [contractionHistoryMinor_cons]
      simp only [contractionHistoryWeight, map_mul, mul_assoc]

/-- The actual mixed partial of the Gaussian determinant is a sum over
distinct marked occurrences, with the residual `q - es.length` determinant. -/
theorem wickHistoryDerivative_eq_history_sum (es : List (ForestPair V))
    {q : ℕ} (b w : Fin q → V) (C₀ : Matrix (Fin q) (Fin q) R) :
    wickHistoryDerivative es (wickMatrixPolynomial b w C₀).det =
      ∑ h : ContractionHistory q es.length,
        C (contractionHistoryWeight es b w C₀ h) * contractionHistoryMinor es b w C₀ h := by
  rw [wickHistoryDerivative_eq_markedContractionExpansion,
    markedContractionExpansion_eq_history_sum]

end TiltedIsing.Impl.RG
