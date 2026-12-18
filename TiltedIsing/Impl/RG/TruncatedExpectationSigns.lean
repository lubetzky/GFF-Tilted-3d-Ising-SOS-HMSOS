-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationTreeExpansion
import Mathlib.Tactic

/-!
# Eligible edge markings and their fermionic signs

Source Theorem 5.10 [`thm:truncated_expectation_bound`]: the sum runs over trees whose edges mark distinct black
and white occurrences at their endpoints. The carrier of histories already
enforces distinctness. Here endpoint compatibility is made explicit, and
the contraction weight is factored into its unit sign and actual covariance
product.
-/

public section

open Classical MvPolynomial MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- An edge marking is eligible precisely when its black and white
occurrences lie at the two endpoints of the prescribed edge. -/
@[expose] def ContractionHistoryCompatible :
    (es : List (ForestPair V)) → {q : ℕ} → (Fin q → V) → (Fin q → V) →
      ContractionHistory q es.length → Prop
  | [], _, _, _, _ => True
  | _ :: _, 0, _, _, h => nomatch h
  | e :: es, _ + 1, b, w, (i, j, h) =>
      s(b i, w j) = s(e.1.1, e.1.2) ∧
        ContractionHistoryCompatible es (b ∘ i.succAbove) (w ∘ j.succAbove) h

/-- Product of cofactor signs, valued in the two units of the integers. -/
@[expose] def contractionHistorySign : {r q : ℕ} → ContractionHistory q r → ℤˣ
  | 0, _, _ => 1
  | _ + 1, 0, h => nomatch h
  | _ + 1, _ + 1, (i, j, h) => (-1 : ℤˣ) ^ (i.val + j.val) * contractionHistorySign h

/-- The actual contracted covariance product, without interpolation
parameters and without fermionic signs. -/
@[expose] noncomputable def contractionCovarianceProduct {R : Type*} [CommRing R] :
    {r q : ℕ} → Matrix (Fin q) (Fin q) R → ContractionHistory q r → R
  | 0, _, _, _ => 1
  | _ + 1, 0, _, h => nomatch h
  | _ + 1, _ + 1, C₀, (i, j, h) => C₀ i j *
      contractionCovarianceProduct (C₀.submatrix i.succAbove j.succAbove) h

theorem markedCovariance_eq_ite {R : Type*} [CommRing R] {q : ℕ}
    (e : ForestPair V) (b w : Fin q → V) (C₀ : Matrix (Fin q) (Fin q) R) (i j : Fin q) :
    markedCovariance e b w C₀ i j =
      if s(b i, w j) = s(e.1.1, e.1.2) then C₀ i j else 0 := by
  by_cases hij : b i = w j
  · have hn : s(b i, w j) ≠ s(e.1.1, e.1.2) := by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact (ne_of_lt e.2) (h₁.symm.trans (hij.trans h₂))
      · exact (ne_of_lt e.2) (h₂.symm.trans (hij.symm.trans h₁))
    rw [markedCovariance, dif_pos hij, if_neg hn]
  · have he : forestPairOfNe (b i) (w j) hij = e ↔ s(b i, w j) = s(e.1.1, e.1.2) := by
      constructor
      · intro h
        rw [← h, forestPairOfNe_endpoints]
      · intro h
        apply forestPair_endpoints_injective
        change s((forestPairOfNe (b i) (w j) hij).1.1,
          (forestPairOfNe (b i) (w j) hij).1.2) = s(e.1.1, e.1.2)
        rw [forestPairOfNe_endpoints, h]
    simp [markedCovariance, hij, he]

/-- The contraction coefficient is precisely a fermionic unit sign times
the product of contracted covariances, with zero contribution from ineligible
edge markings. -/
theorem contractionHistoryWeight_eq_sign_mul {R : Type*} [CommRing R]
    (es : List (ForestPair V)) {q : ℕ} (b w : Fin q → V)
    (C₀ : Matrix (Fin q) (Fin q) R) (h : ContractionHistory q es.length) :
    contractionHistoryWeight es b w C₀ h =
      if ContractionHistoryCompatible es b w h then
        (contractionHistorySign h : R) * contractionCovarianceProduct C₀ h else 0 := by
  induction es generalizing q with
  | nil => simp [contractionHistoryWeight, ContractionHistoryCompatible,
      contractionHistorySign, contractionCovarianceProduct]
  | cons e es ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      rcases h with ⟨i, j, h⟩
      simp only [contractionHistoryWeight, markedCovariance_eq_ite, ih,
        ContractionHistoryCompatible, contractionHistorySign, contractionCovarianceProduct]
      split_ifs <;> simp_all <;> ring

/-- The actual carrier of distinct, endpoint-compatible occurrence markings
of a fixed forest edge list. -/
@[expose] noncomputable def compatibleContractionHistories (es : List (ForestPair V))
    {q : ℕ} (b w : Fin q → V) : Finset (ContractionHistory q es.length) :=
  Finset.univ.filter (ContractionHistoryCompatible es b w)

/-- The replica-projection tree expansion on exactly the source marking
carrier, with a separate fermionic sign, covariance product, and residual
determinant integral. The Gaussian-cumulant identification remains separate. -/
theorem gaussianReplicaConnectedMoment_signed_tree_expansion {q : ℕ}
    (b w : Fin q → V) (C₀ : Matrix (Fin q) (Fin q) ℂ) :
    gaussianReplicaConnectedMoment b w C₀ =
      ∑ S ∈ wickSpanningTrees (V := V),
        ∑ h ∈ compatibleContractionHistories S.toList b w,
          (contractionHistorySign h : ℂ) * contractionCovarianceProduct C₀ h *
            ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
              (wickResidualMatrix S b w C₀ s h).det := by
  rw [gaussianReplicaConnectedMoment_tree_expansion]
  apply Finset.sum_congr rfl
  intro S _
  rw [compatibleContractionHistories, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro h _
  rw [contractionHistoryWeight_eq_sign_mul]
  split_ifs <;> simp

end TiltedIsing.Impl.RG
