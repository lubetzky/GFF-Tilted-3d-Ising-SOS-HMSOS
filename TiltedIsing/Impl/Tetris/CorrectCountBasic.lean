-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.Excess
public import TiltedIsing.Impl.Tetris.Decorated

import TiltedIsing.Impl.Tetris.SortingPeriodic
import TiltedIsing.Impl.Tetris.Reconstruction

/-!
# One-step preimage enumeration

This file formalizes §2.2 [`sec:enumeration`]. The excess is written on the finite
defect support, using the finite-region identity from `Excess.lean`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- The finite excess of an admissible preimage with defect support `D`, in the localized form
of §2.2 [`sec:enumeration`]. Each unoriented edge incident to `D` is counted once. -/
noncomputable def preimageExcessOn (σ : Cube → Bool) (D : Finset Square) : ℕ :=
  (∑ x ∈ D, (dots σ x - 1)) +
    2 * (∑ e ∈ incidentEdges (D : Set Square) (by simp), arrMin σ e)

/-- On a finite region, `preimageExcessOn` agrees with the energy difference of
§2.2 [`sec:enumeration`]. -/
theorem preimageExcessOn_eq_finiteEnergyDiff (σ : Cube → Bool) (h : Square → ℤ)
    (hpre : IsAdmissiblePreimage σ h) (D : Finset Square) :
    (preimageExcessOn σ D : ℤ) =
      (interfaceEnergyOn σ (D : Set Square) (by simp) hpre.1.1) -
        interfaceEnergyOn (sosSpin h) (D : Set Square) (by simp) (sosSpin_hasVerticalEnds h) := by
  classical
  have hdotOne (x : Square) : 1 ≤ dots σ x := by
    obtain ⟨k, hk⟩ := dots_odd σ hpre.1 x
    omega
  have hsumDots : (∑ x ∈ D, ((dots σ x - 1 : ℕ) : ℤ)) =
      ∑ x ∈ D, ((dots σ x : ℤ) - 1) := by
    apply Finset.sum_congr rfl
    intro x hx
    simpa using (Nat.cast_sub (hdotOne x) :
      ((dots σ x - 1 : ℕ) : ℤ) = (dots σ x : ℤ) - 1)
  have hsumEdges :
      (∑ e ∈ incidentEdges (D : Set Square) (by simp),
          (arrMin σ e : ℤ)) =
        incidentEdgeArrMinOn σ (D : Set Square) (by simp) := by
    rfl
  let S : Set Square := (D : Set Square)
  let hS : S.Finite := Finset.finite_toSet D
  have hSfin : hS.toFinset = D := by
    apply Finset.coe_injective
    simp [S]
  have hex := exactExcess_on σ h hpre S hS
  calc
    (preimageExcessOn σ D : ℤ) =
        (∑ x ∈ D, ((dots σ x - 1 : ℕ) : ℤ)) +
          2 * ∑ e ∈ incidentEdges (D : Set Square) (by simp),
            (arrMin σ e : ℤ) := by
              simp [preimageExcessOn, Nat.cast_sum, Nat.cast_add, Nat.cast_mul]
    _ = (∑ x ∈ D, ((dots σ x : ℤ) - 1)) +
          2 * incidentEdgeArrMinOn σ (D : Set Square) (by simp) := by
            rw [hsumDots, hsumEdges]
    _ = (interfaceEnergyOn σ (D : Set Square) (by simp) hpre.1.1 : ℤ) -
          interfaceEnergyOn (sosSpin h) (D : Set Square) (by simp)
            (sosSpin_hasVerticalEnds h) := by
      simpa [S, hSfin, incidentEdgeArrMinOn] using hex.symm

/-- The admissible one-step preimages of `h` whose defect support is `D` and whose excess is `E`
(Proposition 2.12 [`prop:correct-count`]). -/
def OneStepPreimages (h : Square → ℤ) (D : Finset Square) (E : ℕ) : Set (Cube → Bool) :=
  {σ | IsAdmissiblePreimage σ h ∧ defectSupport σ = (D : Set Square) ∧
    preimageExcessOn σ D = E}

/-- `N_h(D,E)`, the number of one-step preimages with the specified support and excess
(Proposition 2.12 [`prop:correct-count`]). -/
noncomputable def oneStepPreimageCount (h : Square → ℤ) (D : Finset Square) (E : ℕ) : ℕ :=
  (OneStepPreimages h D E).ncard

/-- Stars and bars: the number of nonnegative allocations of `t` units to the slots in `S` is at
most `2^(|S|+t)`. The allocations are represented by the finite-support functions in the
antidiagonal (the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem starsAndBars_count_le (α : Type*) [DecidableEq α] (S : Finset α) (t : ℕ) :
    (S.finsuppAntidiag t).card ≤ 2 ^ (S.card + t) := by
  rw [Finset.card_finsuppAntidiag_nat_eq_choose]
  calc
    Nat.choose (S.card + t - 1) t ≤ 2 ^ (S.card + t - 1) := Nat.choose_le_two_pow _ _
    _ ≤ 2 ^ (S.card + t) := by gcongr; omega

/-- In the diagram encoding, at most `5m` square and incident-edge slots with total `E/2`
contribute at most `2^(3E)` assignments (the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem diagramAssignment_count_le {α : Type*} [DecidableEq α] (slots : Finset α)
    (m E : ℕ) (hslots : slots.card ≤ 5 * m) (hm : 2 * m ≤ E) :
    (slots.finsuppAntidiag (E / 2)).card ≤ 2 ^ (3 * E) := by
  calc
    (slots.finsuppAntidiag (E / 2)).card ≤ 2 ^ (slots.card + E / 2) :=
      starsAndBars_count_le α slots (E / 2)
    _ ≤ 2 ^ (3 * E) := by
      gcongr
      omega

/-- The number of square and incident-edge multiplicity assignments in the diagram encoding
(the proof of Proposition 2.12 [`prop:correct-count`]). The slots are the `m` defect squares and at most `4m`
incident edges; each allocation has total `E/2`. -/
theorem diagramEncoding_count_of_slots {α : Type*} [DecidableEq α] (slots : Finset α)
    (m E : ℕ) (hslots : slots.card ≤ 5 * m) (hm : 2 * m ≤ E) :
    (slots.finsuppAntidiag (E / 2)).card ≤ 2 ^ (3 * E) :=
  diagramAssignment_count_le slots m E hslots hm

/-- The finite code used in the corner-order count: the order of `d` dots, a tie bit after each
dot, and `d` nonnegative gap lengths together with one slack slot for unused arrows. -/
abbrev CornerOrderCode (d a : ℕ) :=
  (Fin d → Fin 4) × ((Fin d → Bool) ×
    {f : Fin (d + 1) →₀ ℕ //
      f ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag a})

/-- The dot word, ties, and active-gap lengths have exactly the stars-and-bars bound in
§2.2 [`sec:enumeration`]. -/
theorem cornerOrderCode_card (d a : ℕ) :
    Fintype.card (CornerOrderCode d a) = 8 ^ d * Nat.choose (a + d) d := by
  have hgap : Fintype.card
      {f : Fin (d + 1) →₀ ℕ //
        f ∈ (Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag a} =
      Nat.choose (a + d) d := by
    rw [Fintype.card_coe]
    rw [Finset.card_finsuppAntidiag_nat_eq_choose]
    have hfin : (Finset.univ : Finset (Fin (d + 1))).card = d + 1 := by simp
    rw [hfin]
    have hindex : d + 1 + a - 1 = a + d := by omega
    rw [hindex]
    simpa [Nat.add_sub_cancel_left] using
      (Nat.choose_symm (n := a + d) (k := a) (by omega : a ≤ a + d)).symm
  calc
    Fintype.card (CornerOrderCode d a) =
        4 ^ d * (2 ^ d * Nat.choose (a + d) d) := by
          simp [CornerOrderCode, Fintype.card_fin, Fintype.card_bool, hgap]
    _ = 8 ^ d * Nat.choose (a + d) d := by
      rw [← Nat.mul_assoc, ← Nat.mul_pow]

/-- Choosing `k` elements from a disjoint union includes the choices that select `k₁`
elements from the first part and `k₂` from the second part
(the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem choose_mul_le_choose_add (n m k l : ℕ) :
    Nat.choose n k * Nat.choose m l ≤ Nat.choose (n + m) (k + l) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum
    (f := fun ij : ℕ × ℕ => Nat.choose n ij.1 * Nat.choose m ij.2)
    (fun _ _ => Nat.zero_le _)
    (show (k, l) ∈ Finset.HasAntidiagonal.antidiagonal (k + l) by
      simp)

/-- A subset whose size is at most `K` can be padded into a `K`-subset after enlarging
the ambient set (the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem choose_le_choose_padded {n k K N : ℕ} (hk : k ≤ K)
    (hN : n + (K - k) ≤ N) : Nat.choose n k ≤ Nat.choose N K := by
  calc
    Nat.choose n k = Nat.choose n k * Nat.choose (K - k) (K - k) := by simp
    _ ≤ Nat.choose (n + (K - k)) (k + (K - k)) :=
      choose_mul_le_choose_add n (K - k) k (K - k)
    _ = Nat.choose (n + (K - k)) K := by rw [Nat.add_sub_of_le hk]
    _ ≤ Nat.choose N K := Nat.choose_le_choose K hN

/-- Product of local binomial coefficients is bounded by one binomial coefficient after
placing the local choices in disjoint sets (the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem chooseProduct_le_chooseSum {α : Type*} [DecidableEq α] (V : Finset α)
    (a d : α → ℕ) :
    (∏ v ∈ V, Nat.choose (a v + d v) (d v)) ≤
      Nat.choose (∑ v ∈ V, (a v + d v)) (∑ v ∈ V, d v) := by
  classical
  induction V using Finset.induction_on with
  | empty => simp
  | @insert v V hv ih =>
      simp only [Finset.prod_insert hv]
      calc
        Nat.choose (a v + d v) (d v) *
            (∏ x ∈ V, Nat.choose (a x + d x) (d x)) ≤
            Nat.choose (a v + d v) (d v) *
              Nat.choose (∑ x ∈ V, (a x + d x)) (∑ x ∈ V, d x) :=
          Nat.mul_le_mul_left _ ih
        _ ≤ Nat.choose (a v + d v + ∑ x ∈ V, (a x + d x))
            (d v + ∑ x ∈ V, d x) := choose_mul_le_choose_add _ _ _ _
        _ = Nat.choose (∑ x ∈ insert v V, (a x + d x))
            (∑ x ∈ insert v V, d x) := by
              rw [Finset.sum_insert hv, Finset.sum_insert hv]

/-- Aggregate version of the product estimate in the correct-count proof. -/
theorem localBinomialProduct_le {α : Type*} [DecidableEq α] (V : Finset α)
    (d a : α → ℕ) (A E : ℕ)
    (hd : (∑ v ∈ V, d v) ≤ 12 * E)
    (ha : (∑ v ∈ V, a v) ≤ A + 2 * E) :
    (∏ v ∈ V, 8 ^ d v * Nat.choose (a v + d v) (d v)) ≤
      2 ^ (36 * E) * Nat.choose (A + 14 * E) (12 * E) := by
  classical
  have hchoose := chooseProduct_le_chooseSum V a d
  have hpad := choose_le_choose_padded
    (n := ∑ v ∈ V, (a v + d v))
    (k := ∑ v ∈ V, d v) (K := 12 * E) (N := A + 14 * E) hd (by
      have hsum : (∑ v ∈ V, (a v + d v)) =
          (∑ v ∈ V, a v) + ∑ v ∈ V, d v := by
        rw [Finset.sum_add_distrib]
      rw [hsum]
      omega)
  have hpow : (∏ v ∈ V, 8 ^ d v) ≤ 2 ^ (36 * E) := by
    rw [Finset.prod_pow_eq_pow_sum]
    calc
      8 ^ (∑ v ∈ V, d v) ≤ 8 ^ (12 * E) := Nat.pow_le_pow_right (by decide) hd
      _ = 2 ^ (36 * E) := by
        rw [show 8 = 2 ^ 3 by norm_num, ← Nat.pow_mul]
        congr 1
        omega
  calc
    (∏ v ∈ V, 8 ^ d v * Nat.choose (a v + d v) (d v)) =
        (∏ v ∈ V, 8 ^ d v) * ∏ v ∈ V, Nat.choose (a v + d v) (d v) :=
          Finset.prod_mul_distrib
    _ ≤ 2 ^ (36 * E) * Nat.choose (A + 14 * E) (12 * E) :=
      Nat.mul_le_mul hpow (hchoose.trans hpad)

/-- The padding injection from a `12E`-subset of an `A+14E` set into a `16E`-subset
of an enlarged set, with the second `14E` block recorded freely
(the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem binomialPadding_le (A E : ℕ) :
    Nat.choose (A + 14 * E) (12 * E) ≤
      2 ^ (14 * E) * Nat.choose (A + 16 * E) (16 * E) := by
  classical
  let n := 12 * E
  let q := 14 * E
  let K := 16 * E
  let T := Nat.choose (A + K) K
  have hnq : n ≤ q := by dsimp [n, q]; omega
  have hnK : n ≤ K := by dsimp [n, K]; omega
  have hpad (i : ℕ) (hi : i ≤ n) : Nat.choose A i ≤ T := by
    dsimp [T, K]
    exact choose_le_choose_padded (n := A) (k := i) (K := 16 * E)
      (N := A + 16 * E) (by omega) (by omega)
  have hanti :
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        Nat.choose A ij.1 * Nat.choose q ij.2) ≤
        T * (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, Nat.choose q ij.2) := by
    calc
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          Nat.choose A ij.1 * Nat.choose q ij.2) ≤
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
            T * Nat.choose q ij.2 := by
              apply Finset.sum_le_sum
              intro ij hij
              exact Nat.mul_le_mul_right _ (hpad ij.1 (by
                have hsum : ij.1 + ij.2 = n :=
                  Finset.HasAntidiagonal.mem_antidiagonal.mp hij
                omega))
      _ = T * (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
            Nat.choose q ij.2) := by rw [Finset.mul_sum]
  have hqsum :
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, Nat.choose q ij.2) ≤ 2 ^ q := by
    calc
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, Nat.choose q ij.2) =
          ∑ i ∈ Finset.range (n + 1), Nat.choose q (n - i) := by
            simpa [n, q] using
              (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i j => Nat.choose q j) n)
      _ = ∑ i ∈ Finset.range (n + 1), Nat.choose q i := by
            simpa [Nat.succ_eq_add_one] using
              (Finset.sum_range_reflect (fun i => Nat.choose q i) (n + 1))
      _ ≤ ∑ i ∈ Finset.range (q + 1), Nat.choose q i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.succ_le_succ hnq))
            intro i hi hiq
            exact Nat.zero_le _
      _ = 2 ^ q := Nat.sum_range_choose q
  calc
    Nat.choose (A + 14 * E) (12 * E) =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          Nat.choose A ij.1 * Nat.choose q ij.2 := by
            dsimp [n, q]
            exact Nat.add_choose_eq A (14 * E) (12 * E)
    _ ≤ T * (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, Nat.choose q ij.2) := hanti
    _ ≤ 2 ^ q * T := by
          calc
            T * (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, Nat.choose q ij.2) ≤
                T * 2 ^ q := Nat.mul_le_mul_left T hqsum
            _ = 2 ^ q * T := Nat.mul_comm _ _
    _ = 2 ^ (14 * E) * Nat.choose (A + 16 * E) (16 * E) := by
          simp [q, T, K]

/-- The full product estimate after the local totals have been bounded
(the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem binomialProduct_bound {α : Type*} [DecidableEq α] (V : Finset α)
    (d a : α → ℕ) (A E : ℕ)
    (hd : (∑ v ∈ V, d v) ≤ 12 * E)
    (ha : (∑ v ∈ V, a v) ≤ A + 2 * E) :
    (∏ v ∈ V, 8 ^ d v * Nat.choose (a v + d v) (d v)) ≤
      2 ^ (50 * E) * Nat.choose (A + 16 * E) (16 * E) := by
  calc
    (∏ v ∈ V, 8 ^ d v * Nat.choose (a v + d v) (d v)) ≤
        2 ^ (36 * E) * Nat.choose (A + 14 * E) (12 * E) :=
          localBinomialProduct_le V d a A E hd ha
    _ ≤ 2 ^ (36 * E) *
        (2 ^ (14 * E) * Nat.choose (A + 16 * E) (16 * E)) :=
          Nat.mul_le_mul_left _ (binomialPadding_le A E)
    _ = 2 ^ (50 * E) * Nat.choose (A + 16 * E) (16 * E) := by
          calc
            2 ^ (36 * E) *
                (2 ^ (14 * E) * Nat.choose (A + 16 * E) (16 * E)) =
                (2 ^ (36 * E) * 2 ^ (14 * E)) *
                  Nat.choose (A + 16 * E) (16 * E) := by ac_rfl
            _ = 2 ^ (36 * E + 14 * E) * Nat.choose (A + 16 * E) (16 * E) := by
              rw [← Nat.pow_add]
            _ = 2 ^ (50 * E) * Nat.choose (A + 16 * E) (16 * E) := by
              congr 2
              omega

/-- The number of dots seen at a corner, as in §2.2 [`sec:enumeration`]. -/
noncomputable def localDotCount (σ : Cube → Bool) (v : Square) : ℕ :=
  ∑ i : Fin 4, dots σ (cornerSquare v i)

/-- The total number of directed arrows seen at a corner, as in §2.2 [`sec:enumeration`]. -/
noncomputable def localArrowCount (σ : Cube → Bool) (v : Square) : ℕ :=
  ∑ i : Fin 4, (
    arrows σ (cornerEdge v i).1 (cornerEdge v i).2 +
      arrows σ (cornerEdge v i).2 (cornerEdge v i).1)

/-- The corner at each of the four vertices of a square. -/
def squareCornerVertex (x : Square) : Fin 4 → Square := fun i =>
  ![x, (x.1 + 1, x.2), (x.1, x.2 + 1), (x.1 + 1, x.2 + 1)] i

/-- The vertices incident to at least one square in a finite support. -/
noncomputable def affectedVertices (D : Finset Square) : Finset Square :=
  (D.product Finset.univ).image (fun p => squareCornerVertex p.1 p.2)

/-- There are at most `4m` vertices incident to a support of `m` squares
(the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem affectedVertices_card_le (D : Finset Square) :
    (affectedVertices D).card ≤ 4 * D.card := by
  unfold affectedVertices
  calc
    ((D.product Finset.univ).image (fun p => squareCornerVertex p.1 p.2)).card ≤
        (D.product Finset.univ).card := Finset.card_image_le
    _ = D.card * 4 := by simp
    _ = 4 * D.card := by omega

/-- Equality of the four column profiles at a corner gives equality of its decorated weak order.
The order uses only dot and arrow levels in those four columns
(§2.2 [`sec:enumeration`]). -/
theorem decoratedCornerOrder_eq_of_cornerColumns (σ τ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (hτ : AdmissibleOneStep τ) (v : Square)
    (hcol : ∀ i : Fin 4,
      column σ (cornerSquare v i) = column τ (cornerSquare v i)) :
    decoratedCornerOrder σ hσ v = decoratedCornerOrder τ hτ v := by
  classical
  have hlevels (a : DecoratedLetter) :
      decoratedLetterLevels σ v a = decoratedLetterLevels τ v a := by
    cases a with
    | dot i =>
        change dotLevels σ (cornerSquare v i) = dotLevels τ (cornerSquare v i)
        ext z
        simp [dotLevels, hcol i]
    | arrow i backward =>
        have hi : ∃ j k : Fin 4,
            (cornerEdge v i).1 = cornerSquare v j ∧
            (cornerEdge v i).2 = cornerSquare v k := by
          fin_cases i
          · exact ⟨0, 1, by norm_num [cornerEdge, cornerSquare],
              by norm_num [cornerEdge, cornerSquare]⟩
          · exact ⟨0, 2, by norm_num [cornerEdge, cornerSquare],
              by norm_num [cornerEdge, cornerSquare]⟩
          · exact ⟨1, 3, by norm_num [cornerEdge, cornerSquare],
              by norm_num [cornerEdge, cornerSquare]⟩
          · exact ⟨2, 3, by norm_num [cornerEdge, cornerSquare],
              by norm_num [cornerEdge, cornerSquare]⟩
        obtain ⟨j, k, hj, hk⟩ := hi
        cases backward
        · change arrowLevels σ (cornerEdge v i).1 (cornerEdge v i).2 =
              arrowLevels τ (cornerEdge v i).1 (cornerEdge v i).2
          ext z
          simp only [arrowLevels, Set.mem_setOf_eq]
          rw [hj, hk, hcol j, hcol k]
        · change arrowLevels σ (cornerEdge v i).2 (cornerEdge v i).1 =
              arrowLevels τ (cornerEdge v i).2 (cornerEdge v i).1
          ext z
          simp only [arrowLevels, Set.mem_setOf_eq]
          rw [hk, hj, hcol k, hcol j]
  have hrank (a : DecoratedLetter) :
      decoratedLetterRanks σ hσ v a = decoratedLetterRanks τ hτ v a := by
    ext r
    simp [decoratedLetterRanks, Finset.mem_image, hlevels]
  have hranks : decoratedCornerRanks σ hσ v = decoratedCornerRanks τ hτ v := by
    simp only [decoratedCornerRanks]
    congr 1
    funext a
    exact hrank a
  have hblock (r : ℤ) :
      decoratedBlockAt σ hσ v r = decoratedBlockAt τ hτ v r := by
    ext a
    simp [decoratedBlockAt, hrank]
  simp [decoratedCornerOrder, hranks, hblock]

/-- A dot multiplicity on a defect square is bounded by one plus the prescribed excess
(the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem dots_le_excess_add_one (σ : Cube → Bool) (h : Square → ℤ)
    (hpre : IsAdmissiblePreimage σ h) (D : Finset Square) (E : ℕ)
    (hex : preimageExcessOn σ D = E) {x : Square} (hx : x ∈ D) :
    dots σ x ≤ E + 1 := by
  have hsum : (∑ y ∈ D, (dots σ y - 1)) ≤ E := by
    rw [← hex]
    simpa [preimageExcessOn] using
      (Nat.le_add_right (∑ y ∈ D, (dots σ y - 1))
        (2 * ∑ e ∈ incidentEdges (D : Set Square) (by simp), arrMin σ e))
  have hterm : dots σ x - 1 ≤ ∑ y ∈ D, (dots σ y - 1) :=
    Finset.single_le_sum (s := D) (f := fun y => dots σ y - 1)
      (fun y hy => Nat.zero_le _) hx
  have hdot : 1 ≤ dots σ x := by
    obtain ⟨k, hk⟩ := dots_odd σ hpre.1 x
    omega
  omega

/-- An edge incident to the defect set occurs in the localized excess sum. -/
private theorem squareNeighbor_SqAdj_local {x y : Square} (hy : y ∈ squareNeighbors x) :
    SqAdj x y := by
  simp only [squareNeighbors, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with hy | hy | hy | hy
  · have : y = (x.1 + 1, x.2) := by simpa using hy
    subst y
    simp [SqAdj]
  · have : y = (x.1 - 1, x.2) := by simpa using hy
    subst y
    simp [SqAdj]
  · have : y = (x.1, x.2 + 1) := by simpa using hy
    subst y
    simp [SqAdj]
  · have : y = (x.1, x.2 - 1) := by simpa using hy
    subst y
    simp [SqAdj]

private theorem directedEdgesAt_adj_local {x : Square} {e : Square × Square}
    (he : e ∈ directedEdgesAt x) : SqAdj e.1 e.2 := by
  simp only [directedEdgesAt, Finset.mem_union, Finset.mem_image] at he
  rcases he with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · exact squareNeighbor_SqAdj_local hy
  · have hxy := squareNeighbor_SqAdj_local hy
    have h₁ : Int.natAbs (y.1 - x.1) = Int.natAbs (x.1 - y.1) := by
      rw [show y.1 - x.1 = -(x.1 - y.1) by omega, Int.natAbs_neg]
    have h₂ : Int.natAbs (y.2 - x.2) = Int.natAbs (x.2 - y.2) := by
      rw [show y.2 - x.2 = -(x.2 - y.2) by omega, Int.natAbs_neg]
    simpa [SqAdj, h₁, h₂] using hxy

private theorem directedEdgesAt_reverse_mem_local {x : Square} {e : Square × Square}
    (he : e ∈ directedEdgesAt x) : (e.2, e.1) ∈ directedEdgesAt x := by
  simp only [directedEdgesAt, Finset.mem_union, Finset.mem_image] at he ⊢
  rcases he with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · exact Or.inr ⟨y, hy, rfl⟩
  · exact Or.inl ⟨y, hy, rfl⟩

private theorem sqAdj_mem_squareNeighbors {x y : Square} (hxy : SqAdj x y) :
    y ∈ squareNeighbors x := by
  simp only [SqAdj] at hxy
  have hxle : (x.1 - y.1).natAbs ≤ 1 := by omega
  have hyle : (x.2 - y.2).natAbs ≤ 1 := by omega
  have hone : (x.1 - y.1).natAbs = 1 ∨ (x.2 - y.2).natAbs = 1 := by omega
  have hcase :
      x.1 - y.1 = 1 ∨ x.1 - y.1 = -1 ∨ x.2 - y.2 = 1 ∨ x.2 - y.2 = -1 := by
    rcases hone with h | h
    · have hnat : (x.1 - y.1).natAbs = Int.natAbs (1 : ℤ) := by simpa using h
      have hsquare := (Int.natAbs_eq_iff_sq_eq).mp hnat
      rcases sq_eq_one_iff.mp hsquare with hsquare | hsquare
      · exact Or.inl hsquare
      · exact Or.inr (Or.inl hsquare)
    · have hnat : (x.2 - y.2).natAbs = Int.natAbs (1 : ℤ) := by simpa using h
      have hsquare := (Int.natAbs_eq_iff_sq_eq).mp hnat
      rcases sq_eq_one_iff.mp hsquare with hsquare | hsquare
      · exact Or.inr (Or.inr (Or.inl hsquare))
      · exact Or.inr (Or.inr (Or.inr hsquare))
  rcases hcase with h | h | h | h
  · have hnat0 : (x.2 - y.2).natAbs = 0 := by omega
    have hother : x.2 - y.2 = 0 := by simpa using hnat0
    have hy : y = (x.1 - 1, x.2) := Prod.ext (by omega) (by omega)
    simp [squareNeighbors, hy]
  · have hnat0 : (x.2 - y.2).natAbs = 0 := by omega
    have hother : x.2 - y.2 = 0 := by simpa using hnat0
    have hy : y = (x.1 + 1, x.2) := Prod.ext (by omega) (by omega)
    simp [squareNeighbors, hy]
  · have hnat0 : (x.1 - y.1).natAbs = 0 := by omega
    have hother : x.1 - y.1 = 0 := by simpa using hnat0
    have hy : y = (x.1, x.2 - 1) := Prod.ext (by omega) (by omega)
    simp [squareNeighbors, hy]
  · have hnat0 : (x.1 - y.1).natAbs = 0 := by omega
    have hother : x.1 - y.1 = 0 := by simpa using hnat0
    have hy : y = (x.1, x.2 + 1) := Prod.ext (by omega) (by omega)
    simp [squareNeighbors, hy]

private theorem incidentDirectedEdges_reverse_mem₂ {S : Set Square} {hS : S.Finite}
    {e : Square × Square} (he : e ∈ incidentDirectedEdges S hS) :
    (e.2, e.1) ∈ incidentDirectedEdges S hS := by
  classical
  simp only [incidentDirectedEdges, Finset.mem_biUnion] at he ⊢
  rcases he with ⟨x, hx, he⟩
  exact ⟨x, hx, directedEdgesAt_reverse_mem_local he⟩

private theorem incidentDirectedEdges_adj_local {S : Set Square} {hS : S.Finite}
    {e : Square × Square} (he : e ∈ incidentDirectedEdges S hS) : SqAdj e.1 e.2 := by
  classical
  simp only [incidentDirectedEdges, Finset.mem_biUnion] at he
  rcases he with ⟨x, hx, he⟩
  exact directedEdgesAt_adj_local he

private theorem incidentDirectedEdges_ne_local {S : Set Square} {hS : S.Finite}
    {e : Square × Square} (he : e ∈ incidentDirectedEdges S hS) : e.1 ≠ e.2 := by
  rcases e with ⟨x, y⟩
  intro h
  simp only [Prod.mk.injEq] at h
  subst y
  have hadj := incidentDirectedEdges_adj_local he
  simp [SqAdj] at hadj

private theorem squareLexLT_total_local {x y : Square} (hne : x ≠ y) :
    squareLexLT x y ∨ squareLexLT y x := by
  by_cases hxy : x.1 = y.1
  · have h₂ : x.2 ≠ y.2 := by
      intro h
      exact hne (Prod.ext hxy h)
    rcases lt_or_gt_of_ne h₂ with h | h
    · exact Or.inl (Or.inr ⟨hxy, h⟩)
    · exact Or.inr (Or.inr ⟨hxy.symm, h⟩)
  · rcases lt_or_gt_of_ne hxy with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)

private theorem squareLexLT_not_iff_reverse_local {x y : Square} (hne : x ≠ y) :
    ¬ squareLexLT x y ↔ squareLexLT y x := by
  constructor
  · intro h
    rcases squareLexLT_total_local hne with hxy | hyx
    · exact False.elim (h hxy)
    · exact hyx
  · intro hyx hxy
    unfold squareLexLT at hxy hyx
    rcases hxy with hxy | ⟨hEq, hxy⟩ <;>
      rcases hyx with hyx | ⟨hEq', hyx⟩ <;> omega

private theorem incidentDirectedEdges_reverse_local {S : Set Square} {hS : S.Finite}
    {e : Square × Square} (he : e ∈ incidentDirectedEdges S hS) :
    (e.2, e.1) ∈ incidentDirectedEdges S hS :=
  incidentDirectedEdges_reverse_mem₂ he

/-- An adjacent pair touching the support belongs to its directed edge carrier. -/
theorem incidentDirectedEdges_mem_of_touching (D : Finset Square) {x y : Square}
    (hxy : SqAdj x y) (htouch : x ∈ D ∨ y ∈ D) :
    (x, y) ∈ incidentDirectedEdges (D : Set Square) (by simp) := by
  classical
  rcases htouch with hx | hy
  · simp only [incidentDirectedEdges, Finset.mem_biUnion]
    refine ⟨x, ?_, ?_⟩
    · simpa using hx
    · simp only [directedEdgesAt, Finset.mem_union, Finset.mem_image]
      exact Or.inl ⟨y, sqAdj_mem_squareNeighbors hxy, rfl⟩
  · have h₁ : Int.natAbs (y.1 - x.1) = Int.natAbs (x.1 - y.1) := by
      rw [show y.1 - x.1 = -(x.1 - y.1) by omega, Int.natAbs_neg]
    have h₂ : Int.natAbs (y.2 - x.2) = Int.natAbs (x.2 - y.2) := by
      rw [show y.2 - x.2 = -(x.2 - y.2) by omega, Int.natAbs_neg]
    have hrev : SqAdj y x := by simpa [SqAdj, h₁, h₂] using hxy
    have he : (y, x) ∈ incidentDirectedEdges (D : Set Square) (by simp) := by
      simp only [incidentDirectedEdges, Finset.mem_biUnion]
      refine ⟨y, ?_, ?_⟩
      · simpa using hy
      · simp only [directedEdgesAt, Finset.mem_union, Finset.mem_image]
        exact Or.inl ⟨x, sqAdj_mem_squareNeighbors hrev, rfl⟩
    exact incidentDirectedEdges_reverse_local he

private theorem incidentEdges_contains_orientation {S : Set Square} {hS : S.Finite}
    {e : Square × Square} (he : e ∈ incidentDirectedEdges S hS) :
    ∃ f ∈ incidentEdges S hS, f = e ∨ f = (e.2, e.1) := by
  classical
  have hne := incidentDirectedEdges_ne_local he
  by_cases hlex : squareLexLT e.1 e.2
  · exact ⟨e, Finset.mem_filter.mpr ⟨he, hlex⟩, Or.inl rfl⟩
  · refine ⟨(e.2, e.1), Finset.mem_filter.mpr ⟨incidentDirectedEdges_reverse_local he, ?_⟩,
      Or.inr rfl⟩
    exact (squareLexLT_not_iff_reverse_local hne).mp hlex

/-- Each directed arrow count on an edge touching `D` is bounded by the finite excess plus the
one reference arrow allowed by the SOS gradient (the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem arrows_le_excess_add_gradient_of_incident (σ : Cube → Bool) (h : Square → ℤ)
    (hpre : IsAdmissiblePreimage σ h) (D : Finset Square)
    (E : ℕ) (hex : preimageExcessOn σ D = E) {e : Square × Square}
    (he : e ∈ incidentDirectedEdges (D : Set Square) (by simp)) :
    arrows σ e.1 e.2 ≤ E + (h e.2 - h e.1).natAbs := by
  classical
  rcases incidentEdges_contains_orientation he with ⟨f, hf, hfe⟩
  have hsumMin : 2 * (∑ g ∈ incidentEdges (D : Set Square) (by simp), arrMin σ g) ≤ E := by
    rw [← hex]
    unfold preimageExcessOn
    omega
  have hsingle : arrMin σ f ≤
      ∑ g ∈ incidentEdges (D : Set Square) (by simp), arrMin σ g :=
    Finset.single_le_sum (fun g hg => Nat.zero_le _) hf
  have hmin : arrMin σ e = arrMin σ f := by
    rcases hfe with rfl | hrev
    · rfl
    · rw [hrev]
      simp [arrMin, min_comm]
  have hbound : 2 * arrMin σ e ≤ E := by
    rw [hmin]
    omega
  have hbalance := arrows_add_arrows σ h hpre e.1 e.2 (incidentDirectedEdges_adj_local he)
  have hbalanceNat : arrows σ e.1 e.2 + arrows σ e.2 e.1 = (h e.2 - h e.1).natAbs + 2 * arrMin σ e := by
    apply Int.ofNat_inj.mp
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.natCast_natAbs] using hbalance
  omega

/-- If neither endpoint is defective, the arrows are exactly the arrows of the reference SOS
graph (the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem arrows_eq_reference_of_outside_defect (σ : Cube → Bool) (h : Square → ℤ)
    (hpre : IsAdmissiblePreimage σ h) {x y : Square} (hxy : SqAdj x y)
    (hx : x ∉ defectSupport σ) (hy : y ∉ defectSupport σ) :
    arrows σ x y = arrows (sosSpin h) x y := by
  have hT : T3EqHeight σ h := by
    have hEq := (admissiblePreimage_iff_tetris_eq σ h).mp hpre
    intro z k
    have hp := congrFun hEq.2 (z.1, z.2, k)
    simpa [sosSpin] using hp
  have hcx := (dots_eq_one_iff_sosGraph_of_T3 σ hpre.1 h hT x).mp
    (dots_eq_one_of_not_defect σ hpre.1 x hx)
  have hcy := (dots_eq_one_iff_sosGraph_of_T3 σ hpre.1 h hT y).mp
    (dots_eq_one_of_not_defect σ hpre.1 y hy)
  unfold arrows
  congr 1
  ext z
  simp only [arrowLevels]
  rw [hcx, hcy]
  simp [column, fiber, setCubeCoord, sosSpin]

/-- For any edge, a directed arrow multiplicity is bounded either by the defect excess or by the
reference arrows (the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem arrows_le_excess_add_gradient (σ : Cube → Bool) (h : Square → ℤ)
    (hpre : IsAdmissiblePreimage σ h) (D : Finset Square)
    (hD : defectSupport σ = (D : Set Square)) (E : ℕ)
    (hex : preimageExcessOn σ D = E) {x y : Square} (hxy : SqAdj x y) :
    arrows σ x y ≤ E + (h y - h x).natAbs := by
  classical
  by_cases htouch : x ∈ D ∨ y ∈ D
  · let S : Set Square := D
    have he : (x, y) ∈ incidentDirectedEdges S (by simp [S]) := by
      simp only [incidentDirectedEdges, Finset.mem_biUnion]
      rcases htouch with hx | hy
      · refine ⟨x, ?_, ?_⟩
        · simpa [S] using hx
        · exact Finset.mem_union.mpr (Or.inl <| Finset.mem_image.mpr
            ⟨y, sqAdj_mem_squareNeighbors hxy, rfl⟩)
      · refine ⟨y, ?_, ?_⟩
        · simpa [S] using hy
        · have hrev : SqAdj y x := by
            have h₁ : Int.natAbs (y.1 - x.1) = Int.natAbs (x.1 - y.1) := by
              rw [show y.1 - x.1 = -(x.1 - y.1) by omega, Int.natAbs_neg]
            have h₂ : Int.natAbs (y.2 - x.2) = Int.natAbs (x.2 - y.2) := by
              rw [show y.2 - x.2 = -(x.2 - y.2) by omega, Int.natAbs_neg]
            simpa [SqAdj, h₁, h₂] using hxy
          exact Finset.mem_union.mpr (Or.inr <| Finset.mem_image.mpr
            ⟨x, sqAdj_mem_squareNeighbors hrev, rfl⟩)
    have hlocal := arrows_le_excess_add_gradient_of_incident σ h hpre D E hex he
    simpa using hlocal
  · have hx : x ∉ defectSupport σ := by
      intro hx
      apply htouch
      left
      simpa [hD] using hx
    have hy : y ∉ defectSupport σ := by
      intro hy
      apply htouch
      right
      simpa [hD] using hy
    have hbalance := arrows_add_arrows σ h hpre x y hxy
    have hbalanceNat : arrows σ x y + arrows σ y x =
        (h y - h x).natAbs + 2 * arrMin σ (x, y) := by
      apply Int.ofNat_inj.mp
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.natCast_natAbs] using hbalance
    rw [arrMin_eq_zero_of_not_defect σ h hpre x y hxy hx hy] at hbalanceNat
    omega

/-- A non-defect column is the reference SOS column at its prescribed Tetris height. -/
theorem column_eq_sosGraph_of_outside_defect (σ : Cube → Bool) (h : Square → ℤ)
    (hpre : IsAdmissiblePreimage σ h) (D : Finset Square)
    (hD : defectSupport σ = (D : Set Square)) {x : Square} (hx : x ∉ D) :
    column σ x = fun z => decide (z < h x) := by
  have hT : T3EqHeight σ h := by
    have hEq := (admissiblePreimage_iff_tetris_eq σ h).mp hpre
    intro y z
    have hp := congrFun hEq.2 (y.1, y.2, z)
    simpa [sosSpin] using hp
  have hxnot : x ∉ defectSupport σ := by
    intro hxdef
    apply hx
    rw [hD] at hxdef
    exact hxdef
  exact (dots_eq_one_iff_sosGraph_of_T3 σ hpre.1 h hT x).mp
    (dots_eq_one_of_not_defect σ hpre.1 x hxnot)

/-- A support square is visible among the four corners used by `affectedVertices`. -/
private theorem squareCornerVertex_cornerSquare (v : Square) (i : Fin 4) :
    squareCornerVertex (cornerSquare v i) i = v := by
  fin_cases i <;> norm_num [squareCornerVertex, cornerSquare]

/-- If a vertex is not affected by `D`, none of its four incident squares lies in `D`. -/
theorem cornerSquare_not_mem_of_not_affected (D : Finset Square) (v : Square)
    (hv : v ∉ affectedVertices D) (i : Fin 4) : cornerSquare v i ∉ D := by
  intro hx
  apply hv
  unfold affectedVertices
  refine Finset.mem_image.mpr ⟨(cornerSquare v i, i), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩
  · exact squareCornerVertex_cornerSquare v i

private theorem sqAdj_symm_local {x y : Square} (hxy : SqAdj x y) : SqAdj y x := by
  have h₁ : Int.natAbs (y.1 - x.1) = Int.natAbs (x.1 - y.1) := by
    rw [show y.1 - x.1 = -(x.1 - y.1) by omega, Int.natAbs_neg]
  have h₂ : Int.natAbs (y.2 - x.2) = Int.natAbs (x.2 - y.2) := by
    rw [show y.2 - x.2 = -(x.2 - y.2) by omega, Int.natAbs_neg]
  simpa [SqAdj, h₁, h₂] using hxy

/-- The rank set of one letter has the cardinality of its dot or arrow multiplicity. -/
theorem decoratedLetterRanks_card_local (σ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (v : Square) (a : DecoratedLetter) :
    (decoratedLetterRanks σ hσ v a).card =
      decoratedMultiplicity (dots σ) (interfaceArrowMultiplicity σ) v a := by
  have hcard : (decoratedLetterRanks σ hσ v a).card =
      (decoratedLetterLevels σ v a).ncard := by
    rw [decoratedLetterRanks, Finset.card_image_of_injective]
    · rw [Set.ncard_eq_toFinset_card _ (decoratedLetterLevels_finite σ hσ v a)]
    · intro z w h
      cases a <;> simp [decoratedRank] at h <;> omega
  cases a with
  | dot i =>
      rw [hcard]
      simp [decoratedLetterLevels, decoratedCornerSquare, decoratedMultiplicity,
        dotLevels, dots]
  | arrow i backward =>
      have hadj : SqAdj (cornerEdge v i).1 (cornerEdge v i).2 := by
        fin_cases i <;> norm_num [cornerEdge, SqAdj]
      have hsymm := sqAdj_symm_local hadj
      cases backward
      · rw [hcard]
        change (arrowLevels σ (cornerEdge v i).1 (cornerEdge v i).2).ncard =
          interfaceArrowMultiplicity σ (cornerEdge v i).1 (cornerEdge v i).2
        unfold interfaceArrowMultiplicity
        rw [if_pos hadj]
        rfl
      · rw [hcard]
        change (arrowLevels σ (cornerEdge v i).2 (cornerEdge v i).1).ncard =
          interfaceArrowMultiplicity σ (cornerEdge v i).2 (cornerEdge v i).1
        unfold interfaceArrowMultiplicity
        rw [if_pos hsymm]
        rfl

/-- The number of blocks in a corner order is bounded by the sum of its twelve letter
multiplicities. -/
theorem decoratedCornerOrder_length_le_local (σ : Cube → Bool)
    (hσ : AdmissibleOneStep σ) (v : Square) :
    (decoratedCornerOrder σ hσ v).length ≤
      ∑ a : DecoratedLetter, (decoratedLetterRanks σ hσ v a).card := by
  classical
  have hlen : (decoratedCornerOrder σ hσ v).length =
      (decoratedCornerRanks σ hσ v).card := by
    simp [decoratedCornerOrder]
  calc
    (decoratedCornerOrder σ hσ v).length = (decoratedCornerRanks σ hσ v).card := hlen
    _ ≤ ∑ a : DecoratedLetter, (decoratedLetterRanks σ hσ v a).card := by
      simpa [decoratedCornerRanks] using
        (Finset.card_biUnion_le (s := (Finset.univ : Finset DecoratedLetter))
          (t := decoratedLetterRanks σ hσ v))

/-- A finite reference-gradient budget at one corner. SOS heights have arbitrary integer
increments (§1 [`sec:intro`]); these increments must be retained in a
finite code, even though only excess enters the final combinatorial prefactor. -/
def cornerGradientBudget (h : Square → ℤ) (v : Square) : ℕ :=
  ∑ i : Fin 4, (h (cornerEdge v i).2 - h (cornerEdge v i).1).natAbs

private theorem cornerGradient_le (h : Square → ℤ) (v : Square) (i : Fin 4) :
    (h (cornerEdge v i).2 - h (cornerEdge v i).1).natAbs ≤
      cornerGradientBudget h v := by
  unfold cornerGradientBudget
  exact Finset.single_le_sum (f := fun j => (h (cornerEdge v j).2 - h (cornerEdge v j).1).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- A finite length bound for the corner word, retaining the reference-gradient budget. -/
private theorem decoratedCornerOrder_length_le_excess (σ : Cube → Bool) (h : Square → ℤ)
    (hpre : IsAdmissiblePreimage σ h) (D : Finset Square)
    (hD : defectSupport σ = (D : Set Square)) (E : ℕ)
    (hex : preimageExcessOn σ D = E) (v : Square) :
    (decoratedCornerOrder σ hpre.1 v).length ≤ 12 * (E + 1 + cornerGradientBudget h v) := by
  classical
  have hletter (a : DecoratedLetter) :
      (decoratedLetterRanks σ hpre.1 v a).card ≤ E + 1 + cornerGradientBudget h v := by
    rw [decoratedLetterRanks_card_local]
    cases a with
    | dot i =>
        let x := decoratedCornerSquare v i
        change dots σ x ≤ E + 1 + cornerGradientBudget h v
        by_cases hx : x ∈ D
        · exact (dots_le_excess_add_one σ h hpre D E hex hx).trans (by omega)
        · have hxnot : x ∉ defectSupport σ := by
            intro hxdef
            apply hx
            rw [hD] at hxdef
            exact hxdef
          rw [dots_eq_one_of_not_defect σ hpre.1 x hxnot]
          omega
    | arrow i backward =>
        let e := decoratedCornerEdge v i
        have hadj : SqAdj e.1 e.2 := by
          dsimp [e]
          fin_cases i <;> norm_num [decoratedCornerEdge, cornerEdge, SqAdj]
        have hsymm := sqAdj_symm_local hadj
        cases backward
        · change (if SqAdj e.1 e.2 then arrows σ e.1 e.2 else 0) ≤ E + 1 + cornerGradientBudget h v
          rw [if_pos hadj]
          have hb := arrows_le_excess_add_gradient σ h hpre D hD E hex hadj
          have hg := cornerGradient_le h v i
          dsimp [e, decoratedCornerEdge] at *
          omega
        · change (if SqAdj e.2 e.1 then arrows σ e.2 e.1 else 0) ≤ E + 1 + cornerGradientBudget h v
          rw [if_pos hsymm]
          have hb := arrows_le_excess_add_gradient σ h hpre D hD E hex hsymm
          have hg := cornerGradient_le h v i
          have hr : (h e.1 - h e.2).natAbs = (h e.2 - h e.1).natAbs := by
            rw [show h e.1 - h e.2 = -(h e.2 - h e.1) by omega, Int.natAbs_neg]
          dsimp [e, decoratedCornerEdge] at *
          omega
  calc
    (decoratedCornerOrder σ hpre.1 v).length ≤
        ∑ a : DecoratedLetter, (decoratedLetterRanks σ hpre.1 v a).card :=
          decoratedCornerOrder_length_le_local σ hpre.1 v
    _ ≤ ∑ a : DecoratedLetter, (E + 1 + cornerGradientBudget h v) :=
      Finset.sum_le_sum fun a ha => hletter a
    _ = 12 * (E + 1 + cornerGradientBudget h v) := by
      calc
        _ = Fintype.card DecoratedLetter * (E + 1 + cornerGradientBudget h v) := by simp
        _ = 12 * (E + 1 + cornerGradientBudget h v) := by rw [show Fintype.card DecoratedLetter = 12 by decide]

/-- A bounded list is encoded by its length and its entries, padded by a default value. -/
private abbrev BoundedListCode (α : Type*) (K : ℕ) :=
  Fin (K + 1) × (Fin (K + 1) → α)

private def encodeBoundedList {α : Type*} [Inhabited α] (K : ℕ)
    (l : List α) (hl : l.length ≤ K) : BoundedListCode α K :=
  (⟨l.length, by omega⟩, fun i => if hi : i.val < l.length then l.get ⟨i.val, hi⟩ else default)

private theorem encodeBoundedList_injective {α : Type*} [Inhabited α] {K : ℕ}
    {l l' : List α} (hl : l.length ≤ K) (hl' : l'.length ≤ K)
    (h : encodeBoundedList K l hl = encodeBoundedList K l' hl') : l = l' := by
  have hn : l.length = l'.length := congrArg (fun p => p.1.val) h
  apply List.ext_get hn
  intro i hi hi'
  have hfun := congrArg Prod.snd h
  have hget := congrFun hfun ⟨i, by omega⟩
  simpa [encodeBoundedList, hi, hi'] using hget

/-- The multiplicity portion of the diagram code: half the dot excess on each defect square,
and the minimum opposing-arrow count on each incident unoriented edge. -/
abbrev DiagramMultiplicityCode (D : Finset Square) :=
  (D → ℕ) ×
    ({e : Square × Square // e ∈ incidentEdges (D : Set Square) (by simp)} → ℕ)

/-- Extract the square and edge multiplicity data used by the diagram encoding. -/
noncomputable def diagramMultiplicityCode (σ : Cube → Bool) (D : Finset Square) :
    DiagramMultiplicityCode D :=
  (fun x => (dots σ x - 1) / 2,
    fun e => arrMin σ e.1)

/-- At fixed support and reference charges, the multiplicity assignment determines the dot and
arrow multiplicity functions (the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem diagramMultiplicityCode_determines_diagram (h : Square → ℤ)
    (σ τ : Cube → Bool) (hpreσ : IsAdmissiblePreimage σ h)
    (hpreτ : IsAdmissiblePreimage τ h) (D : Finset Square)
    (hDσ : defectSupport σ = (D : Set Square))
    (hDτ : defectSupport τ = (D : Set Square))
    (hcode : diagramMultiplicityCode σ D = diagramMultiplicityCode τ D) :
    dots σ = dots τ ∧ interfaceArrowMultiplicity σ = interfaceArrowMultiplicity τ := by
  classical
  have hdot : ∀ x, dots σ x = dots τ x := by
    intro x
    by_cases hx : x ∈ D
    · have hval := congrArg (fun f => f ⟨x, hx⟩) (congrArg Prod.fst hcode)
      have hoddσ := dots_odd σ hpreσ.1 x
      have hoddτ := dots_odd τ hpreτ.1 x
      rcases hoddσ with ⟨kσ, hkσ⟩
      rcases hoddτ with ⟨kτ, hkτ⟩
      simp [diagramMultiplicityCode, hkσ, hkτ] at hval
      omega
    · have hxσ : x ∉ defectSupport σ := by
        intro hxσ
        apply hx
        rw [hDσ] at hxσ
        exact hxσ
      have hxτ : x ∉ defectSupport τ := by
        intro hxτ
        apply hx
        rw [hDτ] at hxτ
        exact hxτ
      exact (dots_eq_one_of_not_defect σ hpreσ.1 x hxσ).trans
        (dots_eq_one_of_not_defect τ hpreτ.1 x hxτ).symm
  have hmin : ∀ x y, SqAdj x y → arrMin σ (x, y) = arrMin τ (x, y) := by
    intro x y hxy
    by_cases htouch : x ∈ D ∨ y ∈ D
    · have he := incidentDirectedEdges_mem_of_touching D hxy htouch
      obtain ⟨e, hemem, horient⟩ := incidentEdges_contains_orientation he
      rcases horient with horient | horient
      · have hexy : (x, y) ∈ incidentEdges (D : Set Square) (by simp) :=
          horient ▸ hemem
        have hv := congrArg (fun f => f ⟨(x, y), hexy⟩) (congrArg Prod.snd hcode)
        simpa [diagramMultiplicityCode, arrMin] using hv
      · have heyx : (y, x) ∈ incidentEdges (D : Set Square) (by simp) :=
          horient ▸ hemem
        have hv := congrArg (fun f => f ⟨(y, x), heyx⟩) (congrArg Prod.snd hcode)
        simpa [diagramMultiplicityCode, arrMin, min_comm] using hv
    · have hxσ : x ∉ defectSupport σ := by
        intro hxσ
        apply htouch
        left
        rw [hDσ] at hxσ
        exact hxσ
      have hyσ : y ∉ defectSupport σ := by
        intro hyσ
        apply htouch
        right
        rw [hDσ] at hyσ
        exact hyσ
      have hxτ : x ∉ defectSupport τ := by
        intro hxτ
        apply htouch
        left
        rw [hDτ] at hxτ
        exact hxτ
      have hyτ : y ∉ defectSupport τ := by
        intro hyτ
        apply htouch
        right
        rw [hDτ] at hyτ
        exact hyτ
      rw [arrMin_eq_zero_of_not_defect σ h hpreσ x y hxy hxσ hyσ,
        arrMin_eq_zero_of_not_defect τ h hpreτ x y hxy hxτ hyτ]
  have harr : ∀ x y, SqAdj x y → arrows σ x y = arrows τ x y := by
    intro x y hxy
    have hσ := arrows_charge_balance σ h hpreσ x y hxy
    have hτ := arrows_charge_balance τ h hpreτ x y hxy
    have hmin' := hmin x y hxy
    omega
  constructor
  · funext x
    exact hdot x
  · funext x y
    by_cases hxy : SqAdj x y
    · simp [interfaceArrowMultiplicity, hxy, harr x y hxy]
    · simp [interfaceArrowMultiplicity, hxy]

/-- The finite local data needed to reconstruct a one-step preimage at fixed support and excess. -/
private abbrev PreimageCode (h : Square → ℤ) (D : Finset Square) (E : ℕ) :=
  (D → Fin (E + 2)) ×
    (( (e : {e : Square × Square // e ∈ incidentDirectedEdges (D : Set Square) (by simp)}) →
      Fin (E + (h e.1.2 - h e.1.1).natAbs + 1)) ×
      ((v : {v : Square // v ∈ affectedVertices D}) →
        BoundedListCode (Finset DecoratedLetter) (12 * (E + 1 + cornerGradientBudget h v.1))))

/-- A preimage's local data, with all natural-valued coordinates bounded by its excess. -/
private noncomputable def oneStepPreimageCode (σ : Cube → Bool) (h : Square → ℤ)
    (hpre : IsAdmissiblePreimage σ h) (D : Finset Square)
    (hD : defectSupport σ = (D : Set Square)) (E : ℕ)
    (hex : preimageExcessOn σ D = E) : PreimageCode h D E := by
  classical
  exact (
    (fun x => ⟨dots σ x, by
      have hb := dots_le_excess_add_one σ h hpre D E hex x.2
      omega⟩),
    ((fun e => ⟨interfaceArrowMultiplicity σ e.1.1 e.1.2, by
      have hadj := incidentDirectedEdges_adj_local e.2
      have hb := arrows_le_excess_add_gradient σ h hpre D hD E hex hadj
      simp [interfaceArrowMultiplicity, hadj]
      omega⟩),
     (fun v => encodeBoundedList (12 * (E + 1 + cornerGradientBudget h v.1))
       (decoratedCornerOrder σ hpre.1 v.1)
       (decoratedCornerOrder_length_le_excess σ h hpre D hD E hex v.1)))
  )

/-- A decorated diagram determines an admissible preimage with prescribed charges
(the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem preimage_eq_of_equal_decoration (h : Square → ℤ) (σ τ : Cube → Bool)
    (hpreσ : IsAdmissiblePreimage σ h) (hpreτ : IsAdmissiblePreimage τ h)
    (hdec : toDecoratedDotArrow σ hpreσ.1 = toDecoratedDotArrow τ hpreτ.1) :
    σ = τ := by
  obtain ⟨t, ht⟩ := reconstruction σ τ hpreσ.1 hpreτ.1 hdec
  have hshift (x : Square) : column τ x = fun z => column σ x (z + t) := by
    funext z
    exact ht (x.1, x.2, z)
  have hchargeσ : charge (column σ (0, 0)) = h (0, 0) := by
    change charge (fiber 2 σ (0, 0, 0)) = h (0, 0)
    exact hpreσ.2 (0, 0)
  have hchargeτ : charge (column τ (0, 0)) = h (0, 0) := by
    change charge (fiber 2 τ (0, 0, 0)) = h (0, 0)
    exact hpreτ.2 (0, 0)
  have hchargeShift : charge (fun z => column σ (0, 0) (z + t)) =
      charge (column σ (0, 0)) - t := by
    calc
      charge (fun z => column σ (0, 0) (z + t)) = charge (column σ (0, 0)) + (-t) := by
        simpa using charge_shift (column σ (0, 0)) (hpreσ.1.1 (0, 0)) (-t)
      _ = charge (column σ (0, 0)) - t := by omega
  have htzero : t = 0 := by
    rw [hshift (0, 0), hchargeShift, hchargeσ] at hchargeτ
    omega
  funext c
  simpa [htzero] using (ht c).symm

private theorem decoratedDotArrow_ext {a b : DecoratedDotArrow}
    (hdot : a.dot = b.dot) (harr : a.arr = b.arr)
    (horder : a.cornerOrder = b.cornerOrder) : a = b := by
  cases a with
  | mk ad aa ae ao av =>
    cases b with
    | mk bd ba be bo bv =>
      simp_all

/-- Equal bounded local codes give equal decorated diagrams, then reconstruction and prescribed
charges give equal one-step preimages. -/
private theorem oneStepPreimageCode_injective (h : Square → ℤ)
    (D : Finset Square) (E : ℕ) :
    Function.Injective (fun s : OneStepPreimages h D E =>
      oneStepPreimageCode s.1 h s.2.1 D s.2.2.1 E s.2.2.2) := by
  classical
  intro s t hcode
  rcases s.2 with ⟨hpreS, hDS, hES⟩
  rcases t.2 with ⟨hpreT, hDT, hET⟩
  have hdots := congrArg Prod.fst hcode
  have harrows := congrArg (fun c : PreimageCode h D E => c.2.1) hcode
  have horders := congrArg (fun c : PreimageCode h D E => c.2.2) hcode
  have hdot : ∀ x, dots s.1 x = dots t.1 x := by
    intro x
    by_cases hx : x ∈ D
    · have h := congrArg (fun f => f ⟨x, hx⟩) hdots
      exact congrArg Fin.val h
    · have hxs : x ∉ defectSupport s.1 := by
        intro hx'
        apply hx
        rw [hDS] at hx'
        exact hx'
      have hxt : x ∉ defectSupport t.1 := by
        intro hx'
        apply hx
        rw [hDT] at hx'
        exact hx'
      rw [dots_eq_one_of_not_defect s.1 hpreS.1 x hxs,
        dots_eq_one_of_not_defect t.1 hpreT.1 x hxt]
  have harr : ∀ x y, interfaceArrowMultiplicity s.1 x y =
      interfaceArrowMultiplicity t.1 x y := by
    intro x y
    by_cases hxy : SqAdj x y
    · by_cases htouch : x ∈ D ∨ y ∈ D
      · have he := incidentDirectedEdges_mem_of_touching D hxy htouch
        have h := congrArg (fun f => f ⟨(x, y), he⟩) harrows
        exact congrArg Fin.val h
      · have hxs : x ∉ defectSupport s.1 := by
          intro hx'
          have hxD : x ∈ D := by
            change x ∈ (D : Set Square)
            rw [← hDS]
            exact hx'
          exact htouch (Or.inl hxD)
        have hys : y ∉ defectSupport s.1 := by
          intro hy'
          have hyD : y ∈ D := by
            change y ∈ (D : Set Square)
            rw [← hDS]
            exact hy'
          exact htouch (Or.inr hyD)
        have hxt : x ∉ defectSupport t.1 := by
          intro hx'
          have hxD : x ∈ D := by
            change x ∈ (D : Set Square)
            rw [← hDT]
            exact hx'
          exact htouch (Or.inl hxD)
        have hyt : y ∉ defectSupport t.1 := by
          intro hy'
          have hyD : y ∈ D := by
            change y ∈ (D : Set Square)
            rw [← hDT]
            exact hy'
          exact htouch (Or.inr hyD)
        simp only [interfaceArrowMultiplicity, if_pos hxy,
          arrows_eq_reference_of_outside_defect s.1 h hpreS hxy hxs hys,
          arrows_eq_reference_of_outside_defect t.1 h hpreT hxy hxt hyt]
    · simp [interfaceArrowMultiplicity, hxy]
  have horder : ∀ v, decoratedCornerOrder s.1 hpreS.1 v =
      decoratedCornerOrder t.1 hpreT.1 v := by
    intro v
    by_cases hv : v ∈ affectedVertices D
    · have horderCode := congrFun horders ⟨v, hv⟩
      exact encodeBoundedList_injective
        (decoratedCornerOrder_length_le_excess s.1 h hpreS D hDS E hES v)
        (decoratedCornerOrder_length_le_excess t.1 h hpreT D hDT E hET v) horderCode
    · apply decoratedCornerOrder_eq_of_cornerColumns s.1 t.1 hpreS.1 hpreT.1 v
      intro i
      have hiD := cornerSquare_not_mem_of_not_affected D v hv i
      rw [column_eq_sosGraph_of_outside_defect s.1 h hpreS D hDS hiD,
        column_eq_sosGraph_of_outside_defect t.1 h hpreT D hDT hiD]
  have hdec : toDecoratedDotArrow s.1 hpreS.1 = toDecoratedDotArrow t.1 hpreT.1 := by
    apply decoratedDotArrow_ext
    · funext x
      exact hdot x
    · funext x y
      exact harr x y
    · funext v
      exact horder v
  have hst := preimage_eq_of_equal_decoration h s.1 t.1 hpreS hpreT hdec
  exact Subtype.ext hst

/-- For fixed height, defect support, and excess, the set of one-step preimages is finite. -/
theorem oneStepPreimages_finite (h : Square → ℤ)
    (D : Finset Square) (E : ℕ) : (OneStepPreimages h D E).Finite := by
  classical
  let f : OneStepPreimages h D E → PreimageCode h D E := fun s =>
    oneStepPreimageCode s.1 h s.2.1 D s.2.2.1 E s.2.2.2
  exact Finite.of_injective f (by
    intro s t hst
    exact oneStepPreimageCode_injective h D E hst)

/-- Defect energy is even and at least two per defect square
(the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem energyParity (σ : Cube → Bool) (h : Square → ℤ)
    (hpre : IsAdmissiblePreimage σ h) (D : Finset Square)
    (hD : (D : Set Square) = defectSupport σ) :
    Even (preimageExcessOn σ D) ∧ 2 * D.card ≤ preimageExcessOn σ D := by
  classical
  have hdotEven : ∀ x ∈ D, Even (dots σ x - 1) := by
    intro x hx
    have hxdef : x ∈ defectSupport σ := by
      have : (x : Square) ∈ (D : Set Square) := by simpa using hx
      rw [hD] at this
      exact this
    obtain ⟨k, hk⟩ := dots_odd σ hpre.1 x
    refine ⟨k, ?_⟩
    rw [hk]
    omega
  let halfDotExcess (x : Square) : ℕ := (dots σ x - 1) / 2
  have hsum : (∑ x ∈ D, (dots σ x - 1)) =
      2 * ∑ x ∈ D, halfDotExcess x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨k, hk⟩ := hdotEven x hx
    dsimp [halfDotExcess]
    rw [hk]
    omega
  have hdotLower : 2 * D.card ≤ ∑ x ∈ D, (dots σ x - 1) := by
    calc
      2 * D.card = ∑ x ∈ D, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ D, (dots σ x - 1) := by
        apply Finset.sum_le_sum
        intro x hx
        have hxdef : x ∈ defectSupport σ := by
          have : (x : Square) ∈ (D : Set Square) := by simpa using hx
          rw [hD] at this
          exact this
        have hthree := dots_ge_three_of_defect σ h hpre x hxdef
        omega
  let edgeExcess : ℕ :=
    ∑ e ∈ incidentEdges (D : Set Square) (by simp), arrMin σ e
  constructor
  · change Even ((∑ x ∈ D, (dots σ x - 1)) +
        2 * ∑ e ∈ incidentEdges (D : Set Square) (by simp), arrMin σ e)
    refine ⟨(∑ x ∈ D, halfDotExcess x) + edgeExcess, ?_⟩
    dsimp [edgeExcess]
    rw [hsum]
    ring
  · unfold preimageExcessOn
    exact le_trans hdotLower (Nat.le_add_right _ _)

/-- The multiplicity entries on the defect squares and incident edges sum to half the excess
(the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem diagramMultiplicityCode_total (σ : Cube → Bool) (h : Square → ℤ)
    (hpre : IsAdmissiblePreimage σ h) (D : Finset Square)
    (hD : defectSupport σ = (D : Set Square)) (E : ℕ)
    (hE : preimageExcessOn σ D = E) :
    (∑ x ∈ D, (dots σ x - 1) / 2) +
      ∑ e ∈ incidentEdges (D : Set Square) (by simp), arrMin σ e = E / 2 := by
  classical
  have hterm (x : Square) (hx : x ∈ D) :
      dots σ x - 1 = 2 * ((dots σ x - 1) / 2) := by
    have hodd := dots_odd σ hpre.1 x
    rcases hodd with ⟨k, hk⟩
    omega
  have hsum : (∑ x ∈ D, (dots σ x - 1)) =
      2 * (∑ x ∈ D, (dots σ x - 1) / 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    exact hterm x hx
  have hrepr : 2 * ((∑ x ∈ D, (dots σ x - 1) / 2) +
      ∑ e ∈ incidentEdges (D : Set Square) (by simp), arrMin σ e) = E := by
    have hE' : (∑ x ∈ D, (dots σ x - 1)) +
        2 * (∑ e ∈ incidentEdges (D : Set Square) (by simp), arrMin σ e) = E := by
      simpa [preimageExcessOn] using hE
    rw [hsum] at hE'
    nlinarith
  omega

/-- Membership in the canonical incident-edge carrier records adjacency, contact with the
region, and the chosen lexicographic orientation. -/
theorem mem_incidentEdges_iff (D : Finset Square) (e : Square × Square) :
    e ∈ incidentEdges (D : Set Square) (by simp) ↔
      SqAdj e.1 e.2 ∧ (e.1 ∈ D ∨ e.2 ∈ D) ∧ squareLexLT e.1 e.2 := by
  classical
  constructor
  · intro he
    obtain ⟨hedir, hlex⟩ := Finset.mem_filter.mp he
    refine ⟨incidentDirectedEdges_adj_local hedir, ?_, hlex⟩
    simp only [incidentDirectedEdges, Finset.mem_biUnion] at hedir
    obtain ⟨x, hx, hxe⟩ := hedir
    have hxD : x ∈ D := by simpa using hx
    simp only [directedEdgesAt, Finset.mem_union, Finset.mem_image] at hxe
    rcases hxe with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact Or.inl hxD
    · exact Or.inr hxD
  · rintro ⟨hadj, htouch, hlex⟩
    exact Finset.mem_filter.mpr ⟨incidentDirectedEdges_mem_of_touching D hadj htouch, hlex⟩

/-- The incident unoriented edges occupy at most four slots per defect square
(the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem incidentEdges_card_le (D : Finset Square) :
    (incidentEdges (D : Set Square) (by simp)).card ≤ 4 * D.card := by
  classical
  let orient : Square → Square → Square × Square := fun x y =>
    if squareLexLT x y then (x, y) else (y, x)
  let edgesAt : Square → Finset (Square × Square) := fun x =>
    (squareNeighbors x).image (orient x)
  have hsub : incidentEdges (D : Set Square) (by simp) ⊆ D.biUnion edgesAt := by
    intro e he
    obtain ⟨hedir, hlex⟩ := Finset.mem_filter.mp he
    simp only [incidentDirectedEdges, Set.toFinite_toFinset, Finset.mem_biUnion] at hedir
    obtain ⟨x, hx, hxe⟩ := hedir
    refine Finset.mem_biUnion.mpr ⟨x, by simpa using hx, ?_⟩
    simp only [directedEdgesAt, Finset.mem_union, Finset.mem_image] at hxe
    rcases hxe with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact Finset.mem_image.mpr ⟨y, hy, by simp [orient, hlex]⟩
    · change squareLexLT y x at hlex
      have hnot : ¬ squareLexLT x y := by
        intro hxy
        unfold squareLexLT at hlex hxy
        rcases hlex with h | ⟨h, h'⟩ <;>
          rcases hxy with hxy | ⟨hxy, hxy'⟩ <;> omega
      exact Finset.mem_image.mpr ⟨y, hy, by simp [orient, hnot]⟩
  calc
    _ ≤ (D.biUnion edgesAt).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ D, (edgesAt x).card := Finset.card_biUnion_le
    _ ≤ ∑ x ∈ D, 4 := by
      apply Finset.sum_le_sum
      intro x hx
      exact (Finset.card_image_le).trans (by
        dsimp [squareNeighbors]
        exact (Finset.card_insert_le _ _).trans (by
          have := Finset.card_insert_le (x.1 - 1, x.2)
            {(x.1, x.2 + 1), (x.1, x.2 - 1)}
          have := Finset.card_insert_le (x.1, x.2 + 1) {(x.1, x.2 - 1)}
          simp only [Finset.card_singleton] at *
          omega))
    _ = 4 * D.card := by simp [Nat.mul_comm]

/-- The actual square and edge slots of the diagram assignment
(the proof of Proposition 2.12 [`prop:correct-count`]). -/
abbrev DiagramSlot (D : Finset Square) :=
  Sum D {e : Square × Square // e ∈ incidentEdges (D : Set Square) (by simp)}

/-- The actual multiplicity slot carrier has at most `5|D|` entries. -/
theorem diagramSlot_card_le (D : Finset Square) :
    Fintype.card (DiagramSlot D) ≤ 5 * D.card := by
  classical
  have := incidentEdges_card_le D
  simpa [DiagramSlot, Fintype.card_sum, Fintype.card_coe] using
    (show D.card + (incidentEdges (D : Set Square) (by simp)).card ≤ 5 * D.card by omega)

/-- All assignments of half-excess to the actual diagram slots
(the proof of Proposition 2.12 [`prop:correct-count`]). -/
abbrev DiagramAssignments (D : Finset Square) (E : ℕ) :=
  {f : DiagramSlot D →₀ ℕ //
    f ∈ (Finset.univ : Finset (DiagramSlot D)).finsuppAntidiag (E / 2)}

/-- The finite stars-and-bars carrier for diagram multiplicities satisfies the source bound. -/
theorem diagramAssignments_card_le (D : Finset Square) (E : ℕ)
    (hE : 2 * D.card ≤ E) :
    Fintype.card (DiagramAssignments D E) ≤ 2 ^ (3 * E) := by
  classical
  rw [Fintype.card_coe]
  exact diagramAssignment_count_le Finset.univ D.card E
    (by simpa using diagramSlot_card_le D) hE

/-- Turn the extracted multiplicities into a finite allocation of exactly `E/2` units. -/
noncomputable def diagramAssignment (σ : Cube → Bool) (h : Square → ℤ)
    (hpre : IsAdmissiblePreimage σ h) (D : Finset Square)
    (hD : defectSupport σ = (D : Set Square)) (E : ℕ)
    (hE : preimageExcessOn σ D = E) : DiagramAssignments D E := by
  classical
  let f : DiagramSlot D → ℕ := Sum.elim
    (diagramMultiplicityCode σ D).1 (diagramMultiplicityCode σ D).2
  refine ⟨Finsupp.equivFunOnFinite.symm f, Finset.mem_finsuppAntidiag.mpr ⟨?_, by simp⟩⟩
  have htotal := diagramMultiplicityCode_total σ h hpre D hD E hE
  simp only [Fintype.sum_sum_type]
  change (∑ x : D, (dots σ x - 1) / 2) +
    (∑ e : ↥(incidentEdges (D : Set Square) (by simp)), arrMin σ e.1) = E / 2
  rw [Finset.sum_coe_sort D (fun x : Square => (dots σ x - 1) / 2),
    Finset.sum_coe_sort]
  exact htotal

/-- Equality of actual finite allocations determines the complete dot-and-arrow diagram. -/
theorem diagramAssignment_determines_diagram (h : Square → ℤ) (σ τ : Cube → Bool)
    (hpreσ : IsAdmissiblePreimage σ h) (hpreτ : IsAdmissiblePreimage τ h)
    (D : Finset Square) (hDσ : defectSupport σ = (D : Set Square))
    (hDτ : defectSupport τ = (D : Set Square)) (E : ℕ)
    (hEσ : preimageExcessOn σ D = E) (hEτ : preimageExcessOn τ D = E)
    (heq : diagramAssignment σ h hpreσ D hDσ E hEσ =
      diagramAssignment τ h hpreτ D hDτ E hEτ) :
    dots σ = dots τ ∧ interfaceArrowMultiplicity σ = interfaceArrowMultiplicity τ := by
  apply diagramMultiplicityCode_determines_diagram h σ τ hpreσ hpreτ D hDσ hDτ
  apply Prod.ext
  · funext x
    have hv := congrArg (fun f : DiagramAssignments D E => f.1 (Sum.inl x)) heq
    simpa [diagramAssignment] using hv
  · funext e
    have hv := congrArg (fun f : DiagramAssignments D E => f.1 (Sum.inr e)) heq
    simpa [diagramAssignment] using hv

/-- The finite assignment of an admissible preimage with fixed support and excess. -/
noncomputable def preimageDiagramAssignment (h : Square → ℤ) (D : Finset Square) (E : ℕ)
    (s : OneStepPreimages h D E) : DiagramAssignments D E :=
  diagramAssignment s.1 h s.2.1 D s.2.2.1 E s.2.2.2

/-- The diagram-encoding step of the preimage count: there are at most `5m` slots and
`2^(3E)` assignments of total `E/2`, and equal assignments determine equal diagrams
(the proof of Proposition 2.12 [`prop:correct-count`]). The assignment carrier enforces the total. -/
theorem diagramEncoding_count (h : Square → ℤ) (D : Finset Square)
    (_hDne : D.Nonempty) (_hDconn : SqStarConnected (D : Set Square))
    (E : ℕ) (hE : 2 * D.card ≤ E) :
    Fintype.card (DiagramSlot D) ≤ 5 * D.card ∧
    Fintype.card (DiagramAssignments D E) ≤ 2 ^ (3 * E) ∧
    ∀ s t : OneStepPreimages h D E,
      preimageDiagramAssignment h D E s = preimageDiagramAssignment h D E t →
        dots s.1 = dots t.1 ∧ interfaceArrowMultiplicity s.1 = interfaceArrowMultiplicity t.1 := by
  refine ⟨diagramSlot_card_le D, diagramAssignments_card_le D E hE, ?_⟩
  intro s t heq
  exact diagramAssignment_determines_diagram h s.1 t.1 s.2.1 t.2.1 D
    s.2.2.1 t.2.2.1 E s.2.2.2 t.2.2.2 heq

/-- Counting the four incidences of each excess dot gives the first local-count total
(the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem localDotCount_sum_le (h : Square → ℤ) (σ : Cube → Bool)
    (hpre : IsAdmissiblePreimage σ h) (D : Finset Square)
    (hD : defectSupport σ = (D : Set Square)) (E : ℕ)
    (hE : preimageExcessOn σ D = E) :
    (∑ v ∈ affectedVertices D, localDotCount σ v) ≤ 12 * E := by
  classical
  let V := affectedVertices D
  let excess : Square → ℕ := fun x => dots σ x - 1
  have hout (x : Square) (hx : x ∉ D) : excess x = 0 := by
    have hx' : x ∉ defectSupport σ := by simpa [hD] using hx
    simp [excess, dots_eq_one_of_not_defect σ hpre.1 x hx']
  have hinc (i : Fin 4) :
      (∑ v ∈ V, excess (cornerSquare v i)) ≤ ∑ x ∈ D, excess x := by
    let W := V.filter (fun v => cornerSquare v i ∈ D)
    have heq : (∑ v ∈ W, excess (cornerSquare v i)) =
        ∑ v ∈ V, excess (cornerSquare v i) := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro v hv hvW
      have hx : cornerSquare v i ∉ D := by
        simpa [W, hv] using hvW
      exact hout _ hx
    rw [← heq]
    apply Finset.sum_le_sum_of_injOn (cornerSquare · i)
    · intro v hv w hw he
      have he' := congrArg (fun x => squareCornerVertex x i) he
      simpa only [squareCornerVertex_cornerSquare] using he'
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hv).2
    · intro v hv
      exact le_rfl
    · intro x hx hximage
      exact Nat.zero_le _
  have hdots (x : Square) : dots σ x = 1 + excess x := by
    obtain ⟨k, hk⟩ := dots_odd σ hpre.1 x
    dsimp [excess]
    omega
  have hbase : (∑ v ∈ V, localDotCount σ v) =
      4 * V.card + ∑ i : Fin 4, ∑ v ∈ V, excess (cornerSquare v i) := by
    have hswap : (∑ v ∈ V, ∑ i : Fin 4, excess (cornerSquare v i)) =
        ∑ i : Fin 4, ∑ v ∈ V, excess (cornerSquare v i) := Finset.sum_comm
    simp only [localDotCount, hdots, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hswap]
    omega
  have htotal : (∑ x ∈ D, excess x) ≤ E := by
    rw [← hE]
    unfold preimageExcessOn
    exact Nat.le_add_right _ _
  have hvertices : V.card ≤ 4 * D.card := affectedVertices_card_le D
  have hmin : 2 * D.card ≤ E := by
    simpa [hE] using (energyParity σ h hpre D hD.symm).2
  have hall : (∑ i : Fin 4, ∑ v ∈ V, excess (cornerSquare v i)) ≤
      4 * (∑ x ∈ D, excess x) := by
    calc
      _ ≤ ∑ _i : Fin 4, ∑ x ∈ D, excess x := Finset.sum_le_sum (fun i _ => hinc i)
      _ = _ := by simp [Nat.mul_comm]
  change (∑ v ∈ V, localDotCount σ v) ≤ 12 * E
  rw [hbase]
  omega

/-- No preimage has odd excess or excess below twice the defect support size
(the proof of Proposition 2.12 [`prop:correct-count`]). -/
theorem oneStepPreimageCount_zero_of_badExcess (h : Square → ℤ)
    (D : Finset Square) (_hDne : D.Nonempty)
    (_hDconn : SqStarConnected (D : Set Square)) (E : ℕ)
    (hbad : Odd E ∨ E < 2 * D.card) : oneStepPreimageCount h D E = 0 := by
  classical
  have hempty : OneStepPreimages h D E = ∅ := by
    ext σ
    constructor
    · rintro ⟨hpre, hsupport, hexcess⟩
      have hparity := energyParity σ h hpre D hsupport.symm
      rcases hbad with hodd | hsmall
      · rcases hparity.1 with ⟨k, hk⟩
        rcases hodd with ⟨j, hj⟩
        have hke : E = k + k := by
          rw [← hexcess]
          exact hk
        have : False := by rw [hke] at hj; omega
        exact this.elim
      · have hmin : 2 * D.card ≤ E := by simpa [hexcess] using hparity.2
        have : False := by omega
        exact this.elim
    · simp
  simp [oneStepPreimageCount, hempty]

end TiltedIsing.Impl.Tetris

end
