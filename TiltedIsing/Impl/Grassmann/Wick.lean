-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Grassmann.Berezin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Normalized Gaussian Grassmann expectation

This module formalizes the normalization and rewriting in §5.2 [`sec:grassmann-input`], following LL24 v3 Proposition 8.11. The expectation is defined on an invertible
kernel. The quadratic exponential is central in the full exterior algebra, so it can be placed
on either side of any insertion. The convention here fixes black-white pair order for correlation functions.

## Statements

### Item 3: one-pair case of LL24 v3 Proposition 8.5's minor display

```lean
theorem berezin_pair_minor {n : ℕ} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (b w : Fin (n + 1)) :
    berezin (n + 1) (pair b w * bilinearExp (n + 1) K) =
      (-1 : ℂ) ^ (b.val + w.val) * Matrix.det (K.submatrix b.succAbove w.succAbove)
```

- Quantifiers: every dimension `n + 1`, every kernel `K`, and every black index `b` and white
  index `w`; the dimension is positive because a pair is inserted.
- Hypotheses: none, including no invertibility assumption.
- Conclusion: remove black row `b` and white column `w`, using their canonical increasing
  `succAbove` complement enumerations; the cofactor sign is explicitly `(-1)^(b.val + w.val)`.
- General case: `berezin_multi_pair_minor` below handles any number of injectively indexed pairs.

### Item 4: LL24 v3 Corollary 8.6's first bullet, in black-white pair order

```lean
theorem berezin_two_point {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (_hK : Matrix.det K ≠ 0) (b w : Fin n) :
    berezin n (pair b w * bilinearExp n K) / Matrix.det K = K⁻¹ w b
```

- Quantifiers: every dimension, every kernel `K`, then its determinant nonvanishing hypothesis,
  then black `b` and white `w`.
- Hypothesis: `_hK : Matrix.det K ≠ 0` is invertibility over the complex field.
- Conclusion: the normalized black-white pair integral is the white-black inverse entry.
- Definition: `gaussianExpectation K hK F` is exactly the integral of `F * bilinearExp n K`
  divided by `Matrix.det K`; `propagator K hK` is `K⁻¹`.
- Normalization: `gaussianExpectation_one` gives one; `gaussianExpectation_pair` gives the
  stated covariance.
- General case: `berezin_wick` and `berezin_wick_fintype` give the full Wick determinant.

### Item 3: general complementary minor, LL24 v3 Proposition 8.5, in black-white pair order

```lean
theorem berezin_multi_pair_minor {n r : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (b w : Fin r ↪ Fin n) :
    berezin n ((List.ofFn fun i => pair (b i) (w i)).prod * bilinearExp n K) =
      (pairCompletion b w).sign *
        (K.submatrix (fun j : {j : Fin n // j ∉ Set.range b} => j.val)
          (fun j : {j : Fin n // j ∉ Set.range b} => pairCompletion b w j.val)).det
```

- Quantifiers: every dimension `n`, insertion count `r`, kernel `K`, and two embeddings `b,w`.
- Hypotheses: embeddings express injective black and white labels on the same finite index
  set; no invertibility or proof ingredient is assumed.
- Insertion order: `List.ofFn` multiplies the pairs `pair (b i) (w i)` in increasing `Fin r` order.
- Complement: rows are all vertices outside `Set.range b`; columns are their images under
  `pairCompletion b w`. `pairCompletion_mem_complement_iff` identifies exactly the white complement.
- Explicit sign: `(pairCompletion b w).sign`; the same permutation fixes the column enumeration,
  so its choice cannot introduce an unrecorded sign. The proof derives the sign by column permutation.
- Constant scope: none. This is infrastructure, not a newly registered source node.

### Item 4: general Wick determinant, LL24 v3 Corollary 8.6, in black-white pair order

```lean
theorem berezin_wick {n r : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (hK : K.det ≠ 0) (b w : Fin r ↪ Fin n) :
    berezin n ((List.ofFn fun i => pair (b i) (w i)).prod * bilinearExp n K) / K.det =
      (Matrix.of fun i j => K⁻¹ (w j) (b i)).det
```

- Quantifiers: every dimension `n`, insertion count `r`, kernel `K`, its invertibility
  hypothesis, then both embeddings `b,w`; `r = 0` is included.
- Hypotheses: `hK` is precisely invertibility over `ℂ`; embeddings give injective labels.
- Conclusion: the normalized integral of the pair product is the inverse-kernel determinant,
  indexed by black insertions on rows and white insertions on columns, exactly as the black-white pair convention prescribes.
- Sign: derived from row replacement and simultaneous row/column reindexing, with no sign premise.
- Arbitrary finite index types: `berezin_wick_fintype` transports this statement along the
  explicit `Fintype.equivFin` enumeration; the determinant stays indexed by the original type.
- Expectation: `gaussianExpectation_wick` states the same identity using `propagator K hK`.
- Constant scope: none. This supplies the Wick characterization used in §5.2 [`sec:grassmann-input`].

### Item 4: algebraic rewriting in LL24 v3 Proposition 8.11; eq. (5.3) [`eq:normalized-grassmann`]

```lean
theorem berezin_rewriting_exp_left {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (hK : Matrix.det K ≠ 0) (F : Algebra n) :
    berezin n (bilinearExp n K * F) =
      Matrix.det K * gaussianExpectation K hK F
```

- Quantifiers: every dimension, every kernel `K`, its determinant nonvanishing hypothesis, and
  every insertion `F` (including interaction polynomials).
- Hypothesis: exactly invertibility of `K`; there is no additional commutation premise.
- Conclusion: the integral is `Matrix.det K` times its defined normalized Gaussian expectation.
- Order: `bilinearExp_commute` proves the exponential is central; `berezin_rewriting` also
  supplies the equivalent right-exponential order used in the expectation definition.
- Scope: this is the requested algebraic `F` rewriting. An exponential addition theorem for a
  separate interaction `V` is not asserted here.
-/

@[expose] public section

namespace TiltedIsing.Impl.Grassmann

/-- The propagator associated with an invertible quadratic kernel. -/
noncomputable def propagator {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (_hK : Matrix.det K ≠ 0) : Matrix (Fin n) (Fin n) ℂ := K⁻¹

/-- The normalized Gaussian expectation with kernel `K`, defined by division by its free
Berezin integral. The determinant nonvanishing hypothesis is exactly invertibility of the
finite-dimensional kernel over `ℂ`. -/
noncomputable def gaussianExpectation {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (_hK : Matrix.det K ≠ 0) (F : Algebra n) : ℂ :=
  berezin n (F * bilinearExp n K) / Matrix.det K

/-- Rewriting an unnormalized quadratic Grassmann integral as the free determinant times the
normalized Gaussian expectation. This is the algebraic identity of LL24 v3 Proposition 8.11;
the interaction polynomial is represented by `F`. -/
theorem berezin_rewriting {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (hK : Matrix.det K ≠ 0) (F : Algebra n) :
    berezin n (F * bilinearExp n K) =
      Matrix.det K * gaussianExpectation K hK F := by
  rw [gaussianExpectation]
  field_simp [hK]

/-- The source multiplication order in LL24 v3 Proposition 8.11 and
eq. (5.3) [`eq:normalized-grassmann`]. Centrality of the even quadratic exponential makes this
valid for every insertion `F`, with no additional commutation hypothesis. -/
theorem berezin_rewriting_exp_left {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (hK : Matrix.det K ≠ 0) (F : Algebra n) :
    berezin n (bilinearExp n K * F) =
      Matrix.det K * gaussianExpectation K hK F := by
  rw [(bilinearExp_commute K F).eq, berezin_rewriting K hK F]

/-- The one-pair covariance check, with the insertion in black-white order. -/
theorem berezin_two_point_one (K : Matrix (Fin 1) (Fin 1) ℂ) :
    berezin 1 (pair 0 0 * bilinearExp 1 K) / Matrix.det K = K⁻¹ 0 0 := by
  rw [berezin_pair_exp_one]
  simp [Matrix.inv_subsingleton, Ring.inverse_eq_inv]

/-- The one-pair Gaussian expectation has the prescribed covariance. -/
theorem gaussianExpectation_pair_one (K : Matrix (Fin 1) (Fin 1) ℂ)
    (hK : Matrix.det K ≠ 0) :
    gaussianExpectation K hK (pair 0 0) = K⁻¹ 0 0 :=
  berezin_two_point_one K

/-- A one-entry kernel perturbation is a row update. -/
theorem kernel_add_single_eq_updateRow {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (b w : Fin n) :
    K + Matrix.of (Pi.single b (Pi.single w 1)) = K.updateRow b (K b + Pi.single w 1) := by
  ext i j
  by_cases h : i = b <;> simp [h, Matrix.updateRow_apply, Pi.single_apply]

/-- Inserting a black-white pair extracts the corresponding adjugate entry. No invertibility
hypothesis is needed for this polynomial identity. -/
theorem berezin_pair_eq_adjugate {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (b w : Fin n) :
    berezin n (pair b w * bilinearExp n K) = K.adjugate w b := by
  have hi := berezin_exp_bilinear (K + Matrix.of (Pi.single b (Pi.single w 1)))
  rw [bilinearExp_add_single, mul_add, mul_one, map_add,
    (bilinearExp_commute K (pair b w)).eq, berezin_exp_bilinear,
    kernel_add_single_eq_updateRow, Matrix.det_updateRow_add,
    Matrix.updateRow_eq_self, ← Matrix.adjugate_apply] at hi
  exact add_left_cancel hi

/-- LL24 v3 Corollary 8.6, first bullet, in the black-white pair order. The rows
of `K` are black, so the inverse entry has white index first. -/
theorem berezin_two_point {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (_hK : Matrix.det K ≠ 0) (b w : Fin n) :
    berezin n (pair b w * bilinearExp n K) / Matrix.det K = K⁻¹ w b := by
  rw [berezin_pair_eq_adjugate, Matrix.inv_def]
  simp [Ring.inverse_eq_inv, div_eq_mul_inv, mul_comm]

/-- The normalized expectation of one pair is the inverse kernel entry. -/
theorem gaussianExpectation_pair {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (hK : Matrix.det K ≠ 0) (b w : Fin n) :
    gaussianExpectation K hK (pair b w) = K⁻¹ w b :=
  berezin_two_point K hK b w

/-- The one-pair complementary-minor identity, with its explicit cofactor sign. Deleting
black row `b` and white column `w` leaves the indicated `n × n` matrix. -/
theorem berezin_pair_minor {n : ℕ} (K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (b w : Fin (n + 1)) :
    berezin (n + 1) (pair b w * bilinearExp (n + 1) K) =
      (-1 : ℂ) ^ (b.val + w.val) * Matrix.det (K.submatrix b.succAbove w.succAbove) := by
  rw [berezin_pair_eq_adjugate, Matrix.adjugate_fin_succ_eq_det_submatrix]

/-- The normalized Gaussian expectation sends the unit to one. -/
theorem gaussianExpectation_one {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (hK : Matrix.det K ≠ 0) : gaussianExpectation K hK 1 = 1 := by
  simp [gaussianExpectation, berezin_exp_bilinear, hK]

/-- Replace the listed black rows by the coordinate rows of their paired white vertices.
The head is applied last; for distinct black vertices the order has no effect. -/
noncomputable def pairRows {n : ℕ} : List (Fin n × Fin n) →
    Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ
  | [], K => K
  | (b, w) :: l, K => (pairRows l K).updateRow b (Pi.single w 1)

/-- A perturbation outside the replaced rows passes through row replacement. -/
theorem pairRows_add_single {n : ℕ} (l : List (Fin n × Fin n))
    (K : Matrix (Fin n) (Fin n) ℂ) (b w : Fin n)
    (hb : ∀ p ∈ l, p.1 ≠ b) :
    pairRows l (K + Matrix.of (Pi.single b (Pi.single w 1))) =
      pairRows l K + Matrix.of (Pi.single b (Pi.single w 1)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [pairRows, ih (fun q hq => hb q (by simp [hq]))]
    ext i j
    by_cases hi : i = p.1
    · subst i
      simp [Matrix.updateRow_apply, Pi.single_apply, hb p (by simp)]
    · simp [Matrix.updateRow_apply, hi]

/-- Each pair insertion is a finite difference of the free exponential. -/
theorem berezin_pair_list_step {n : ℕ} (l : List (Fin n × Fin n))
    (K : Matrix (Fin n) (Fin n) ℂ) (b w : Fin n) :
    berezin n (((l.map fun p => pair p.1 p.2).prod) *
      bilinearExp n (K + Matrix.of (Pi.single b (Pi.single w 1)))) =
    berezin n (((l.map fun p => pair p.1 p.2).prod) * bilinearExp n K) +
    berezin n ((pair b w * (l.map fun p => pair p.1 p.2).prod) * bilinearExp n K) := by
  rw [bilinearExp_add_single, mul_add, mul_one, mul_add, map_add]
  congr 1
  rw [← (pair_commute b w (bilinearExp n K)).eq, ← mul_assoc,
    ← (pair_commute b w _).eq]

/-- The integral with any number of distinct black insertions is a determinant with the
corresponding rows replaced. This polynomial identity needs no invertibility assumption. -/
theorem berezin_pair_list {n : ℕ} (l : List (Fin n × Fin n))
    (hl : (l.map Prod.fst).Nodup) (K : Matrix (Fin n) (Fin n) ℂ) :
    berezin n ((l.map fun p => pair p.1 p.2).prod * bilinearExp n K) =
      Matrix.det (pairRows l K) := by
  induction l generalizing K with
  | nil => simpa [pairRows] using berezin_exp_bilinear K
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := List.nodup_cons.mp hl
    have hb : ∀ q ∈ l, q.1 ≠ p.1 := by
      intro q hq he
      apply hp
      exact List.mem_map.mpr ⟨q, hq, he⟩
    have h := berezin_pair_list_step l K p.1 p.2
    rw [ih hl _, ih hl _, pairRows_add_single l K p.1 p.2 hb,
      kernel_add_single_eq_updateRow, Matrix.det_updateRow_add,
      Matrix.updateRow_eq_self] at h
    simp only [List.map_cons, List.prod_cons, pairRows]
    exact add_left_cancel h.symm

/-- Unlisted rows are unchanged by the insertion matrix. -/
theorem pairRows_apply_of_not_mem {n : ℕ} (l : List (Fin n × Fin n))
    (K : Matrix (Fin n) (Fin n) ℂ) (i : Fin n)
    (hi : i ∉ l.map Prod.fst) : pairRows l K i = K i := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hi
    rw [pairRows, Matrix.updateRow_ne hi.1, ih hi.2]

/-- A listed row is precisely the coordinate row of its white partner. -/
theorem pairRows_apply_of_mem {n : ℕ} (l : List (Fin n × Fin n))
    (hl : (l.map Prod.fst).Nodup) (K : Matrix (Fin n) (Fin n) ℂ)
    (p : Fin n × Fin n) (hp : p ∈ l) : pairRows l K p.1 = Pi.single p.2 1 := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    obtain ⟨hq, hl⟩ := List.nodup_cons.mp hl
    rcases List.mem_cons.mp hp with rfl | hp
    · simp [pairRows]
    · have hne : p.1 ≠ q.1 := by
        intro he
        exact hq (List.mem_map.mpr ⟨p, hp, he⟩)
      rw [pairRows, Matrix.updateRow_ne hne, ih hl hp]

/-- Split the vertex index into the inserted black vertices and their complement. -/
noncomputable def insertionEquiv {n r : ℕ} (b : Fin r ↪ Fin n) :
    Fin r ⊕ {j : Fin n // j ∉ Set.range b} ≃ Fin n := by
  classical
  exact ((Equiv.ofInjective b b.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl (fun j => j ∈ Set.range b))

/-- The inserted summand of the explicit index splitting. -/
@[simp] theorem insertionEquiv_inl {n r : ℕ} (b : Fin r ↪ Fin n) (i : Fin r) :
    insertionEquiv b (Sum.inl i) = b i := by
  classical
  rfl

/-- The complement summand of the explicit index splitting. -/
@[simp] theorem insertionEquiv_inr {n r : ℕ} (b : Fin r ↪ Fin n)
    (j : {j : Fin n // j ∉ Set.range b}) : insertionEquiv b (Sum.inr j) = j := by
  classical
  rfl

/-- Determinants with identity rows outside a selected set reduce to the selected principal
block. The same index equivalence is used on both axes, hence there is no sign. -/
theorem det_eq_selected_block {n r : ℕ} (b : Fin r ↪ Fin n)
    (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ j, j ∉ Set.range b → M j = (1 : Matrix (Fin n) (Fin n) ℂ) j) :
    M.det = (M.submatrix b b).det := by
  classical
  let c := {j : Fin n // j ∉ Set.range b}
  have hblock : M.submatrix (insertionEquiv b) (insertionEquiv b) =
      Matrix.fromBlocks (M.submatrix b b)
        (M.submatrix b (fun j : c => j.val)) 0 (1 : Matrix c c ℂ) := by
    ext i j
    cases i with
    | inl i => cases j <;> simp [Matrix.fromBlocks]
    | inr i =>
      cases j with
      | inl j =>
        have hne : i.val ≠ b j := fun h => i.property ⟨j, h.symm⟩
        simp [Matrix.fromBlocks, hM i i.property, hne]
      | inr j =>
        simp [Matrix.fromBlocks, hM i i.property, Matrix.one_apply, Subtype.ext_iff]
  rw [← Matrix.det_submatrix_equiv_self (insertionEquiv b) M, hblock,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- The list of inserted pairs in the explicit finite index order. -/
noncomputable def insertionList {n r : ℕ} (b : Fin r ↪ Fin n) (w : Fin r → Fin n) :=
  List.ofFn (fun i => (b i, w i))

/-- Injective black labels give distinct replaced rows. -/
theorem insertionList_nodup {n r : ℕ} (b : Fin r ↪ Fin n) (w : Fin r → Fin n) :
    ((insertionList b w).map Prod.fst).Nodup := by
  simpa [insertionList, List.map_ofFn, Function.comp_def] using List.nodup_ofFn.mpr b.injective

/-- A selected row of the insertion matrix. -/
theorem pairRows_insertionList_selected {n r : ℕ} (b : Fin r ↪ Fin n)
    (w : Fin r → Fin n) (K : Matrix (Fin n) (Fin n) ℂ) (i : Fin r) :
    pairRows (insertionList b w) K (b i) = Pi.single (w i) 1 :=
  pairRows_apply_of_mem _ (insertionList_nodup b w) K (b i, w i)
    (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- An unselected row of the insertion matrix. -/
theorem pairRows_insertionList_complement {n r : ℕ} (b : Fin r ↪ Fin n)
    (w : Fin r → Fin n) (K : Matrix (Fin n) (Fin n) ℂ) (j : Fin n)
    (hj : j ∉ Set.range b) : pairRows (insertionList b w) K j = K j := by
  apply pairRows_apply_of_not_mem
  simpa [insertionList, List.map_ofFn, Function.comp_def, List.mem_ofFn] using hj

/-- LL24 v3 Corollary 8.6, second bullet, in the pair order. The determinant has
black insertion indices on its rows and white insertion indices on its columns. -/
theorem berezin_wick {n r : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (hK : K.det ≠ 0) (b w : Fin r ↪ Fin n) :
    berezin n ((List.ofFn fun i => pair (b i) (w i)).prod * bilinearExp n K) / K.det =
      (Matrix.of fun i j => K⁻¹ (w j) (b i)).det := by
  classical
  let M := pairRows (insertionList b w) K
  have he : berezin n ((List.ofFn fun i => pair (b i) (w i)).prod * bilinearExp n K) =
      M.det := by
    simpa [M, insertionList, List.map_ofFn, Function.comp_def] using
      berezin_pair_list (insertionList b w) (insertionList_nodup b w) K
  have hout : ∀ j, j ∉ Set.range b →
      (M * K⁻¹) j = (1 : Matrix (Fin n) (Fin n) ℂ) j := by
    intro j hj
    funext k
    simp only [Matrix.mul_apply, M, pairRows_insertionList_complement b w K j hj]
    exact congrFun (congrFun (Matrix.mul_nonsing_inv K (isUnit_iff_ne_zero.mpr hK)) j) k
  have hin (i j : Fin r) : (M * K⁻¹) (b i) (b j) = K⁻¹ (w i) (b j) := by
    simp [Matrix.mul_apply, M, pairRows_insertionList_selected, Pi.single_apply]
  have hd := det_eq_selected_block b (M * K⁻¹) hout
  have hmat : (M * K⁻¹).submatrix b b =
      (Matrix.of fun i j => K⁻¹ (w j) (b i)).transpose := by
    ext i j
    exact hin i j
  rw [hmat, Matrix.det_transpose, Matrix.det_mul, Matrix.det_nonsing_inv] at hd
  rw [he, div_eq_mul_inv]
  simpa only [Ring.inverse_eq_inv] using hd

/-- Identity rows on the selected indices leave exactly the complementary determinant. -/
theorem det_eq_complement_block {n r : ℕ} (b : Fin r ↪ Fin n)
    (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i, M (b i) = (1 : Matrix (Fin n) (Fin n) ℂ) (b i)) :
    M.det = (M.submatrix
      (fun j : {j : Fin n // j ∉ Set.range b} => j.val)
      (fun j : {j : Fin n // j ∉ Set.range b} => j.val)).det := by
  classical
  let c := {j : Fin n // j ∉ Set.range b}
  have hblock : M.submatrix (insertionEquiv b) (insertionEquiv b) =
      Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℂ) 0
        (M.submatrix (fun j : c => j.val) b)
        (M.submatrix (fun j : c => j.val) (fun j : c => j.val)) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [Matrix.fromBlocks, hM, Matrix.one_apply, b.injective.eq_iff]
      | inr j =>
        have hne : b i ≠ j.val := fun h => j.property ⟨i, h⟩
        simp [Matrix.fromBlocks, hM, hne]
    | inr i => cases j <;> simp [Matrix.fromBlocks]
  rw [← Matrix.det_submatrix_equiv_self (insertionEquiv b) M, hblock,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

/-- Complete the prescribed pairing to a permutation of all vertices. The permutation is
part of the explicit complementary-minor sign convention; its unpaired values also enumerate
the remaining white columns. -/
noncomputable def pairCompletion {n r : ℕ} (b w : Fin r ↪ Fin n) : Equiv.Perm (Fin n) :=
  Classical.choose (Equiv.Perm.exists_extending_pair b w b.injective w.injective)

/-- The completion agrees with every prescribed pair. -/
theorem pairCompletion_apply {n r : ℕ} (b w : Fin r ↪ Fin n) (i : Fin r) :
    pairCompletion b w (b i) = w i :=
  Classical.choose_spec (Equiv.Perm.exists_extending_pair b w b.injective w.injective) i

/-- The completed permutation carries the black complement bijectively to the white
complement. Thus the matrix in `berezin_multi_pair_minor` is genuinely a complementary minor. -/
theorem pairCompletion_mem_complement_iff {n r : ℕ} (b w : Fin r ↪ Fin n) (j : Fin n) :
    pairCompletion b w j ∉ Set.range w ↔ j ∉ Set.range b := by
  constructor
  · intro h ⟨i, hi⟩
    exact h ⟨i, by rw [← hi, pairCompletion_apply]⟩
  · intro h ⟨i, hi⟩
    apply h
    refine ⟨i, (pairCompletion b w).injective ?_⟩
    rw [pairCompletion_apply, hi]

/-- LL24 v3 Proposition 8.5's multi-pair complementary-minor identity, in the pair
order. Black complement rows are indexed by their actual vertices. White complement columns
are indexed through the displayed completion, and its sign is the entire prefactor. There is
no invertibility hypothesis. The same completion specifies both the sign and column order. -/
theorem berezin_multi_pair_minor {n r : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (b w : Fin r ↪ Fin n) :
    berezin n ((List.ofFn fun i => pair (b i) (w i)).prod * bilinearExp n K) =
      (pairCompletion b w).sign *
        (K.submatrix (fun j : {j : Fin n // j ∉ Set.range b} => j.val)
          (fun j : {j : Fin n // j ∉ Set.range b} => pairCompletion b w j.val)).det := by
  classical
  let M := pairRows (insertionList b w) K
  let σ := pairCompletion b w
  have hin : ∀ i, (M.submatrix id σ) (b i) =
      (1 : Matrix (Fin n) (Fin n) ℂ) (b i) := by
    intro i
    funext j
    have he : σ j = w i ↔ j = b i := by
      rw [← pairCompletion_apply b w i]
      exact σ.injective.eq_iff
    simp [Matrix.submatrix_apply, M, pairRows_insertionList_selected,
      Pi.single_apply, Matrix.one_apply, he]
    simp [eq_comm]
  have hd := det_eq_complement_block b (M.submatrix id σ) hin
  have hc : (M.submatrix id σ).submatrix
      (fun j : {j : Fin n // j ∉ Set.range b} => j.val)
      (fun j : {j : Fin n // j ∉ Set.range b} => j.val) =
      K.submatrix (fun j : {j : Fin n // j ∉ Set.range b} => j.val)
        (fun j : {j : Fin n // j ∉ Set.range b} => σ j.val) := by
    ext i j
    exact congrFun (pairRows_insertionList_complement b w K i.val i.property) (σ j.val)
  rw [hc, Matrix.det_permute'] at hd
  have hs : (σ.sign : ℂ) * (σ.sign : ℂ) = 1 := by
    norm_cast
    simp
  have h := congrArg (fun z : ℂ => (σ.sign : ℂ) * z) hd
  rw [← mul_assoc, hs, one_mul] at h
  have he := berezin_pair_list (insertionList b w) (insertionList_nodup b w) K
  simpa [M, σ, insertionList, List.map_ofFn, Function.comp_def] using he.trans h

/-- Wick's rule for an arbitrary finite insertion index type. The displayed enumeration is
used only to express the product in a noncommutative ambient algebra; even pairs commute. -/
theorem berezin_wick_fintype {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0) (b w : ι ↪ Fin n) :
    berezin n ((List.ofFn fun i : Fin (Fintype.card ι) =>
      pair (b ((Fintype.equivFin ι).symm i)) (w ((Fintype.equivFin ι).symm i))).prod *
        bilinearExp n K) / K.det = (Matrix.of fun i j => K⁻¹ (w j) (b i)).det := by
  classical
  let e := (Fintype.equivFin ι).symm
  have h := berezin_wick K hK (e.toEmbedding.trans b) (e.toEmbedding.trans w)
  change _ = ((Matrix.of fun i j => K⁻¹ (w j) (b i)).submatrix e e).det at h
  rw [Matrix.det_submatrix_equiv_self] at h
  exact h

/-- The normalized Gaussian expectation obeys the general Wick determinant. -/
theorem gaussianExpectation_wick {n r : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (hK : K.det ≠ 0) (b w : Fin r ↪ Fin n) :
    gaussianExpectation K hK (List.ofFn fun i => pair (b i) (w i)).prod =
      (Matrix.of fun i j => propagator K hK (w j) (b i)).det :=
  berezin_wick K hK b w

end TiltedIsing.Impl.Grassmann
